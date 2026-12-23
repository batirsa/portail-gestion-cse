// routes/migration-r4.js
// Passage de la Cité Sainte-Élisabeth de R+3 à R+4 + création des penthouses.
//
//  - Chaque immeuble reçoit un étage R+4 (copie de l'étage R+3 : 6 appartements pour
//    un F2, 2 par bâtiment pour un F3/F4), puis TOUT le stock CSE est renuméroté en
//    cascade (001, 002, 003 … sans trou, dans l'ordre actuel des immeubles).
//  - Chaque immeuble reçoit ses penthouses : 1 pour un F2, 3 par immeuble (A + B)
//    pour un F3/F4. Numérotation spéciale : PH-03 (F2) ou PH-41-1, PH-41-2, PH-41-3.
//    Les penthouses neufs sont créés au statut « BLOQUÉ » (= non ouvert à la vente) :
//    invisibles pour les commerciaux et pour le plan public.
//  - Les copies du numéro d'appartement dans les dossiers clients sont mises à jour.
//  - Rien n'est modifié tant qu'on n'a pas lancé « Appliquer » ; une sauvegarde
//    complète est faite juste avant, et peut être restaurée.
//
// Routes (réservées à admin / chef d'agence) :
//   GET  /api/migration-r4/apercu            simulation, ne modifie rien
//   GET  /api/migration-r4/correspondance.csv tableau ancien n° -> nouveau n°
//   POST /api/migration-r4/appliquer         { confirmation: "MIGRER R+4" }
//   POST /api/migration-r4/restaurer         { confirmation: "RESTAURER" }
//   GET  /api/migration-r4/sauvegarde-avant  télécharge la sauvegarde d'avant
//   GET  /api/migration-r4/penthouses        état des penthouses
//   POST /api/migration-r4/ouverture         { ouvrir: true|false, immeuble? }
const express = require('express');
const path = require('path');
const { readAll, writeAll, FILES, DATA_DIR } = require('../db/store');
const { authenticate } = require('../middleware/auth');

const router = express.Router();
router.use(authenticate);
const ROLES = ['admin', 'chef_agence'];
const COMPTES = ['chef.agence'];   // identifiants autorisés quel que soit leur rôle
const autorise = (req, res, next) => {
  const u = String(req.user.username || '').toLowerCase();
  if (ROLES.includes(req.user.role) || COMPTES.includes(u)) return next();
  return res.status(403).json({ error: `Accès refusé (compte « ${req.user.username} », rôle « ${req.user.role} »). Outil réservé à l'administrateur / chef d'agence.` });
};

// Collection de sauvegarde « avant migration » (enregistrée ici, sans toucher à store.js).
if (!FILES.avant_r4) FILES.avant_r4 = path.join(DATA_DIR, 'avant_r4.json');

const NON_OUVERT = 'BLOQUÉ';
const NIVEAUX = ['RDC', 'R+1', 'R+2', 'R+3'];
const PAR_NIVEAU = { F2: 6, F3: 2, F4: 2 };            // appartements par étage et par bâtiment
const BLOC = { F2: 24, F3: 8, F4: 8 };                 // appartements par bâtiment avant R+4
const NB_PENTHOUSES = (type) => (type === 'F2' ? 1 : 3);
const EXCLUES = new Set(['users', 'stock', 'journal', 'corbeille', 'email_log', 'caisse_photos', 'caisse_users', 'avant_r4']);

const pad = (n) => String(n).padStart(3, '0');
const estCSE = (a) => (a.projet || 'CSE') === 'CSE';
const estNum = (a) => /^\d+$/.test(String(a.appt).trim());
const radical = (bat) => String(bat || '').replace(/\D/g, '');   // "41A" -> "41", "A41" -> "41"
const norm = (s) => String(s || '').trim().toUpperCase().replace(/\s+/g, '');
function majoritaire(vals) {
  const m = {};
  vals.forEach((v) => { m[v] = (m[v] || 0) + 1; });
  return Object.entries(m).sort((a, b) => b[1] - a[1])[0][0];
}
function nomsACorriger() {
  return Object.keys(FILES).filter((n) => !EXCLUES.has(n) && !/^sauvegarde_j/.test(n));
}

// ------------------------------------------------------------------ calcul pur
function calculer(stockAvant, maintenant) {
  const quand = (maintenant || new Date()).toISOString();
  const erreurs = [], infos = [], corrections = [];
  if (stockAvant.some((a) => a.migrationR4)) {
    return { dejaFait: true, erreurs: [], infos: ['La migration R+4 a déjà été appliquée.'], corrections: [], stock: stockAvant, lignes: [], stats: {} };
  }
  const stock = JSON.parse(JSON.stringify(stockAvant));
  const cse = stock.filter(estCSE);
  const reguliers = cse.filter(estNum).sort((a, b) => Number(a.appt) - Number(b.appt));
  const pents = cse.filter((a) => !estNum(a));
  let prochainId = stock.reduce((m, a) => Math.max(m, Number(a.id) || 0), 0) + 1;

  // doublons de numéro
  const vus = new Set();
  reguliers.forEach((a) => {
    const k = Number(a.appt);
    if (vus.has(k)) erreurs.push(`Le numéro ${a.appt} existe deux fois dans le stock CSE.`);
    vus.add(k);
  });

  // 1) découpage en bâtiments : séries consécutives de même type, par blocs de 8 (F3/F4) ou 24 (F2)
  const blocs = [];
  for (let i = 0; i < reguliers.length;) {
    const type = reguliers[i].type;
    let j = i;
    while (j < reguliers.length && reguliers[j].type === type) j++;
    const taille = BLOC[type];
    const serie = reguliers.slice(i, j);
    if (!taille) {
      erreurs.push(`Type d'appartement inconnu « ${type} » (à partir du n° ${serie[0].appt}).`);
    } else {
      if (serie.length % taille) erreurs.push(`La série ${type} qui commence au n° ${serie[0].appt} compte ${serie.length} appartements : ce n'est pas un multiple de ${taille}. Vérifier le stock avant de migrer.`);
      for (let k = 0; k + taille <= serie.length; k += taille) blocs.push(serie.slice(k, k + taille));
    }
    i = j;
  }

  // 2) pour chaque bâtiment : étiquette (majorité), niveaux, nouveaux R+4
  const immeubles = new Map();   // radical -> { radical, type, ilot, bats:[] }
  const nouveaux = [];
  const batiments = blocs.map((bloc) => {
    const bat = majoritaire(bloc.map((a) => norm(a.bat)));
    const ilot = majoritaire(bloc.map((a) => String(a.ilot || '').trim()));
    const type = bloc[0].type;
    bloc.forEach((a) => {
      if (norm(a.bat) !== bat || String(a.ilot || '').trim() !== ilot) {
        corrections.push({ ancien: a.appt, ilotAvant: a.ilot, batAvant: a.bat, ilotApres: ilot, batApres: bat });
      }
    });
    const niveaux = {};
    NIVEAUX.forEach((n) => { niveaux[n] = []; });
    bloc.forEach((a) => {
      if (!niveaux[a.etage]) erreurs.push(`Étage inconnu « ${a.etage} » pour l'appartement ${a.appt}.`);
      else niveaux[a.etage].push(a);
    });
    NIVEAUX.forEach((n) => {
      niveaux[n].sort((x, y) => Number(x.appt) - Number(y.appt));
      if (niveaux[n].length !== PAR_NIVEAU[type]) {
        erreurs.push(`Bâtiment ${bat} : ${niveaux[n].length} appartement(s) à l'étage ${n} au lieu de ${PAR_NIVEAU[type]}.`);
      }
    });
    const rad = radical(bat);
    if (!immeubles.has(rad)) immeubles.set(rad, { radical: rad, type, ilot, bats: [] });
    immeubles.get(rad).bats.push(bat);
    return { bat, ilot, type, niveaux, rad };
  });

  if (erreurs.length) return { dejaFait: false, erreurs, infos, corrections, stock: stockAvant, lignes: [], stats: {} };

  // 3) renumérotation en cascade + création des R+4
  let compteur = 1;
  batiments.forEach((b) => {
    [...NIVEAUX, 'R+4'].forEach((niv) => {
      let liste;
      if (niv === 'R+4') {
        liste = b.niveaux['R+3'].map((src) => {
          const n = {
            id: prochainId++, projet: 'CSE', ilot: b.ilot, bat: b.bat, etage: 'R+4', appt: '',
            type: src.type, superf: src.superf, prix: src.prix, statut: 'DISPONIBLE',
            position: src.position || '', orient: src.orient || '', dossier: '', nom: '',
            ajouteParUsername: 'migration-r4', ajouteLe: quand, creeParMigrationR4: true,
          };
          stock.push(n); nouveaux.push(n);
          return n;
        });
      } else liste = b.niveaux[niv];
      liste.forEach((a) => {
        if (!a.creeParMigrationR4) a.ancienAppt = a.appt;
        a.appt = pad(compteur++);
        a.bat = b.bat; a.ilot = b.ilot;
        a.migrationR4 = true;
      });
    });
  });
  const totalReguliers = compteur - 1;

  // 4) penthouses : rattachement des existants, création des manquants
  let phExistants = 0, phCrees = 0;
  const ordreImm = [...immeubles.values()];
  const restants = new Set(pents);
  ordreImm.forEach((imm) => {
    const quota = NB_PENTHOUSES(imm.type);
    const siens = pents.filter((p) => radical(p.bat) === imm.radical);
    siens.forEach((p) => restants.delete(p));
    const liste = siens.slice();
    if (liste.length > quota) infos.push(`Immeuble ${imm.radical} : ${liste.length} penthouses déjà en stock pour ${quota} prévu(s).`);
    while (liste.length < quota) {
      const n = {
        id: prochainId++, projet: 'CSE', ilot: imm.ilot, bat: imm.radical, etage: 'PENTHOUSE', appt: '',
        type: 'PH ' + imm.type, superf: 0, prix: 0, statut: NON_OUVERT,
        position: '', orient: '', dossier: '', nom: '',
        ajouteParUsername: 'migration-r4', ajouteLe: quand, creeParMigrationR4: true,
      };
      stock.push(n); nouveaux.push(n); liste.push(n); phCrees++;
    }
    liste.forEach((p, i) => {
      if (!p.creeParMigrationR4) {
        p.ancienAppt = p.appt; phExistants++;
        if (p.statut === 'DISPONIBLE') {
          p.statut = NON_OUVERT;
          infos.push(`Le penthouse « ${p.ancienAppt} » (immeuble ${imm.radical}) était « disponible » : il passe en « non ouvert à la vente ».`);
        }
      }
      p.appt = quota === 1 ? `PH-${imm.radical}` : `PH-${imm.radical}-${i + 1}`;
      p.bat = imm.radical; p.ilot = imm.ilot; p.etage = 'PENTHOUSE';
      p.migrationR4 = true;
    });
  });
  restants.forEach((p) => infos.push(`Penthouse « ${p.appt} » (bât. ${p.bat}) non rattaché à un immeuble connu : laissé tel quel.`));

  // 5) tableau de correspondance
  const lignes = tableau(stock);
  const attribues = lignes.filter((l) => l.dossier && !l.nouveauStock && change(l));
  const stats = {
    immeubles: immeubles.size, batiments: batiments.length,
    reguliersAvant: reguliers.length, reguliersApres: totalReguliers, r4Crees: nouveaux.filter((n) => n.etage === 'R+4').length,
    penthousesExistants: phExistants, penthousesCrees: phCrees, penthousesTotal: phExistants + phCrees,
    appartementsRenumerotes: lignes.filter((l) => !l.nouveauStock && change(l)).length,
    dossiersImpactes: attribues.length,
    parType: ['F2', 'F3', 'F4'].reduce((o, t) => { o[t] = stock.filter((a) => estCSE(a) && a.type === t).length; return o; }, {}),
    etiquettesCorrigees: corrections.length,
  };
  return { dejaFait: false, erreurs, infos, corrections, stock, lignes, stats };
}

const change = (l) => (/^\d+$/.test(String(l.ancien)) && /^\d+$/.test(String(l.nouveau))
  ? Number(l.ancien) !== Number(l.nouveau) : String(l.ancien) !== String(l.nouveau));

function tableau(stock) {
  return stock
    .filter((a) => estCSE(a) && a.migrationR4)
    .map((a) => ({
      id: a.id, ancien: a.ancienAppt || '', nouveau: a.appt, bat: a.bat, ilot: a.ilot, etage: a.etage, type: a.type,
      statut: a.statut, dossier: a.dossier || '', client: a.nom || '', nouveauStock: !!a.creeParMigrationR4,
    }))
    .sort((x, y) => String(x.nouveau).localeCompare(String(y.nouveau), 'fr', { numeric: true }));
}

// -------------------------------------------------- mise à jour des copies de numéro
function majCopies(stockApres, appliquer) {
  const parId = new Map(stockApres.filter((a) => a.migrationR4).map((a) => [String(a.id), a]));
  const rapport = {};
  nomsACorriger().forEach((nom) => {
    const data = readAll(nom);
    if (!Array.isArray(data) || !data.length) return;
    let n = 0;
    const visiter = (o) => {
      if (Array.isArray(o)) { o.forEach(visiter); return; }
      if (!o || typeof o !== 'object') return;
      if (o.stockId != null && parId.has(String(o.stockId))) {
        const s = parId.get(String(o.stockId));
        let change = false;
        if ('porte' in o && o.porte !== s.appt) { o.porte = s.appt; change = true; }
        ['ilot', 'bat', 'etage'].forEach((k) => { if (k in o && o[k] !== s[k]) { o[k] = s[k]; change = true; } });
        if (change) n++;
      }
      Object.keys(o).forEach((k) => visiter(o[k]));
    };
    visiter(data);
    if (n) { rapport[nom] = n; if (appliquer) rapport['_a_ecrire_' + nom] = data; }
  });
  return rapport;
}

function csv(lignes) {
  const e = (v) => `"${String(v == null ? '' : v).replace(/"/g, '""')}"`;
  const tete = ['Ancien n°', 'Nouveau n°', 'Immeuble / bâtiment', 'Îlot', 'Étage', 'Type', 'Statut', 'Dossier', 'Client', 'Numéro modifié', 'Nouvel appartement'];
  const corps = lignes.map((l) => [l.ancien, l.nouveau, l.bat, l.ilot, l.etage, l.type, l.statut, l.dossier, l.client, !l.nouveauStock && change(l) ? 'oui' : '', l.nouveauStock ? 'oui' : '']);
  return '\ufeff' + [tete, ...corps].map((r) => r.map(e).join(';')).join('\r\n');
}

// ------------------------------------------------------------------------ routes
router.get('/apercu', autorise, (req, res) => {
  const r = calculer(readAll('stock'));
  const copies = r.dejaFait ? {} : majCopies(r.stock, false);
  Object.keys(copies).forEach((k) => { if (k.startsWith('_a_ecrire_')) delete copies[k]; });
  res.json({
    dejaFait: !!r.dejaFait, erreurs: r.erreurs, infos: r.infos, corrections: r.corrections,
    stats: r.stats, copiesAMettreAJour: copies, lignes: r.lignes,
  });
});

router.get('/correspondance.csv', autorise, (req, res) => {
  const stock = readAll('stock');
  const r = stock.some((a) => a.migrationR4) ? { lignes: tableau(stock), erreurs: [] } : calculer(stock);
  if (r.erreurs.length) return res.status(409).json({ error: r.erreurs.join(' ') });
  res.setHeader('Content-Type', 'text/csv; charset=utf-8');
  res.setHeader('Content-Disposition', 'attachment; filename="correspondance-numeros-CSE.csv"');
  res.send(csv(r.lignes));
});

router.post('/appliquer', autorise, async (req, res) => {
  try {
    if ((req.body || {}).confirmation !== 'MIGRER R+4') {
      return res.status(400).json({ error: 'Confirmation manquante : taper exactement « MIGRER R+4 ».' });
    }
    const stockAvant = readAll('stock');
    const r = calculer(stockAvant);
    if (r.dejaFait) return res.status(409).json({ error: 'La migration a déjà été appliquée.' });
    if (r.erreurs.length) return res.status(409).json({ error: 'Migration impossible : ' + r.erreurs.join(' ') });

    // 1. sauvegarde complète avant toute modification
    const snap = { date: new Date().toISOString().slice(0, 10), genereLe: new Date().toISOString(), par: req.user.username, data: {} };
    ['stock', ...nomsACorriger()].forEach((nom) => { snap.data[nom] = readAll(nom); });
    await writeAll('avant_r4', [snap]);
    const relu = readAll('avant_r4');
    if (!relu[0] || relu[0].genereLe !== snap.genereLe) {
      return res.status(500).json({ error: "Sauvegarde préalable impossible : rien n'a été modifié." });
    }

    // 2. copies dans les dossiers, puis stock
    const rapport = majCopies(r.stock, true);
    const aEcrire = Object.keys(rapport).filter((k) => k.startsWith('_a_ecrire_'));
    for (const k of aEcrire) await writeAll(k.slice('_a_ecrire_'.length), rapport[k]);
    await writeAll('stock', r.stock);
    const copies = {};
    Object.keys(rapport).forEach((k) => { if (!k.startsWith('_a_ecrire_')) copies[k] = rapport[k]; });
    console.log(`✅ Migration R+4 appliquée par ${req.user.username} :`, JSON.stringify(r.stats));
    res.json({ ok: true, stats: r.stats, copiesMisesAJour: copies, infos: r.infos });
  } catch (e) {
    console.error('Migration R+4 :', e);
    res.status(500).json({ error: 'Erreur pendant la migration : ' + e.message });
  }
});

router.post('/restaurer', autorise, async (req, res) => {
  try {
    if ((req.body || {}).confirmation !== 'RESTAURER') {
      return res.status(400).json({ error: 'Confirmation manquante : taper exactement « RESTAURER ».' });
    }
    const snap = readAll('avant_r4')[0];
    if (!snap || !snap.data) return res.status(404).json({ error: 'Aucune sauvegarde « avant R+4 » disponible.' });
    const noms = Object.keys(snap.data);
    for (const nom of noms) await writeAll(nom, snap.data[nom]);
    console.log(`⏪ Restauration d'avant R+4 effectuée par ${req.user.username}.`);
    res.json({ ok: true, restaure: noms, sauvegardeDu: snap.genereLe });
  } catch (e) {
    res.status(500).json({ error: 'Erreur pendant la restauration : ' + e.message });
  }
});

router.get('/sauvegarde-avant', autorise, (req, res) => {
  const snap = readAll('avant_r4')[0];
  if (!snap) return res.status(404).json({ error: 'Aucune sauvegarde disponible.' });
  res.setHeader('Content-Disposition', 'attachment; filename="sauvegarde-avant-R4.json"');
  res.json(snap);
});

function penthouses() {
  return readAll('stock').filter((a) => estCSE(a) && a.etage === 'PENTHOUSE');
}
router.get('/penthouses', autorise, (req, res) => {
  const l = penthouses();
  res.json({
    total: l.length,
    bloques: l.filter((a) => a.statut === NON_OUVERT).length,
    ouverts: l.filter((a) => a.statut === 'DISPONIBLE').length,
    attribues: l.filter((a) => a.statut === 'ATTRIBUÉ' || a.statut === 'RÉSERVÉ').length,
    sansPrix: l.filter((a) => a.statut === NON_OUVERT && !(Number(a.prix) > 0)).length,
  });
});

// Ouvrir / refermer à la vente (en lot). Un penthouse sans prix n'est jamais ouvert.
router.post('/ouverture', autorise, async (req, res) => {
  try {
    const { ouvrir, immeuble } = req.body || {};
    const stock = readAll('stock');
    let n = 0, sansPrix = 0;
    stock.forEach((a) => {
      if (!estCSE(a) || a.etage !== 'PENTHOUSE') return;
      if (immeuble && radical(a.bat) !== radical(immeuble)) return;
      if (a.dossier) return;
      if (ouvrir && a.statut === NON_OUVERT) {
        if (!(Number(a.prix) > 0)) { sansPrix++; return; }
        a.statut = 'DISPONIBLE'; n++;
      } else if (!ouvrir && a.statut === 'DISPONIBLE') { a.statut = NON_OUVERT; n++; }
    });
    if (n) await writeAll('stock', stock);
    res.json({ ok: true, modifies: n, ignoresSansPrix: sansPrix });
  } catch (e) {
    res.status(500).json({ error: e.message });
  }
});

module.exports = router;
module.exports._test = { calculer, tableau, csv, majCopies };
