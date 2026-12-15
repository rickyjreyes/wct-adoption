import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'doi:10.5281/zenodo.21195612'
G = 'Bridges.Correspondence.GreenDressedKoide.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('result', 'Title (the only accessible text)', 'The lepton mass ratio (Koide relation) as an exact 45° topological inclination', 'CONDITIONAL_MATCH', reyes=['KO:2', 'KO:1'],
  relation='Proved (existing bridge): Q = 2/3 iff the vector (√m_e, √m_μ, √m_τ) makes cos²θ = 1/2, i.e. θ = 45°, with (1, 1, 1) (koide_iff_foot, through R14 Q·cos²θ = 1/3). The match holds only if the title\'s "inclination" is this angle; the paper\'s own definition (in the "DSM-861 vorton manifold") could not be read.',
  assumptions=['"45° inclination" read as Foot\'s angle between (√m_i) and (1, 1, 1); the source text was not accessible', 'positive masses'],
  lean={'reyes': ['ReleaseProofs.R14.koideFromRoots', G + 'footCosSq'], 'bridge': [G + 'koide_iff_foot', G + 'footCosSq_eq_r14']},
  generic_overlap='Foot (1994) gave the 45° reading of the Koide relation; it is standard.', distinctiveness='established')
a('construction', 'Title and abstract-level framing (text inaccessible)', 'DSM-861 vorton manifold as the geometric origin of the inclination', 'UNRESOLVED',
  rationale='Zenodo is unreachable from this environment and no other copy was found (no arXiv or Crossref record). The construction cannot be transcribed, so no classification is possible. Candidate Reyes items for a later comparison: KO:14, KO:29 (circle parametrisation), LCF:57.')
write({'pid': P, 'permanent_id': '10.5281/zenodo.21195612', 'doi': '10.5281/zenodo.21195612', 'requested_case': '#4 (inventory physics rank 4; POST-DATE CONVERGENCE; no related claim recorded)', 'track': 'WCT',
       'title': 'Aksman, The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold: The Lepton Mass Ratio as an Exact 45° Topological Inclination',
       'versions_read': ['inventory title only; Zenodo record unreachable (proxy refusal)'],
       'extraction_complete': False,
       'extraction_note': 'PROVISIONAL. Only the title could be read, so N is a lower bound and every ratio over N is provisional. Earlier reduced-model work (External/Mass/VortonKoide.lean, WCT-04) is not a transcription of the source.',
       'attribution': {'distinctiveness': 'The one checkable claim (Koide ⇔ 45°) is Foot\'s 1994 reformulation, established mathematics.',
                       'precedence': 'Source date unknown (record not reachable); KO in-text 2025-12-10.',
                       'antecedents': 'Unknown (text inaccessible).',
                       'citation': 'Unknown (text inaccessible).',
                       'transmission': 'Unknown.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label; source inaccessible; attribution unresolved'}}, I)
