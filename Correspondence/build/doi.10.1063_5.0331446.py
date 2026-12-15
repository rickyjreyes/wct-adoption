import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'doi:10.1063/5.0331446'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'Abstract (Crossref); title', 'Complex cubic–quintic Swift–Hohenberg equation on a 1D periodic interval and a 2D disk with Neumann conditions', 'UNRESOLVED',
  rationale='The equation is not printed in the abstract and the article is paywalled (no preprint found on arXiv). Candidates for a later comparison: PFF:14 (real cubic SH), WCT:E13 (complex cubic band-pass), D4:eq (cubic–quintic with (Δ + k²)²). The coefficients and the signs are needed before any classification.')
a('result', 'Abstract, sentences 2–3', 'Hopf (wave) bifurcations from u ≡ 0 at finite wavenumber k ≠ 0 with O(2) × S¹ symmetry; simultaneous traveling and standing waves', 'UNRESOLVED',
  rationale='Depends on the unseen linear operator. WCT:E12 has a finite-k band but real growth rate (no oscillatory Hopf frequency), which would make this at most a partial overlap once the equation is known.')
a('result', 'Abstract, sentences 3–4', 'Subcritical bifurcations with secondary bifurcations to modulated traveling waves and localized standing waves; homoclinic snaking under continuation', 'NO_MATCH',
  search=search(r'snaking', considered=['PFF:14', 'D4:compact'], note='No snaking or localized-pattern continuation in the corpus.'), distinctiveness='established')
a('result', 'Abstract, sentence 5', 'Gauge (phase) symmetry used to compute dynamic patterns as relative equilibria; tertiary bifurcations to two-frequency localized standing waves and drifting waves', 'NO_MATCH',
  search=search(r'relative equilibri', considered=['PFF:WZ'], note='PFF:WZ is a Wilczek–Zee connection on a mode bundle, not phase-symmetry reduction for continuation.'), distinctiveness='established')
a('result', 'Abstract, sentence 6', '2D disk: wall-attached rotating and standing waves, angular localisation into rotating spots and stationary breathing spots, tertiary bifurcations', 'NO_MATCH',
  search=search(r'breathing', r'wall', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Abstract, sentence 7', 'Direct numerical simulations of further structures, including dynamics in the disk bulk', 'NO_MATCH',
  search=search(r'disk', r'simulation', considered=[], note='Corpus simulations concern different equations.'), distinctiveness='established')
write({'pid': P, 'permanent_id': '10.1063/5.0331446', 'doi': '10.1063/5.0331446', 'requested_case': '#19 (inventory physics rank 19; POST-DATE CONVERGENCE; related claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Uecker, Verschueren, Knobloch, Localized dynamic patterns in the complex cubic-quintic Swift-Hohenberg equation in one and two dimensions',
       'versions_read': ['Crossref metadata and abstract (Chaos, issue 2026-07-01); full text paywalled; arXiv searched by author and title, no preprint found'],
       'extraction_complete': False,
       'extraction_note': 'PROVISIONAL. Abstract-level extraction only (6 items). The governing equation, coefficients and theorems are not available, so N is a lower bound and ratios are provisional.',
       'attribution': {'distinctiveness': 'Undetermined until the equation is read; the abstract-level results (snaking, relative equilibria, wall modes) have no Reyes counterpart.',
                       'precedence': 'PFF (related claim; in-text 2025-09-08 original, 2025-11-11 revision) precedes the 2026 publication. Uecker and Knobloch\'s earlier cubic–quintic SH work (arXiv 1904.01100, 2104.05852) precedes PFF. Precedence is not evidence of transmission.',
                       'antecedents': 'The authors\' earlier SH357 papers (arXiv 1904.01100, 2104.05852).',
                       'citation': 'Unknown: the Crossref reference list (48 entries) carries no unstructured text.',
                       'transmission': 'Unknown.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label; source inaccessible beyond the abstract; attribution unresolved'}}, I)
