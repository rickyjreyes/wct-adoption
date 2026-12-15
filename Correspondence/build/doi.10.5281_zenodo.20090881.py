import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'doi:10.5281/zenodo.20090881'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
note = 'Zenodo is unreachable from this environment and no other copy was found. The object cannot be transcribed, so no classification is possible.'
a('construction', 'Title (the only accessible text)', 'Kocik circle geometry for the Koide relation', 'UNRESOLVED',
  rationale=note + ' Candidate Reyes items for a later comparison: KO:14, KO:29 (Koide circle parametrisation).')
a('construction', 'Title', 'Diagonal Jordan Peirce data', 'UNRESOLVED', rationale=note + ' No Jordan-algebra object exists in the Reyes registry.')
a('construction', 'Title', 'Support-completed C₃ spectral sectors', 'UNRESOLVED',
  rationale=note + ' Candidate Reyes items: KO:42, LCF:62 (C₃ / circulant spectra).')
a('result', 'Title', 'Common reducts and proper extensions of Koide structures', 'UNRESOLVED', rationale=note)
write({'pid': P, 'permanent_id': '10.5281/zenodo.20090881', 'doi': '10.5281/zenodo.20090881', 'requested_case': '#54 (inventory physics rank 54; POST-DATE CONVERGENCE; no related claim recorded)', 'track': 'WCT',
       'title': 'The Clankers, Koide Common Reducts and Proper Extensions: Kocik Circle Geometry, Diagonal Jordan Peirce Data, and Support-Completed C3 Spectral Sectors',
       'versions_read': ['inventory title only; Zenodo record unreachable (proxy refusal)'],
       'extraction_complete': False,
       'extraction_note': 'PROVISIONAL. Only the title could be read; the four title components are recorded as unresolved items. N is a lower bound; ratios are provisional or unknown.',
       'attribution': {'distinctiveness': 'Undetermined (text inaccessible).',
                       'precedence': 'Unknown (record not reachable).',
                       'antecedents': 'Title cites Kocik\'s circle geometry.',
                       'citation': 'Unknown (text inaccessible).',
                       'transmission': 'Unknown.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label; source inaccessible; attribution unresolved'}}, I)
