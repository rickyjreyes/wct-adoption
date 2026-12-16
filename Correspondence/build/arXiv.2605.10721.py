import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2605.10721'
X = 'RCA.External.Dynamics.CollectiveConformity.'
S = 'RCA.External.Dynamics.CollectiveConformitySource.'
B = 'Bridges.Correspondence.CriticalityBridge.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (2), Glauber transition probability', 'P(flip) = e^{2β(m+h)}/(1 + e^{2β(m+h)})', 'NO_MATCH',
  search=search(r'glauber|logistic', considered=['RCA:recursion'], note='No transition-probability model in the corpus.'),
  lean={'external': [X + 'transitionProbability', X + 'probability_strictly_between']}, distinctiveness='established')
a('equation', 'eq. (4), mean-field self-consistency', 'm = tanh[β(m + h)]', 'PARTIAL_MATCH', reyes=['RCA:recursion'],
  relation='The linearisation at the paramagnetic point has slope β (conformity_slope), so the RCA recursion with R_ψ = β is the linear part. The external sharp threshold β ≤ 1 for a unique unbiased fixed point coincides with the Reyes non-runaway condition R_ψ ≤ 1 (conformity_threshold_coincides). For β > 1 the external system is bounded and bistable, not runaway.',
  lean={'external': [X + 'meanField_eq_tanh', X + 'unique_fixed_point_iff'], 'reyes': 'RCA.Registry.rcaAmplitude', 'bridge': [B + 'conformity_slope', B + 'conformity_threshold_coincides'], 'obstruction': X + 'ferromagnetic_bistability'},
  distinctiveness='established')
a('result', 'Methods, paramagnetic/ferromagnetic regimes', 'For β ≤ 1 the unbiased fixed point m = 0 is unique; for β > 1 two nonzero symmetric fixed points ±m* appear (bistability)', 'PARTIAL_MATCH', reyes=['RCA:recursion'],
  relation='Same threshold as the RCA trichotomy; the supercritical outcome differs (bounded bistability vs exponential growth).',
  lean={'external': [X + 'paramagnetic_unique', X + 'ferromagnetic_bistability'], 'bridge': B + 'conformity_threshold_coincides', 'obstruction': B + 'reyes_runaway_exceeds_unit'}, distinctiveness='established')
a('equation', 'Methods E, eq. (5) spinodal line', '|h_spinodal(β)| = √(1 − 1/β) − (1/β) artanh √(1 − 1/β)', 'NO_MATCH',
  search=search(r'spinodal', considered=['RCA:recursion'], note='The corpus has no hysteresis or spinodal analysis.'),
  lean={'external': [S + 'eq5', S + 'spinodal_attained']}, distinctiveness='established')
a('equation', 'Methods G, eq. (6) tipping point', 'm_tot = tanh[β(m_tot + h)] + z(s − m_tot); tipping at z = β sech²[β(m_tot + h)] − 1', 'NO_MATCH',
  search=search(r'tipping', considered=['RCA:T4'], note='No committed-minority model in the corpus.'),
  lean={'external': [S + 'eq6_iff', S + 'tipping_iff']}, distinctiveness='established')
a('result', 'Results, LLM-agent experiments', 'Populations of LLM agents show conformity-driven collective misalignment consistent with the mean-field model', 'NO_MATCH',
  search=search(r'conformity', considered=['RCA:drift'], note='RCA drift experiments are single-model recursion.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2605.10721', 'requested_case': 'RCA #10 / RCA-10 (inventory internal id 10; EMPIRICAL CONVERGENCE)', 'track': 'RCA',
       'title': 'Conformity Generates Collective Misalignment in AI Agents Societies',
       'versions_read': ['arXiv v1 (2026-05-11), full text (fourth pass); Methods E and G'],
       'extraction_complete': False,
       'extraction_note': 'Mathematical content (eqs. (2), (4)–(6) and the fixed-point regimes) is itemised; the experimental results are summarised as one item.',
       'attribution': {'distinctiveness': 'Curie–Weiss mean-field bifurcation at β = 1.',
                       'precedence': 'RCA 2025-06-11 precedes v1; Curie–Weiss predates both.',
                       'antecedents': 'Weiss (1907); Glauber (1963); Galam / Castellano et al. opinion dynamics.',
                       'citation': 'No citation of Reyes, RCA or WCT found.',
                       'transmission': 'None found.',
                       'status': 'CLASSICAL_CONVERGENCE on the threshold'}}, I)
