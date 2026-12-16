import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2603.04474'
X = 'RCA.External.Cascades.ErrorCascade.'
B = 'Bridges.Correspondence.CriticalityBridge.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', '§II.A, Definition 1 (false consensus)', 'False consensus: system-level error coverage S(t) = (1/n) Σ sᵢ(t) exceeds a preset critical threshold τ ∈ (0, 1) and remains above it for a prescribed number of consecutive rounds', 'NO_MATCH',
  search=search(r'consensus', r'threshold', considered=['RCA:drift', 'WL:drift'], note='RCA drift thresholds concern semantic drift of one model under recursion; Wavelock anchoredDetects latches a single deviation series. Neither defines a population-coverage threshold with a persistence window.'), distinctiveness='established')
a('definition', '§II.A, Definition 2 (propagation as adoption)', 'Binary adoption indicator Xᵢ(t) ∈ {0, 1} for one tracked atomic claim; sᵢ(t) = E[Xᵢ(t)] under an individual-based mean-field (IBMF) closure of the independent-cascade (IC) mechanism', 'NO_MATCH',
  search=search(r'adoption', r'mean.field', considered=['RCA:recursion'], note='RCA:recursion tracks expected active symbolic units A_t, not per-agent adoption probabilities on a graph.'), distinctiveness='established')
a('equation', '§II.B, one-step evolution', 'sᵢ(t+1) = (1 − δ) sᵢ(t) + (1 − sᵢ(t)) fᵢ', 'STRUCTURAL_MATCH', reyes=['RCA:T4'],
  relation='One step is an instance of the RCA Theorem 4 load balance L_{t+1} = L_t + R_prop − R_corr with R_prop = (1 − s)f and R_corr = δs; the T4 stability criterion R_prop < R_corr is exactly the condition for the state to decrease. T4 is a generic balance identity, so the match is structural.',
  lean={'external': [X + 'update', X + 'update_mem_unit'], 'bridge': [B + 'cascade_is_T4_step', B + 'cascade_T4_stability']}, distinctiveness='established')
a('equation', '§II.B, product-form infection', 'fᵢ^prod = 1 − ∏_{j∈N(i)} (1 − β aᵢⱼ sⱼ)', 'NO_MATCH',
  search=search(r'product', r'infection', considered=['RCA:recursion'], note='No independent-cascade infection function in the corpus.'),
  lean={'external': [X + 'fprod', X + 'fprod_mem_unit', X + 'one_sub_prod_le_sum']},
  rationale='Formalised: f^prod ∈ [0, 1] and f^prod ≤ Σ xⱼ (the linearisation is an upper bound).', distinctiveness='established')
a('equation', '§II.B, Poisson-form infection', 'fᵢ^pois = 1 − exp(−β Δt Σ aᵢⱼ sⱼ)', 'NO_MATCH',
  search=search(r'poisson', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('equation', '§II.B, spectral threshold indicator', 'Linearisation s(t+1) ≈ ((1 − δ)I + βA)s(t); dominant growth factor (1 − δ) + βρ(A); early amplification iff βρ(A) > δ', 'PARTIAL_MATCH', reyes=['RCA:recursion'],
  relation='Along an eigenvector of A with eigenvalue λ the linearised cascade is exactly the RCA recursion A_{t+1} = R_ψ A_t with R_ψ = (1 − δ) + βλ, and the external criterion is R_ψ > 1. The nonlinear external state stays in [0, 1], while the Reyes supercritical recursion is unbounded, so only the linear regime matches.',
  lean={'external': [X + 'linearStep_iterate_eigen', X + 'amplification_iff'], 'reyes': ['RCA.Registry.rcaAmplitude'], 'bridge': [B + 'cascade_eigenmode_is_reyes', B + 'expectedActivation_eq_registry'], 'obstruction': [B + 'reyes_runaway_exceeds_unit', B + 'cascade_nonlinear_bounded']},
  distinctiveness='established')
a('equation', '§II.B, auxiliary risk criterion', 'R ≈ βρ(A)/δ, with R > 1 the amplification regime (ill-conditioned as δ → 0)', 'PARTIAL_MATCH', reyes=['RCA:recursion'],
  relation='For δ > 0, R > 1 ⟺ βρ(A) > δ ⟺ R_ψ = (1 − δ) + βρ(A) > 1: the same threshold as the RCA criticality R_ψ vs R_c = 1.',
  lean={'external': X + 'amplification_iff', 'bridge': B + 'cascade_threshold'}, distinctiveness='established')
a('result', '§II.C, Table I and Fig. 3', 'Fitted (β, δ) per topology (centralized, layered, layered-horizontal, decentralized) for product and Poisson forms; product form MSE ~10⁻³; Poisson pushes β to 1 and δ to 0', 'NO_MATCH',
  search=search(r'topology', considered=[], note='No fitted propagation parameters in the corpus.'), distinctiveness='established')
a('result', '§III.A, Vulnerability I (cascade amplification)', 'A single injected atomic falsehood reaches high coverage within a few rounds in mesh and centralized workflows; role assignment does not stop propagation', 'NO_MATCH',
  search=search(r'cascade', considered=['RCA:recursion'], note='RCA predicts supercritical runaway qualitatively; no multi-agent experiment.'), distinctiveness='established')
a('result', '§III.B, Vulnerability II (topological fragility)', 'Seeding at the node maximising the principal eigenvector [u₁]_v maximises spread; supervisor nodes limit spread in centralized topologies', 'NO_MATCH',
  search=search(r'eigenvector', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§III.C, Vulnerability III (consensus inertia)', 'Once a claim is adopted widely, later correction becomes progressively harder (consensus inertia)', 'NO_MATCH',
  search=search(r'inertia', considered=['RCA:T4'], note='RCA T4 balances propagation against correction but gives no inertia law.'), distinctiveness='established')
a('construction', '§IV, genealogy-based governance layer', 'Atomic claim decomposition, lineage graph, three-stage verification (screening, policy routing, risk arbitration), blocking with rollback or release', 'NO_MATCH',
  search=search(r'rollback', r'lineage', considered=['WL:memory', 'WL:guard'], note='Wavelock memory is a fail-closed hash-chained record fold with a sticky latch; it has no claim decomposition, lineage graph or rollback.'), distinctiveness='established')
a('result', '§V, experiments (BICR, safe completion, cost of safety)', 'Governance plug-in raises BICR (0.89 → 0.93–0.94) and limits propagation at higher token cost', 'NO_MATCH',
  search=search(r'governance', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2603.04474', 'requested_case': 'RCA #19 (inventory internal id 319; EMPIRICAL CONVERGENCE; claim WCT-AI-001)', 'track': 'RCA',
       'title': 'Xie et al., From Spark to Fire: Modeling and Mitigating Error Cascades in LLM-Based Multi-Agent Collaboration',
       'versions_read': ['arXiv v1 (2026-03-04) PDF via export.arxiv.org, full text'],
       'extraction_complete': False,
       'extraction_note': 'Every equation of §II is itemised. §III–§V are enumerated at the level of their stated findings, not every numeric table entry, so the record is provisional.',
       'attribution': {'distinctiveness': 'The amplification criterion βρ(A) > δ is the classical SIS network-epidemic threshold.',
                       'precedence': 'RCA original release 2025-06-11 precedes v1 (2026-03-04); the threshold construction predates both.',
                       'antecedents': 'Galton–Watson branching; Wang et al. (2003), Chakrabarti et al. (2008) epidemic thresholds; independent-cascade model (Kempe–Kleinberg–Tardos 2003).',
                       'citation': 'No citation of Reyes, RCA or WCT in v1 (full text searched).',
                       'transmission': 'None found.',
                       'status': 'CLASSICAL_CONVERGENCE on the linear threshold; no adoption evidence'}}, I)
