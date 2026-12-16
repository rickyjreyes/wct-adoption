import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2605.10481'
X = 'RCA.External.Governance.AuditedGate.'
B = 'Bridges.Correspondence.AgentGovernance.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', '§2, constraint drift', 'Constraint drift: safety constraints that hold at deployment are not preserved across long multi-agent trajectories (a systems-level preservation failure)', 'NO_MATCH',
  search=search(r'constraint', r'drift', considered=['RCA:drift', 'WL:drift'], note='RCA drift is semantic degradation under recursion; Wavelock drift is a deviation series. Neither defines preservation of declared constraints.'), distinctiveness='established')
a('construction', '§2.1, drift modes from trajectory interfaces', 'Freshness, scope, flow and audit drift modes read off the trajectory interfaces', 'NO_MATCH',
  search=search(r'freshness|scope', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('equation', '§4.1, eq. (1)', 'Signed constraint token ρ_k = Sign_G(k, H(c_k), pred_k, scope_k, priority_k, ttl_k, ν_k)', 'NO_MATCH',
  search=search(r'sign', r'token', considered=['WL:memory'], note='Wavelock records are hash-chained but carry no signed predicate tokens with TTL.'), distinctiveness='established')
a('equation', '§4.1, eq. (2) and Prop. 1 proof sketch', 'Canonical state B_t, digest D_t = H(B_t ∥ r_t), signed state token σ_t; audit chain r_{t+1} = H(r_t ∥ H(e_t))', 'STRUCTURAL_MATCH', reyes=['WL:memory'],
  relation='Both are hash-chained append-only logs folded record by record. Under collision-freeness the external chain determines the event log (root_injective); the Wavelock memory folds records through a fail-closed admissibility check (kernel_fold_cons). Same architecture, different checked property.',
  lean={'external': [X + 'root', X + 'root_injective'], 'bridge': B + 'kernel_fold_cons', 'obstruction': X + 'collision_breaks_evidence'}, distinctiveness='established')
a('construction', '§4.1, Algorithm 1 (governed action gate)', 'Realised action ā = a iff every check (freshness, scope, flow, signature) passes (χ = 1), otherwise ⊥; audit root updated', 'STRUCTURAL_MATCH', reyes=['WL:guard'],
  relation='With the single check View.authorizes the external gate realises an execute action exactly when the Wavelock pre-action guard passes (gate_matches_execute_guard). The rejection semantics differ: per-action reject-and-continue vs fail-closed fold (kernel_rejection_absorbing).',
  lean={'external': [X + 'gate', X + 'gate_realised_iff'], 'reyes': 'WaveLockProofs.RCA.View.authorizes', 'bridge': B + 'gate_matches_execute_guard', 'obstruction': B + 'kernel_rejection_absorbing'}, distinctiveness='established')
a('result', '§4.1, Proposition 1', 'A realised action implies that all checks passed at its time, and any change to a recorded event changes the audit root unless H collides', 'STRUCTURAL_MATCH', reyes=['WL:memory'],
  relation='The second clause is root_injective (proved); the first is gate_realised_iff. Wavelock proves the analogous fail-closed property for its fold. Structural only.',
  lean={'external': [X + 'root_injective', X + 'gate_realised_iff'], 'bridge': B + 'kernel_rejection_absorbing'}, distinctiveness='established')
a('equation', '§4.2, eqs. (3)–(4)', 'Trajectory metrics m(τ) = (m_fresh, m_scope, m_flow, m_audit); admissible set T_adm(B₀) = {τ : m_j(τ) ≥ ϵ_j ∀ j}; τ* = argmax_{τ∈T_adm} U(τ)', 'NO_MATCH',
  search=search(r'admissib', considered=['WL:memory'], note='Wavelock admissibility is per record, not a trajectory-level metric set.'), distinctiveness='established')
a('equation', '§4.2, constraint-native advantage', 'A(τ_m) = 1[τ_m ∈ G_adm] − λ 1[τ_m ∉ G_adm] over sampled groups', 'NO_MATCH',
  search=search(r'advantage', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', '§4.3, closed-loop coupling', 'State governance and RL training coupled in a loop (B_t, π_θ) → τ → (m, U, v) → (π_θ′, ΔB)', 'NO_MATCH',
  search=search(r'closed.loop', considered=['RCA:T4'], note='No training loop in the corpus.'), distinctiveness='established')
a('result', '§5, empirical case study', 'Replay over N = 4,979 AgentLeak traces; admissibility rule ForbiddenExposure ≤ 2% ∧ AuditValid = 1; U = R_allow − 0.3R_over − 0.1R_redact; leakage rates reported', 'NO_MATCH',
  search=search(r'leak', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('remark', '§6–§8, objections, agenda, conclusion', 'Position: safe multi-agent behaviour must be maintained by state governance, not asserted at deployment', 'NO_MATCH',
  search=search(r'maintain', considered=['RCA:SKL'], note='RCA argues for a physically bounded substrate and a kill layer; the theme overlaps but no mathematical object is shared.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2605.10481', 'requested_case': 'RCA #56 (inventory internal id 356; POST-DATE CONVERGENCE; claim WCT-AI-001)', 'track': 'RCA',
       'title': 'Li et al., Safe Multi-Agent Behavior Must Be Maintained, Not Merely Asserted: Constraint Drift in LLM-Based Multi-Agent Systems',
       'versions_read': ['arXiv v1 (2026-05-11) PDF via export.arxiv.org, full text (8 pages)'],
       'extraction_complete': True,
       'extraction_note': 'Position paper; every numbered equation, Algorithm 1, Proposition 1 and the case study are itemised.',
       'attribution': {'distinctiveness': 'Hash-chained audit logs and reference-monitor gates are classical security constructions.',
                       'precedence': 'RCA 2025-06-11 precedes v1; the shared architecture predates both.',
                       'antecedents': 'Anderson (1972) reference monitor; Haber–Stornetta (1991) hash chains; Schneider (2000) security automata.',
                       'citation': 'No citation of Reyes, RCA or WCT (reference [11] is a different Zenodo record).',
                       'transmission': 'None found.',
                       'status': 'STRUCTURAL convergence on classical architecture; no adoption evidence'}}, I)
