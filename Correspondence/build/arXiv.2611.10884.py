import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.10884'
X = 'RCA.External.Governance.ProcedureFSM.'
B = 'Bridges.Correspondence.AgentGovernance.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', '§3, workflow', 'Workflow W = (S, s₀, s_exit, P, Δ): finite states, start, exit, per-state admitted tool calls P(s) (allow/deny rules over tool name and arguments), guarded transitions Δ', 'STRUCTURAL_MATCH', reyes=['WL:guard'],
  relation='P(s) plays the role of the Wavelock prohibited-action set in View.authorizes; both are guarded transition systems (fsm_is_gated_with_stay, gate_matches_execute_guard).',
  lean={'external': X + 'step', 'bridge': [B + 'fsm_is_gated_with_stay']}, distinctiveness='established')
a('equation', '§3, eq. (2)', 's_{t+1} = s′ ⟺ τ_t = s′ ∧ g_{s_t→s′}(h_t); otherwise s_{t+1} = s_t', 'STRUCTURAL_MATCH', reyes=['WL:memory'],
  relation='A gated step whose rejection default is to stay; the Wavelock fold is a gated step whose rejection is absorbing failure. Same abstraction, provably different rejection semantics.',
  lean={'external': [X + 'step_rejected', X + 'step_accepted', X + 'reachable_cases'], 'bridge': B + 'fsm_is_gated_with_stay', 'obstruction': B + 'kernel_rejection_absorbing'}, distinctiveness='established')
a('equation', '§3, eq. (3)', 'End of turn ⟺ s_t = ⊥ ∨ s_t ∈ S_pause; the runtime refuses to let the agent stop early', 'NO_MATCH',
  search=search(r'pause', considered=['WL:memory'], note='No turn-termination rule in the corpus.'), distinctiveness='established')
a('construction', '§3, runtime and remind-loop baseline', 'Executable runtime enforcing the FSM versus a remind-loop baseline that re-injects instructions', 'NO_MATCH',
  search=search(r'remind', considered=['RCA:drift'], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§5, eq. (7)', 'Fidelity-and-correctness FC = Σ 1[compliant(a) ∧ correct(a)]', 'NO_MATCH',
  search=search(r'complian', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§5, drift regime', 'A model drifts if remind-loop compliance < 80% and does not drift if ≥ 95%; FSM keeps compliance ≥ 95% in every seed; FSM − remind-loop +90.9 (7/8 seeds)', 'NO_MATCH',
  search=search(r'compliance', considered=['RCA:drift'], note='RCA drift forecasts are qualitative and concern semantic coherence, not procedure compliance.'), distinctiveness='established')
a('result', 'Appendix, preregistered predictions P1–P5 and falsification rule', 'P1–P5 (decisions, compliance, contrasts, no-harm accuracy, long horizon); falsification if mean FSM − remind-loop ≤ 0 or ≥ 4/8 seeds negative', 'NO_MATCH',
  search=search(r'falsif', considered=['RCA:drift'], note='RCA publishes a prediction ledger but no shared metric.'), distinctiveness='established')
a('result', 'Appendix, extension models', 'Qwen and Sonnet extensions; falsification triggered for Sonnet', 'NO_MATCH',
  search=search(r'extension', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.10884', 'requested_case': 'RCA #43 (inventory internal id 343; EMPIRICAL CONVERGENCE; claim WCT-AI-001)', 'track': 'RCA',
       'title': 'Sun et al., Keeping LLM Agents on Procedure: Executable Finite-State Control for Long-Horizon Instruction Fidelity',
       'versions_read': ['arXiv v1 (2026-11-07) PDF via export.arxiv.org, full text'],
       'extraction_complete': False,
       'extraction_note': 'Equations (2), (3) and (7) and the stated predictions are itemised; individual table cells are not, so the record is provisional.',
       'attribution': {'distinctiveness': 'Guarded finite-state control is classical.',
                       'precedence': 'RCA 2025-06-11 precedes v1 (2026-11-07); guarded commands predate both.',
                       'antecedents': 'Dijkstra (1975) guarded commands; Schneider (2000) security automata.',
                       'citation': 'No citation of Reyes, RCA or WCT in v1 (full text searched).',
                       'transmission': 'None found.',
                       'status': 'STRUCTURAL convergence on classical architecture; no adoption evidence'}}, I)
