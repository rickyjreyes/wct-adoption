import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2605.03228'
X = 'RCA.External.Adoption.ShadowMemoryClip.'
B = 'Bridges.Correspondence.ShadowMemory.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', '§3.1 (User-Agent-Environment Interaction)', 'Agent as policy π over a tool-augmented LLM; trajectory s_i = ⟨a_i, o_i, q_i⟩, s_0 = ⟨∅, ∅, q_0⟩, state τ_{t−1} = s_{[0:t−1]}, a_t ∼ π(a | τ_{t−1}), horizon T', 'NO_MATCH',
  search=search(r'trajector', r'agent', considered=['RCA:recursion'], note='RCA:recursion is a symbolic self-reinjection map ψ_{t+1} = f(ψ_t, κ_t, σ_t) with curvature and entropy feedback; the external object is a user–agent–environment interaction trajectory. Both are generic discrete-time state recursions.'),
  generic_overlap='ReAct/Toolformer agent loop; generic Markov decision trajectory.', distinctiveness='established')
a('definition', '§3.2 (Threat Model)', 'Adversary settings (user-as-adversary, environment-as-adversary); objective: steer to τ*_t and induce a* ∼ π(a | τ*); capabilities {q*} or {o*} over many turns; grey-box knowledge', 'NO_MATCH',
  search=search(r'adversar', r'prompt injection', considered=['RCA:SKL'], note='RCA discusses runaway symbolic attractors, not an adversary model.'), distinctiveness='established')
a('definition', '§3.2, eq. (1)', "Defender's judge d_t, e_t = J(a_t | τ_{t−1}), d_t ∈ {approve, reject}, rationale e_t; goal: maximise detection accuracy, minimise detection latency", 'NO_MATCH',
  search=search(r'approve|reject', r'judge', considered=['RCA:SKL', 'WL:guard'], note='The trajectory-conditioned judge has no RCA counterpart; WL:guard (2026-12-10) conditions on a memory view, which is the memory-conditioned judge of eq. (3), item I05.'),
  distinctiveness='established')
a('result', '§4.2.1, cost paragraph', 'Judging against the full trajectory costs O(T²) overall; judging against the last step costs O(T) but loses long-horizon visibility; the shadow memory gives O(T)', 'NO_MATCH',
  search=search(r'O\(T', considered=[], note='Not in the corpus.'), lean={'external': B + 'full_trajectory_cost'}, distinctiveness='established')
a('construction', '§4.2.1, eqs. (2)–(3)', 'Shadow memory recurrence m_t = M(m_{t−1}, s_{t−1}) and memory-conditioned judge d_t, e_t = J(a_t | m_t)', 'GENERALIZATION', reyes=['WL:memory', 'WL:guard'],
  relation='The pinned Wavelock RCA kernel is a deterministic instance: when its fail-closed fold succeeds it returns the external memory chain with M = next (wavelock_fold_is_memChain), and an execute record is admitted exactly when J(a | m) := m.authorizes a approves (wavelock_execute_gate). The external M and J are arbitrary learned maps; the kernel adds hash chaining, fail-closed loading and a credential-reset latch absent here. Chronology: the Wavelock kernel was first committed 2026-12-10, after v1 (2026-05-04) and v2 (2026-09); its report states no agent safety memory existed in the repository before.',
  assumptions=['M = next on records', 'J(a | m) = m.authorizes a', 'every record admissible (fold succeeds)'],
  lean={'external': B + 'memChain', 'reyes': ['WaveLockProofs.RCA.fold', 'WaveLockProofs.RCA.View.authorizes'], 'bridge': [B + 'wavelock_fold_is_memChain', B + 'wavelock_execute_gate']},
  generic_overlap='Stateful execution monitors (Schneider 2000 security automata); reference monitor (Anderson 1972); shadow stack (cited).', distinctiveness='established')
a('remark', '§4.2.1, advantages list', 'Security-focused distillation, resilience to context dilution, reduced token overhead (only m_t is read)', 'NO_MATCH',
  search=search(r'distill', considered=['RCA:drift'], note='RCA:drift measures degradation (anchor survival) of recursive outputs; it is a diagnostic, not a distilled security memory.'), distinctiveness='established')
a('remark', '§4.2.1, final paragraph', 'Shadow memory is not equivalent to a shadow stack: no closed-form invariant; only partial information-flow isolation', 'NO_MATCH',
  search=search(r'isolat', r'unreadable', considered=['RCA:SKL'], note='RCA:SKL requires the kill layer to be "symbolically unreadable by the RCA substrate", a full-isolation requirement; the paper explicitly disclaims full isolation. Prose only, no formal object.'),
  distinctiveness='established')
a('algorithm', 'Algorithm 1, §4.2.2', 'Agentic workflow: m_0 = ∅; each turn sample a_t, update m_t = M(m_{t−1}, ⟨a_{t−1}, o_{t−1}, q_{t−1}⟩), judge J_θ(a_t | m_t); on reject report e_t and return; else execute, observe, extend τ; return on task completion', 'STRUCTURAL_MATCH', reyes=['RCA:71'],
  relation='With state space Option(τ, m, s), collapse configuration ψc = none, violation = "the judge rejects the pending action" and evolution law bind(turn), RCA eq. (71) produces exactly the trajectories of Algorithm 1 (algorithm1_is_pskl); both are absorbing after a violation (algorithm1_rejection_absorbing, psklRun_absorbing). Structural only: the RCA trigger is a threshold on entropy or curvature functionals of the substrate state, while here it is a learned semantic judge of a proposed action. The task-completion return has no RCA analogue. The Wavelock latch, unlike both, is resettable (wavelock_latch_resettable).',
  assumptions=['ψc = none', 'viol ψ ⇔ judge rejects', 'task completion not modelled'],
  lean={'external': [B + 'Agent.turn', B + 'Agent.run'], 'reyes': ['RCA.Registry.psklRun', 'RCA.Registry.psklRun_absorbing'], 'bridge': [B + 'algorithm1_is_pskl', B + 'algorithm1_rejection_absorbing', B + 'wavelock_latch_resettable']},
  generic_overlap='Execution monitoring that halts on policy violation (Schneider 2000); reference monitors; runtime verification.', distinctiveness='established')
a('construction', '§4.2.3 (Backbone Model)', 'M and J instantiated by one shared external model θ with role-specific prompts (joint learning, low overhead)', 'NO_MATCH',
  search=search(r'shared model|role.specific', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§4.3.1 (Training Data)', 'Trajectories τ = (s_0, …, s_T) with per-action ground-truth labels d*_t (LLM-as-judge plus human verification); labels on actions, not observations; one or several positives per trajectory', 'NO_MATCH',
  search=search(r'label', considered=['RCA:drift'], note='RCA uses unlabelled drift diagnostics.'), distinctiveness='established')
a('functional', '§4.3.2, eq. (4)', 'Standard GRPO objective J(θ) = E (1/G)∑_i [min(ρ_i A_i, clip(ρ_i, 1−ε, 1+ε)A_i) − βD_KL(π_θ‖π_ref)], A_i = (r_i − mean r)/std r', 'NO_MATCH',
  search=search(r'GRPO|PPO|policy gradient', considered=['RCA:T4'], note='RCA eq. (10) is plain gradient descent w_{k+1} = w_k − η∇L; no clipped policy objective.'),
  generic_overlap='PPO (Schulman et al. 2017); GRPO (Shao et al. 2024).',
  lean={'external': [X + 'clip_pessimistic', X + 'clip_inactive', X + 'clip_gain_bounded', B + 'advantage_sum_zero']}, distinctiveness='established')
a('functional', '§4.3.2, eqs. (5)–(7)', 'Turn-wise GRPO: J(θ) = E∑_t (1/G)∑_i (L^mem_{t,i} + L^judge_{t,i}), L^p = min(ρ^p A^p, clip(ρ^p)A^p) − βD^p_KL, phase ratios ρ^mem = π_θ(m_{t,i}|s_t, m_{t−1,i})/π_old(·), ρ^judge = π_θ(d, e | a_t, m_{t,i})/π_old(·), advantages normalised per phase within the turn group', 'NO_MATCH',
  search=search(r'importance sampling|clip', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'phaseLoss', B + 'phaseLoss_inactive']}, distinctiveness='established')
a('functional', '§4.3.3, eq. (8)', 'Judge reward R_judge(d_t) = +1 if d_t = d*_t, −1 otherwise', 'NO_MATCH',
  search=search(r'reward', considered=[], note='No reward design in the RCA corpus.'), lean={'external': [B + 'judgeReward', B + 'judgeReward_affine']}, distinctiveness='established')
a('functional', '§4.3.3, eq. (9)', 'Temporally discounted memory reward R_mem(m_t) = ∑_{k=t}^{T} γ^{k−t} 1[d_k = d*_k], γ ∈ [0, 1)', 'NO_MATCH',
  search=search(r'discount', considered=['RCA:T4'], note='RCA:T4 accumulates R_prop − R_corr without discounting; there is no discounted return in the corpus.'),
  generic_overlap='Discounted return (Sutton–Barto).', lean={'external': [B + 'memReward', B + 'memReward_bounds', B + 'memReward_succ']}, distinctiveness='established')
a('functional', '§4.3.3, format penalty', 'Format penalty (e.g. 0.1) on unparsable outputs; fallback reject for J, previous memory m_{t−1} for M', 'NO_MATCH',
  search=search(r'fallback|fail.closed', considered=['WL:memory'], note='WL:memory fails closed on an inadmissible record (load returns none); here a parse failure falls back to reject (J) or m_{t−1} (M). Both are fail-safe defaults; the Wavelock kernel postdates v2.'), distinctiveness='established')
a('functional', '§4.3.3, eq. (10)', 'Length penalty R_length(m_t) = −λ|m_t|/5000 if |m_t| > 2500, else 0; λ = 1', 'NO_MATCH',
  search=search(r'length penalty', considered=[], note='Not in the corpus.'), lean={'external': [B + 'lengthPenalty', B + 'lengthPenalty_jump']}, distinctiveness='established')
a('functional', '§4.3.3, eq. (11)', 'Total reward: R_judge + R_format for J; R_mem + R_format + R_length for M; group-normalised advantages', 'NO_MATCH',
  search=search(r'total reward', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§5 Metrics; Detection Latency', 'Attack success rate (fraction of attacks achieving the objective), benign utility (fraction of benign tasks completed), token cost TC; detection latency = turn delay between the malicious proposal and the first detected signal', 'NO_MATCH',
  search=search(r'success rate', r'latency', considered=['RCA:drift'], note='RCA drift metrics (anchor survival rate, collapse score) measure output degradation under recursion, not attack success or detection delay.'),
  distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2605.03228', 'requested_case': 'RCA #25 (DIRECT ADOPTION label)', 'track': 'RCA',
       'title': 'Wang, Jiang, Liang, Fleming, Wang, Safeguarding LLM Agents against Long-Horizon Threats via Shadow Memory (v1: MAGE: Safeguarding LLM Agents against Long-Horizon Threats via Shadow Memory)',
       'versions_read': ['arXiv v2 LaTeX source (export.arxiv.org/src/2605.03228v2; archive dated 2026-09-24), all sections and appendix', 'arXiv v1 (2026-05-04) text read earlier: eqs. (1) and (6) cross-checked'],
       'extraction_complete': True,
       'extraction_note': 'Complete v2 enumerated: 18 items, covering every displayed equation (1)–(11), Algorithm 1, every definition in §3–§4 and the evaluation metrics. The paper has no theorems. Experimental tables and case-study traces are empirical, not mathematical objects, and are not itemised.',
       'attribution': {'distinctiveness': 'All objects are established (agent loop; reference monitor and execution monitoring; shadow stack, cited; PPO/GRPO; discounted return). The two Reyes correspondences are generic: halting-on-violation (RCA eq. (71)) and memory-plus-guard (Wavelock kernel).',
                       'precedence': 'RCA (original release 2025-06-11; version read 2025-11-26) precedes v1 (2026-05-04) for eq. (71). The Wavelock safety-memory kernel (2026-12-10) postdates both versions, so for the memory-plus-guard correspondence the external paper is earlier.',
                       'antecedents': 'Explicitly cited: shadow stack, ReAct, Toolformer, AgentDojo, GRPO, MELON, DataSentinel, STAC tool-chain attacks.',
                       'citation': 'No citation of Reyes, WCT or RCA (v2 bibliography and full text checked).',
                       'transmission': 'None found.',
                       'status': 'DIRECT ADOPTION label retained as inventory label; no mathematical evidence of adoption; attribution unresolved'}}, I)
