import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.04315'
B = 'Bridges.Correspondence.SpectralLocking.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('result', '§2 (Motivation), Fig. 1; Appendix A7 (Pilot Study Details)', 'Pilot over 14,832 annotated turns (200 ten-agent Qwen3-8B conversations): mean cosine similarity of hidden states to the task, role and state anchor subspaces falls from ∼0.80 (coherent) to ∼0.43 (drifted), near-uniformly across anchors (pairwise r = 0.72–0.78)', 'PARTIAL_MATCH', reyes=['RCA:drift'],
  relation='Shared diagnostic: long-horizon drift measured as falling cosine alignment with anchors. RCA §4.2/§5.1 tracks the Cosine Coherence Score of output embeddings against the prompt (or the previous generation) together with anchor survival. Proved link at the level of the score: for a single unit anchor, the paper\'s coherence (eq. (5)) is the square of the RCA CCS (rank_one_coherence_is_ccs_sq). Differences: subspace anchors versus a single prompt embedding; layer-ℓ⋆ hidden states versus MiniLM sentence embeddings; cosine to a subspace versus to a vector.',
  assumptions=['single unit anchor for the exact identity', 'squared score'],
  lean={'external': B + 'coherence', 'reyes': 'RCA.Registry.ccs', 'bridge': [B + 'rank_one_coherence_is_ccs_sq', B + 'rank_one_mulVec']},
  generic_overlap='Cosine similarity of embeddings is a standard drift and alignment measure.', distinctiveness='established')
a('definition', '§3.2, eq. (1)', 'Anchor subspaces: hidden states of anchor texts X_c = U_c S_c W_cᵀ (thin SVD), keep the smallest k_c with Σ_{j≤k} s_j² / Σ s_j² ≥ τ; bases are deliberately not orthogonalised', 'NO_MATCH',
  search=search(r'singular value', r'subspace', considered=['RCA:drift'], note='RCA anchors are word lists (anchor survival), not SVD subspaces.'), distinctiveness='established')
a('definition', '§3.3, eqs. (2)–(4); Appendix A8.2', 'Anchor kernel K = w_T U_TU_Tᵀ + w_R U_RU_Rᵀ + w_S V_SΣ_SV_Sᵀ (w_T + w_R + w_S = 1), K = FFᵀ with F = [√w_T U_T, √w_R U_R, √w_S V_SΣ_S^{1/2}], eigenpairs from the p × p Gram matrix G = FᵀF (same nonzero spectrum), cost O(dp² + p³)', 'NO_MATCH',
  search=search(r'kernel', r'Gram', considered=[], note='No PSD anchor kernel in the corpus.'), distinctiveness='established')
a('definition', '§3.4, eqs. (5)–(7)', 'Coherence C(h) = hᵀKh/‖h‖² = Σ λ_j p_j(h), p_j = (v_jᵀh)²/‖h‖²; spectral variance V(h) = hᵀK²h/‖h‖² − C(h)²', 'GENERALIZATION', reyes=['RCA:drift'],
  relation='Proved: with K = uuᵀ, ‖u‖ = 1, C(h) = CCS(u, h)² (rank_one_coherence_is_ccs_sq). Eq. (5) therefore generalises the squared RCA cosine score from one anchor vector to a weighted PSD kernel.',
  assumptions=['squared CCS', 'unit anchor'],
  lean={'external': [B + 'coherence', B + 'eigenCoherence', B + 'eigenVariance'], 'reyes': 'RCA.Registry.ccs', 'bridge': B + 'rank_one_coherence_is_ccs_sq'},
  generic_overlap='Rayleigh quotient (textbook); cosine similarity (standard).', distinctiveness='established')
a('construction', '§3.5, eqs. (8)–(10)', 'Spectral steering h̃ = (I + α_eff K)h = h + α_eff Σ λ_j(v_jᵀh)v_j with α_eff = min(α, ξ/λ₁), ξ = 0.15, applied after layer ℓ⋆ before the next token', 'NO_MATCH',
  search=search(r'steer', considered=['RCA:71', 'RCA:T4', 'WL:guard'], note='RCA:71 (PSKL) replaces the state by a fixed safe state on a threshold violation; WL:guard blocks inadmissible actions. ATLAS is a continuous amplification with no threshold, no absorbing state and no admissibility test.'), distinctiveness='established')
a('result', '§3.5; Appendix A8.4, Theorem (continuous coherence monotonicity)', 'Along dh/dα = Kh with K ⪰ 0 and h ≠ 0: dC/dα = 2V(h) ≥ 0, vanishing when h lies in one eigenspace', 'NO_MATCH',
  search=search(r'Rayleigh', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'eigenVariance_nonneg', B + 'cov_double_sum']},
  rationale='Proved: V ≥ 0, as the variance of the eigenvalues under p (eigenVariance_nonneg). The derivative identity dC/dα = 2V is checked by hand (quotient rule) but not formalised.', distinctiveness='established')
a('result', 'Appendix A8.4, Theorem (discrete coherence monotonicity)', 'For a = α_eff ≥ 0: C((I + aK)h) ≥ C(h), via Chebyshev\'s association inequality for g(λ) = (1 + aλ)²', 'NO_MATCH',
  search=search(r'Chebyshev', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'discrete_monotone', B + 'steerGain', B + 'cov_double_sum']},
  rationale='Proved in the eigenbasis for λ_j ≥ 0, p_j ≥ 0, Σp > 0 (discrete_monotone), through the double-sum covariance identity (cov_double_sum). The printed proof is correct.', distinctiveness='established')
a('equation', '§3.6, eq. (9); Appendix A8.5', 'State decay σ̄_j = γσ_j (γ = 0.95): every retained direction loses half its importance in ∼14 turns', 'STRUCTURAL_MATCH', reyes=['RCA:recursion'],
  relation='Proved: without enrichment the stored importance after t turns is the RCA recursion A_{t+1} = R_ψA_t with R_ψ = γ, A₀ = σ (decay_is_rca_recursion), i.e. γᵗσ (rcaAmplitude_eq_pow): the subcritical regime R_ψ < 1 of RCA Definition 1. The printed half-life holds: 0.95¹⁴ < ½ < 0.95¹³ (half_life_14). Shared: the linear geometric recursion. RCA applies it to the count of active symbolic units (a branching process), ATLAS to the importance weights of memory directions.',
  lean={'external': B + 'decayedImportance', 'reyes': 'RCA.Registry.rcaAmplitude', 'bridge': [B + 'decay_is_rca_recursion', B + 'rcaAmplitude_eq_pow', B + 'half_life_14']},
  generic_overlap='Geometric (exponential) decay is generic.', distinctiveness='established')
a('construction', '§3.6, eqs. (11)–(15)', 'Turn mean of steered states; novelty residual m = (I − V_SV_Sᵀ)h̄; score ν = ‖m‖²/‖h̄‖²; append m̂ = m/‖m‖ with importance β₀ when ν > ρ (ρ = 0.10)', 'NO_MATCH',
  search=search(r'novelty', considered=['WL:memory'], note='WL:memory is a hash-chained append-only record log with a fail-closed fold, not a subspace memory with novelty thresholding.'), distinctiveness='established')
a('result', 'Appendix A8.6, Theorem (bounded spectral shift)', 'Each enrichment adds w_Sβ₀m̂m̂ᵀ: eigenvalues shift by at most w_Sβ₀ (Weyl), the trace rises by exactly w_Sβ₀; with w_S = 1/3, β₀ = 1 the shift is ∼0.33', 'NO_MATCH',
  search=search(r'Weyl', considered=[], note='Not in the corpus.'),
  lean={'external': B + 'enrichment_trace'},
  rationale='Proved trace part: trace(c·m̂m̂ᵀ) = c for ‖m̂‖ = 1 (enrichment_trace). The eigenvalue part is Weyl\'s inequality (cited, not formalised).', distinctiveness='established')
a('result', '§4.1–4.3, Tables 1–3', 'Against A-MEM: +5.7 memory macro-average, write/read failures −31.7%/−24.8%; against MemoryArena-Agent +4.8; +10.7–12.1 under perturbation; 93.5% role consistency; 72B transfer 61.0 vs 56.2', 'NO_MATCH',
  search=search(r'EverMemBench|AMemGym|MemoryArena', considered=['RCA:drift'], note='RCA reports drift onset in recursive GPT-4 loops, not memory-benchmark accuracy.'), distinctiveness='established')
a('result', '§4.4; Appendix A10.2', 'Ablations: removing the joint task–role–state span costs 7.2 points versus 0.8 for a matched-rank random span; orthogonalising anchors costs 3.8 (50.3 vs 54.1); supplying anchors by prompt or retrieval recovers 4.3 points less; cost and topology scaling', 'NO_MATCH',
  search=search(r'ablation', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§4.5; Appendices A3–A4', 'Secondary stress tests: ToolACE tool chains, ALARA least-privilege context discipline (higher success, fewer privilege violations), LIBERO multimodal embodied tasks', 'NO_MATCH',
  search=search(r'least.privilege', considered=['WL:guard'], note='WL:guard formalises an admissibility test for actions; ATLAS reduces violations statistically by steering and has no guard.'), distinctiveness='established')
a('remark', '§6–7; Appendix A5 (Does ATLAS require hidden-state access?)', 'ATLAS is a representation-level controller for open-weight agents, complementary to output-level protocols and message contracts for black-box agents', 'NO_MATCH',
  search=search(r'open.weight', considered=['RCA:SKL'], note='RCA:SKL is an external kill layer, not a representation controller.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.04315', 'requested_case': 'RCA #31 (inventory RCA rank 31; EMPIRICAL CONVERGENCE; related claim WCT-AI-001)', 'track': 'RCA',
       'title': 'Pramanik, Maliha, Jha, Jha, Drift No More: Spectral Locking for Long-Horizon Open-Weight Multi-Agent AI',
       'versions_read': ['arXiv v1 (2026-11-03) TeX source: main.tex, Sections/{Introduction, Method, Experiment, Ablation, Appendix_final}.tex, custom.bib'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 14 items; numbered equations (1)–(15) and the three appendix theorems are assigned to items.',
       'attribution': {'distinctiveness': 'Overlaps are a cosine-to-anchor drift diagnostic (RCA CCS, anchor survival) and geometric decay (RCA recursion, subcritical). Both are generic. The method (PSD anchor kernel, Rayleigh-quotient steering, subspace memory) has no RCA counterpart; RCA controls drift by thresholds and a kill layer, ATLAS by continuous representation steering.',
                       'precedence': 'RCA original release 2025-06-11 (in-text revision 2025-11-26) precedes v1 (2026-11-03). Precedence is not evidence of transmission.',
                       'antecedents': 'Representation engineering (Zou et al. 2023), inference-time intervention (Li et al. 2023), activation steering (ActAdd, SEA), A-MEM and MemoryArena memory agents, multi-agent frameworks (CAMEL, AutoGen, generative agents).',
                       'citation': 'No citation of Reyes, RCA or WCT (TeX sources and custom.bib, 29 entries, checked).',
                       'transmission': 'None found.',
                       'status': 'EMPIRICAL CONVERGENCE label retained as inventory label; matches are generic; attribution unresolved'}}, I)
