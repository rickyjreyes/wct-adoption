import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2609.11149'
B = 'Bridges.Correspondence.FragilitySpectrum.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
RD = 'RCA §4–5 runs inference-time recursive prompting of GPT-4 (summaries of summaries, debate loops) and tracks CCS, lexical entropy, anchor survival, sentence length and compression; it does not retrain models on their own output and does not compare checkpoints.'
a('construction', '§3 (Setup), recursive training protocol; Appendix A.2–A.3', 'Ecosystem of K = 13 base checkpoints (1–4B, 10 families); each generation every model writes to a shared pool of 2,100 texts at preset shares (M07 28%, others 6%), then each is fully fine-tuned on the pool from its clean pretrained weights; gen 0–5; six environments × 3 seeds', 'NO_MATCH',
  search=search(r'fine.tun', r'recursive', considered=['RCA:recursion', 'RCA:drift'], note=RD), distinctiveness='established')
a('construction', '§3, ecosystem and self-loop chains', 'Self-loop chain: a model trains its next generation only on its own output; used as a cheap screen for the ecosystem ordering', 'NO_MATCH',
  search=search(r'self.loop|own output', considered=['RCA:recursion'], note='RCA:recursion is the branching recursion A_{t+1} = R_ψA_t for active symbolic units, with no training step.'), distinctiveness='established')
a('definition', '§3, Measuring collapse; Appendix D', 'u4 = fraction of distinct word-level 4-grams among all 4-grams of a model\'s 800-sample slice; equal-budget variant with 20,000 4-grams; auxiliary readings: encoder centroid distance, GPT-2-large perplexity, Self-BLEU, word-frequency tail', 'NO_MATCH',
  search=search(r'4-gram|n-gram', considered=['RCA:drift'], note='RCA drift metrics include lexical entropy and a zlib compression ratio, not distinct n-gram fractions.'),
  lean={'external': [B + 'uniqueFraction', B + 'uniqueFraction_le_one', B + 'uniqueFraction_eq_one_of_nodup']},
  rationale='Formalised: u4 ∈ [0, 1], with u4 = 1 exactly for repetition-free lists.', distinctiveness='established')
a('result', '§4.1, Fig. 1; Appendix A.1', 'Fragility spectrum: gen-5 u4 ranges 0.187 (M06) to 0.940 (M03), median 0.509, roughly five-fold; cross-model s.d. grows 0.018 → 0.249; ordering robust to dominant member, shares, human text, seeds, equal-gram counting (ρ ≥ 0.995)', 'NO_MATCH',
  search=search(r'checkpoint', considered=['RCA:drift'], note='No cross-model fragility comparison in the corpus.'),
  lean={'external': B + 'five_fold_spread'},
  rationale='Checked: 0.940/0.187 = 5.03 (five_fold_spread); the median of the 13 tabulated endpoints is 0.509 (M05), as printed.', distinctiveness='established')
a('result', '§4.2, Fig. 2A–B; Appendix B', 'Neither scale nor pre-recursion readings predict the spectrum: parameter count ρ = −0.488; Qwen3 0.6B/1.7B/4B ladder non-monotonic (1.7B most robust); static ECE ρ = 0.192 (p = 0.52), others < 0.4; gen-1 calibration shift ρ = −0.643 (p = 0.020), −0.482 without two extreme models; 7–8B supplement collapses more slowly (median g3 u4 0.713)', 'NO_MATCH',
  search=search(r'calibration', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§4.3, Fig. 2C', 'Self-loop screen: g2 reading correlates with the ecosystem ordering at 0.599 (p = 0.035), g3 at 0.676 (p = 0.014), g5 at 0.797–0.852; late starters M02, M04 are missed by a fixed two-generation window', 'NO_MATCH',
  search=search(r'early warning', considered=['RCA:drift'], note='RCA reports collapse onset around generations 20–30 in its loops, with no screening correlation.'), distinctiveness='established')
a('remark', '§4.3, cliff-shape reading', 'Generation n trains only on generation n − 1\'s text, so sub-threshold damage compounds; fragile trajectories are a quiet stretch followed by an avalanche of variable onset', 'NO_MATCH',
  search=search(r'avalanche|runaway', considered=['RCA:recursion', 'RCA:T4'], note='RCA describes supercritical runaway (R_ψ > R_c) and a load balance L_{t+1} = L_t + R_prop − R_corr; the paper gives a qualitative compounding description with no growth model, so no object can be compared.'), distinctiveness='established')
a('result', '§4.4, Fig. 3A–B; Appendix E', 'Sampling tail sets collapse speed: M14 g3 u4 0.111 (top-p 0.95) → 0.978 (top-p 0.8), 0.930 (T = 0.7), 0.009 (top-p 1.0); six-checkpoint grid: tail-truncating conditions lift all to 0.675–0.986, T = 1.3 collapses all (0.003–0.231); fragile half never outranks robust half (gaps 0.558, 0.453, 0.145); top-p 1.0 vs full distribution ρ = 0.943 (exact p = 0.008)', 'NO_MATCH',
  search=search(r'top.p|temperature', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'grid_spearman', B + 'grid_gaps']},
  rationale='Checked against the Appendix E table: the two orderings differ by one adjacent swap (M06/M02), Σd² = 2, ρ = 33/35 = 0.943 (grid_spearman); exactly 6 of 720 orderings reach ρ ≥ 0.943, so the one-sided p = 6/720 = 0.008 (enumerated in Python); the three gaps recompute exactly (grid_gaps).', distinctiveness='established')
a('result', '§4.4, fixed-decoder re-evaluation; Appendix F; Fig. 4', 'Collapse lives in the weights: under one shared decoder the fragile checkpoints from collapsing conditions sit 0.665–0.979 below their base anchors; protective-condition checkpoints within 0.13 except M10 (0.234, 0.235); M06 full-distribution chain 0.981/0.835/0.174/0.043 with one memorised 4-gram in 779 of 800 replies at gen 2', 'NO_MATCH',
  search=search(r'memori[sz]', considered=[], note='Not in the corpus.'),
  rationale='Checked against the Appendix F table: the extreme gaps are 0.926 − 0.260 = 0.666 (printed 0.665, from unrounded readings) and 0.988 − 0.009 = 0.979; M10\'s protective gaps are 0.235 and 0.236 from rounded values (printed 0.234, 0.235).', distinctiveness='established')
a('result', '§4.4, Fig. 3C; Appendix A.5', 'Data filtering only slows collapse: deduplication (5-gram Jaccard) +0.31 g2 u4, inverted rule −0.07, perplexity gate (lowest-perplexity half under the host\'s base model) +0.58; dose experiment: gating postpones but does not stop collapse', 'NO_MATCH',
  search=search(r'deduplicat|perplexity', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Appendix C (exploratory)', 'First-generation length expansion −(len_g1 − len_g0) rank-correlates with gen-5 u4 at +0.780 (p = 0.002), +0.820 partialled, +0.637 to +0.786 across environments; g0 length −0.121', 'NO_MATCH',
  search=search(r'output length', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('remark', '§5 (Discussion and conclusion)', 'Fragility is a stable, latent checkpoint property; report the exact checkpoint and add a second one; screen with a self-loop; producer side (sampling tail) and receiver side (checkpoint) both matter; limits: 1–4B scale, one recipe family, small pool (2,100 texts ≤ 128 tokens)', 'NO_MATCH',
  search=search(r'reproducib', considered=['RCA:drift'], note='RCA forecasts recursive drift qualitatively; it makes no checkpoint-reporting or screening claim.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2609.11149', 'requested_case': 'RCA #18 (inventory RCA rank 18; EMPIRICAL CONVERGENCE; related claim WCT-AI-001)', 'track': 'RCA',
       'title': 'Liu, Han, A Fragility Spectrum for Recursive Language-Model Training',
       'versions_read': ['arXiv v1 (2026-09) TeX source paper2.tex and paper2.bbl'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 12 items. The paper has no numbered equations; its only formula-level object is the u4 metric. Tabulated summary claims were recomputed.',
       'attribution': {'distinctiveness': 'Empirical model-collapse study. The shared theme with RCA (degradation under recursion) belongs to the established model-collapse literature (Shumailov et al. 2024 and successors). No RCA mathematical object appears.',
                       'precedence': 'RCA original release 2025-06-11 precedes v1 (2026-09); the model-collapse literature cited by the paper also precedes or is contemporary with RCA. Precedence is not evidence of transmission.',
                       'antecedents': 'Shumailov et al. (2024), Alemohammad et al. (self-consuming models), Gerstgrasser et al., Seddik et al., Dohmatob et al. (tails), Holtzman et al. (top-p), multi-model ecosystem studies, Drayson et al. (detector filtering), Du et al. (calibration warnings).',
                       'citation': 'No citation of Reyes, RCA or WCT (paper2.bbl, 17 entries, checked).',
                       'transmission': 'None found.',
                       'status': 'EMPIRICAL CONVERGENCE label retained as inventory label; no mathematical correspondence found; attribution unresolved'}}, I)
