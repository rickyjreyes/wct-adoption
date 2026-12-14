import Bridges
import External
import RCA
import Counterexamples

/-! Independent public statement checks for selected substantive results. -/

example (s u v : ℝ)
    (hs : s ≠ 0) (hdet : External.Mass.CompactCycleKoide.coherentDet s u v = 0) :
    ReleaseProofs.R14.koideFromRoots
      (External.Mass.CompactCycleKoide.sample0 s u)
      (External.Mass.CompactCycleKoide.sample1 s u v)
      (External.Mass.CompactCycleKoide.sample2 s u v) = 2/3 :=
  Bridges.KoideR14.coherent_samples_r14 s u v hs hdet

example (m : ℝ) (hm : 0 < m) : (33/505 : ℝ) < (33+m)/(505+m) :=
  RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate m hm

#print axioms Bridges.KoideR14.coherent_samples_r14
#print axioms Bridges.KoideR14.cone_cosine_squared
#print axioms Bridges.KoideR14.equal_norms_iff_r14
#print axioms Bridges.ObservationRCA.no_exact_unconstrained_report_detector
#print axioms Bridges.WindingR25.slip_transport
#print axioms Counterexamples.AssumptionNecessity.left_order_necessary
#print axioms Counterexamples.AssumptionNecessity.positive_missing_necessary
#print axioms Counterexamples.AssumptionNecessity.right_order_necessary
#print axioms External.Authentication.RawCurveFingerprints.diagonal_nonnegative
#print axioms External.Authentication.RawCurveFingerprints.scalarScore_nonneg
#print axioms External.Authentication.RawCurveFingerprints.scalar_translation_invariant
#print axioms External.Authentication.RawCurveFingerprints.variance_ratio_increases
#print axioms External.Curvature.QuantumWires.curvature_proxy_even
#print axioms External.Curvature.QuantumWires.curvature_proxy_strict
#print axioms External.Curvature.QuantumWires.proxy_nonpositive
#print axioms External.Mass.CompactCycleKoide.coherent_koide_ratio
#print axioms External.Mass.CompactCycleKoide.coherent_samples_equal_norms
#print axioms External.Mass.CompactCycleKoide.coherent_sector_nonempty
#print axioms External.Mass.CompactCycleKoide.koide_from_equal_norms
#print axioms External.Mass.CompactCycleKoide.positive_coherent_sector_nonempty
#print axioms External.Mass.CompactCycleKoide.sample_squared_sum
#print axioms External.Mass.CompactCycleKoide.sample_sum
#print axioms External.Mass.VortonKoide.cone_ratio
#print axioms External.Mass.VortonKoide.scaled_cone
#print axioms External.Photonics.KGapSolitons.opposite_pair
#print axioms External.Photonics.KGapSolitons.zero_mismatch_iff
#print axioms External.Photonics.NonlinearTimeCrystals.gain_center_max
#print axioms External.Photonics.NonlinearTimeCrystals.gain_center_unique
#print axioms External.Photonics.NonlinearTimeCrystals.gain_gap
#print axioms External.Photonics.NonlinearTimeCrystals.mathieu_odd
#print axioms External.Photonics.NonlinearTimeCrystals.odd_restoring
#print axioms External.Photonics.NonlinearTimeCrystals.unmodulated_restoring
#print axioms External.Photonics.TimeCavity.movingCoordinate_along
#print axioms External.Photonics.TimeCavity.potential_comoving
#print axioms External.Photonics.TimeCavity.relative_motion
#print axioms External.Solitons.GaugeQuasiparticles.link_reverse
#print axioms External.Solitons.GaugeQuasiparticles.link_uniform_density
#print axioms External.Solitons.GaugeQuasiparticles.uncoupled
#print axioms External.Topology.GiantVortices.adjacent_energy_difference
#print axioms External.Topology.GiantVortices.adjacent_preferred
#print axioms External.Topology.GiantVortices.zero_sector
#print axioms External.Topology.WindingEngineering.change_requires_nonzero_slip
#print axioms External.Topology.WindingEngineering.compose_slips
#print axioms External.Topology.WindingEngineering.reversed_slip_restores
#print axioms RCA.External.Dynamics.CollectiveConformity.difference_update
#print axioms RCA.External.Dynamics.CollectiveConformity.probability_strictly_between
#print axioms RCA.External.Dynamics.CollectiveConformity.spinodal_amplitude_squared
#print axioms RCA.External.Dynamics.CollectiveConformity.zero_force_mean
#print axioms RCA.External.Dynamics.CollectiveConformity.zero_majority_force
#print axioms RCA.External.Dynamics.EvolutionarySafety.invariant
#print axioms RCA.External.Dynamics.EvolutionarySafety.loss_refutes_global_preservation
#print axioms RCA.External.Incidents.InitialDisclosure.chronology_chain
#print axioms RCA.External.Incidents.InitialDisclosure.initial_precedes_later
#print axioms RCA.External.Incidents.MetrInvestigation.authorized_not_violation
#print axioms RCA.External.Incidents.MetrInvestigation.event_not_intent
#print axioms RCA.External.Incidents.RoadAhead.isolation_label_insufficient
#print axioms RCA.External.Incidents.RoadAhead.no_access_no_breach
#print axioms RCA.External.Oversight.ReportingFramework.delay_additive
#print axioms RCA.External.Oversight.ReportingFramework.delay_bound
#print axioms RCA.External.Oversight.RewardHacking.reported_count_order
#print axioms RCA.External.Oversight.RewardHacking.reported_evasion_rounds_to_65_per_mille
#print axioms RCA.External.Oversight.RewardHacking.reported_success_rounds_to_746_per_mille
#print axioms RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate
#print axioms RCA.External.Oversight.RewardHacking.threshold_not_sufficient
#print axioms RCA.External.Oversight.SelfCorrection.detection_gap_possible
#print axioms RCA.External.Oversight.SelfCorrection.identical_rates
#print axioms RCA.External.Propagation.AgentWorm.invariant_along_guarded_path
#print axioms RCA.External.Propagation.AgentWorm.no_authorization
#print axioms RCA.External.Propagation.AutonomousWorms.high_risk_denied_after_untrusted_read
#print axioms RCA.External.Propagation.AutonomousWorms.no_exposed_read_after_write
#print axioms RCA.External.Propagation.AutonomousWorms.rtw_allows_benign_trace
#print axioms RCA.External.Propagation.AutonomousWorms.rtw_rejects_write_read
#print axioms RCA.External.Propagation.AutonomousWorms.taint_persists
#print axioms RCA.External.Propagation.AutonomousWorms.taint_survives_trace
#print axioms RCA.External.Propagation.AutonomousWorms.unsafe_input_denied
#print axioms ReleaseProofs.R14.koide_geometric_invariant
#print axioms ReleaseProofs.R14.spin_harmonic_invariant
#print axioms ReleaseProofs.R25.closure_additive
#print axioms ReleaseProofs.R25.winding_produces_closure
#print axioms ReleaseProofs.R25.zero_winding_coordinate
#print axioms WaveLockProofs.RCA.manipulated_reports_hide_any_deviation
#print axioms External.Mass.CompactCycleKoide.coherent_positive_physical_ratio
#print axioms Counterexamples.AssumptionNecessity.zero_threshold_cannot_hide

/-! Independent restatements, in standard notation, of the principal results
added in the 2026-12-11 second pass. -/

-- RCA-10: sharp Curie–Weiss threshold for the mean-field map of eq. (2).
example (β : ℝ) (hβ : 0 ≤ β) :
    (∀ m : ℝ, Real.tanh (β*m) = m → m = 0) ↔ β ≤ 1 := by
  simpa [RCA.External.Dynamics.CollectiveConformity.oddLogistic_eq_tanh] using
    RCA.External.Dynamics.CollectiveConformity.unique_fixed_point_iff hβ

example (β h m : ℝ) :
    2*(Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h)))) - 1 = Real.tanh (β*(m+h)) :=
  RCA.External.Dynamics.CollectiveConformity.meanField_eq_tanh β h m

-- WCT-07: Koide relation ⇔ trigonometric C3 form.
example (x y z : ℝ) (hs : x+y+z ≠ 0) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      ∃ s θ : ℝ, s ≠ 0 ∧ x = s*(1+Real.sqrt 2*Real.cos θ) ∧
        y = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) ∧
        z = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) :=
  External.Mass.CompactCycleKoide.koide_iff_trig x y z hs

-- RCA-02: the monitor language is exactly Rⁿ Wᵏ.
example (es : List RCA.External.Propagation.AutonomousWorms.CarrierEvent) :
    RCA.External.Propagation.AutonomousWorms.rtwAccept false es ↔
      ∃ n k, es = List.replicate n .exposedRead ++ List.replicate k .write :=
  RCA.External.Propagation.AutonomousWorms.rtwAccept_false_iff es

-- WCT-02: ground-state winding is the nearest integer to b/(2a).
example (a b : ℝ) (ha : 0 < a) (w : ℤ) :
    (∀ m : ℤ, a*(w:ℝ)^2 - b*w ≤ a*(m:ℝ)^2 - b*m) ↔ |(w:ℝ) - b/(2*a)| ≤ 1/2 :=
  External.Topology.GiantVortices.ground_winding_iff a b ha w

/-! ### Fourth pass: source-verified statements in standard notation

Each `example` restates a source equation or a counterexample with the module's
definitions unfolded, so that it can be compared with the paper directly. -/

-- WCT-07, eq. (43): the C3 Green sum.
example : HasSum (fun n : ℕ => (1 - Real.cos (2*Real.pi*n/3)) / (n:ℝ)^2) (2*Real.pi^2/9) :=
  External.Mass.CompactCycleKoideSource.green_sum

-- WCT-07, eqs. (42), (63): the selected angle is -2/9 exactly when λ_B = 1.
example (lamB : ℝ) :
    -(3*(lamB / Real.pi^2 * (2*Real.pi^2/9)))/3 = -2/9 ↔ lamB = 1 :=
  External.Mass.CompactCycleKoideSource.minus_two_ninths_iff lamB

-- RCA-10, eq. (5), with artanh written out.
example (β h m : ℝ) (hβ : 1 < β) (hfix : m = Real.tanh (β*(m+h)))
    (hcrit : β*(1 - m^2) = 1) :
    |h| = Real.sqrt (1 - 1/β) -
      ((1/2) * Real.log ((1 + Real.sqrt (1 - 1/β)) / (1 - Real.sqrt (1 - 1/β)))) / β :=
  RCA.External.Dynamics.CollectiveConformitySource.eq5 hβ hfix hcrit

-- RCA-04, Proposition 4 at the level of eq. (1): monotone (convex-frontier) marginal
-- detectability and Assumption 3 do not imply a weakly lower chosen reward.
example : ¬ ∀ (d0 d1 : ℝ → ℝ) (lam r0 r1 : ℝ), Monotone d1 → (∀ r, d0 r ≤ d1 r) →
    0 < lam → lam * d0 r0 = 1 → lam * d1 r1 = 1 → r1 ≤ r0 := by
  intro h
  have := h (fun _ => 1) (fun _ => 1) 1 (1/4) (1/2) monotone_const (fun _ => le_refl _)
    one_pos (by norm_num) (by norm_num)
  norm_num at this

-- RCA-04, Proposition 4 under strictly increasing marginal detectability.
example (d0 d1 : ℝ → ℝ) (hd1 : StrictMono d1) (hA3 : ∀ r, d0 r ≤ d1 r)
    (lam r0 r1 : ℝ) (hlam : 0 < lam) (h0 : lam * d0 r0 = 1) (h1 : lam * d1 r1 = 1) : r1 ≤ r0 :=
  RCA.External.Oversight.RewardHackingSource.prop4_strict d0 d1 hd1 hA3 hlam h0 h1

-- RCA-08, eq. (5): weight-proportional selection comonotone with risk has Δ_sel ≥ 0.
example {n : ℕ} (q w r : Fin n → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hco : ∀ k l, 0 ≤ (w k - w l) * (r k - r l)) :
    0 ≤ ∑ k, (q k * w k / ∑ j, q j * w j) * r k - ∑ k, q k * r k :=
  RCA.External.Dynamics.EvolutionarySafetySource.selection_shift_nonneg q w r hq0 hq hZ hco

-- RCA-02: Theorem 1 (causal form) for every declassification-free trace.
example (es : List RCA.External.Propagation.AutonomousWormsSource.Ev)
    (st : RCA.External.Propagation.AutonomousWormsSource.St)
    (h : RCA.External.Propagation.AutonomousWormsSource.Ev.declassify ∉ es) :
    RCA.External.Propagation.AutonomousWormsSource.violates st es = false :=
  RCA.External.Propagation.AutonomousWormsSource.theorem1_reset_free es st h

-- RCA-02: the dynamic rule admits a trace that Definition 6 rejects.
example : ¬ RCA.External.Propagation.AutonomousWorms.rtwAccept false
    [RCA.External.Propagation.AutonomousWorms.CarrierEvent.write,
     RCA.External.Propagation.AutonomousWorms.CarrierEvent.exposedRead] := by
  rw [← RCA.External.Propagation.AutonomousWormsSource.overwrite_projection]
  exact RCA.External.Propagation.AutonomousWormsSource.dynamic_rule_not_rtw
