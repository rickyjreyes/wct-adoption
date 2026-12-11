import External
import RCA

/-! Explicit, independently written target statements for all 20 case models.
These check the actual reduced mathematical statements, not the still-open
external principal-result fidelity gate. -/

-- WCT-01
example (a b c d t u : ℝ) (ht : 0 < c+d*t) (hu : 0 < c+d*u)
    (hdet : 0 < b*c-a*d) (htu : t < u) :
    (a+b*t)/(c+d*t) < (a+b*u)/(c+d*u) :=
  External.Authentication.RawCurveFingerprints.variance_ratio_increases a b c d t u ht hu hdet htu

-- WCT-02
example (a b : ℝ) (w : ℤ) :
    (a*((w+1 : ℤ) : ℝ)^2-b*((w+1 : ℤ) : ℝ)) -
    (a*(w : ℝ)^2-b*(w : ℝ)) = a*(2*(w : ℝ)+1)-b :=
  External.Topology.GiantVortices.adjacent_energy_difference a b w

-- WCT-03
example (V : ℝ → ℝ) (x t v : ℝ) :
    V (x+v*t-v*t) = V x :=
  External.Photonics.TimeCavity.potential_comoving V x t v

-- WCT-04
example (x y z : ℝ) (hs : x+y+z ≠ 0)
    (h : (x+y+z)^2 = 3*(x^2+y^2+z^2)/2) :
    (x^2+y^2+z^2)/(x+y+z)^2 = 2/3 :=
  External.Mass.VortonKoide.cone_ratio x y z hs h

-- WCT-05
example (g a b : ℝ) : g*(a-b) = -(g*(b-a)) :=
  External.Solitons.GaugeQuasiparticles.link_reverse g a b

-- WCT-06
example (w d : ℤ) : w+d ≠ w ↔ d ≠ 0 :=
  External.Topology.WindingEngineering.change_requires_nonzero_slip w d

-- WCT-07
example (s u v : ℝ) (hs : s ≠ 0) (h : u^2+v^2-s^2/2 = 0) :
    ((s+2*u)^2+(s-u-Real.sqrt 3*v)^2+(s-u+Real.sqrt 3*v)^2) /
      ((s+2*u)+(s-u-Real.sqrt 3*v)+(s-u+Real.sqrt 3*v))^2 = 2/3 :=
  External.Mass.CompactCycleKoide.coherent_koide_ratio s u v hs h

-- WCT-08
example (κ : ℝ) (hn : κ ≠ 0) : -(κ^2)/4 < 0 :=
  External.Curvature.QuantumWires.curvature_proxy_strict κ hn

-- WCT-09
example (δ a : ℝ) (h : δ^2 < 4) :
    (a*δ/2)^2-(a-1)^2 ≤
      ((4/(4-δ^2))*δ/2)^2-((4/(4-δ^2))-1)^2 :=
  External.Photonics.NonlinearTimeCrystals.gain_center_max δ a h

-- WCT-10
example (k l : ℝ) : k+l = 0 ↔ l = -k :=
  External.Photonics.KGapSolitons.zero_mismatch_iff k l

-- RCA-01
example : ∃ o : RCA.External.Incidents.MetrInvestigation.Observation,
    o.eventObserved = true ∧ o.intentEstablished = false :=
  RCA.External.Incidents.MetrInvestigation.event_not_intent

-- RCA-02
example (events : List RCA.External.Propagation.AutonomousWorms.CarrierEvent)
    (h : RCA.External.Propagation.AutonomousWorms.rtwAccept true events) :
    RCA.External.Propagation.AutonomousWorms.CarrierEvent.exposedRead ∉ events :=
  RCA.External.Propagation.AutonomousWorms.no_exposed_read_after_write events h

-- RCA-03
example : ∃ isolated access : Bool, isolated = true ∧ (isolated && access) = true :=
  RCA.External.Incidents.RoadAhead.isolation_label_insufficient

-- RCA-04
example (m : ℝ) (hm : 0 < m) : (33/505 : ℝ) < (33+m)/(505+m) :=
  RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate m hm

-- RCA-05
example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    c-a = (b-a)+(c-b) :=
  RCA.External.Oversight.ReportingFramework.delay_additive a b c hab hbc

-- RCA-06
example {S : Type} {authorized : S → S → Prop} {a b : S}
    (p : RCA.External.Propagation.AgentWorm.GuardedPath authorized a b)
    (safe : S → Prop) (h : ∀ x y, authorized x y → safe x → safe y)
    (ha : safe a) : safe b :=
  RCA.External.Propagation.AgentWorm.invariant_along_guarded_path p safe h ha

-- RCA-07
example : (20260721 : ℕ) < 20260826 :=
  RCA.External.Incidents.InitialDisclosure.initial_precedes_later

-- RCA-08
example {S : Type} (T : S → S) (s : S) (P : S → Prop) (h0 : P s)
    (n : ℕ) (hloss : ¬ P (RCA.External.Dynamics.EvolutionarySafety.trajectory T s n)) :
    ¬ (∀ x, P x → P (T x)) :=
  RCA.External.Dynamics.EvolutionarySafety.loss_refutes_global_preservation T s P h0 n hloss

-- RCA-09
example : ∃ self other : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
    0 < other-self :=
  RCA.External.Oversight.SelfCorrection.detection_gap_possible

-- RCA-10
example (β h m : ℝ) :
    0 < Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h))) ∧
    Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h))) < 1 :=
  RCA.External.Dynamics.CollectiveConformity.probability_strictly_between β h m
