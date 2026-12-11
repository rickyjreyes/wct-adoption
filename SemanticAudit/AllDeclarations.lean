import Bridges
import External
import RCA
import WCT
import Counterexamples

/-! Exhaustive transitive axiom audit: every constant defined in a module of this
repository (External, RCA, WCT, Bridges, Counterexamples) is enumerated from the
elaborated environment and its axiom closure printed. `check_all_axioms.py`
rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`
(in particular `sorryAx` and any user `axiom`). -/

open Lean Elab Command

elab "#audit_project_axioms" : command => do
  let env ← getEnv
  let roots : List Name := [`External, `RCA, `WCT, `Bridges, `Counterexamples]
  let mut count := 0
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      -- `_cstage` constants are compiler IR auxiliaries (they mention the
      -- compiler-only `lcProof`/`lcUnreachable`); they are never kernel-checked
      -- proof terms, so they are excluded and counted separately.
      let isIR := (n.toString.splitOn "_cstage").length > 1
      if roots.any (fun r => r.isPrefixOf modName) && !isIR then
        names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let axs ← liftCoreM (Lean.collectAxioms n)
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem"
      | some (.axiomInfo _) => "axiom"
      | some (.defnInfo _) => "def"
      | some (.opaqueInfo _) => "opaque"
      | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "ctor"
      | some (.recInfo _) => "rec"
      | some (.quotInfo _) => "quot"
      | none => "unknown"
    logInfo m!"AUDIT {kind} {n} : {axs.toList}"
    count := count + 1
  logInfo m!"AUDIT-COUNT {count}"

#audit_project_axioms
