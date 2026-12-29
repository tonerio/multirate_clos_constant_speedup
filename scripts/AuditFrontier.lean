module

import all Frontier
import all Frontier.KernelSmoke
import all Frontier.Upper
import all Frontier.Formal
import all Frontier.Lower
import all Frontier.Orthogonal
import all Frontier.NewTiers
meta import Lean

#print axioms Frontier.existing_unrounded_symmetric_bound
#print axioms MultirateClos.Upper.profile
#print axioms MultirateClos.Upper.symmetric
#print axioms MultirateClos.Upper.symmetric_short
#print axioms MultirateClos.Upper.pricePlan_barrier
#print axioms Frontier.Formal.monotone_partition_iff
#print axioms Frontier.Formal.three_at_341_div_448
#print axioms Frontier.Formal.count_rank_barrier
#print axioms Frontier.Lower.Strict.strict_iff
#print axioms Frontier.Lower.Strict.strict_eleven_fourths
#print axioms Frontier.Lower.Strict.uniform_iff
#print axioms Frontier.Lower.Strict.baseline_even_obstruction
#print axioms Frontier.Orthogonal.lower
#print axioms Frontier.Orthogonal.upper
#print axioms Frontier.NewTiers.joint_barrier
#print axioms Frontier.NewTiers.joint_symmetric

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isFrontierModule (m : Name) : Bool := (`Frontier).isPrefixOf m || m == `Frontier
  for m in env.header.moduleNames do
    if isFrontierModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/AuditFrontier.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isFrontierModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no Frontier declarations were found to audit"
  logInfo m!"Checked {audited} Frontier declarations against {permitted}"
