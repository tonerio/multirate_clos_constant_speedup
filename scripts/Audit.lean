module

import all MultirateClos.Model
import all MultirateClos.Blocks
import all MultirateClos.Balance
import all MultirateClos.Prefix
import all MultirateClos.Speedup
import all MultirateClos.LowerBound
import all MultirateClos.OrderLimits
import all MultirateClos.Profile
import all MultirateClos.Pairing
import all MultirateClos.Laminar
import all MultirateClos.Refinement
import all MultirateClos.Cells
import all MultirateClos.Geometric
import all MultirateClos.Expansion
import all MultirateClos.Cuts
import all MultirateClos.Family
import all MultirateClos.Ranks
import all MultirateClos.Harmonic
import all MultirateClos.Prices
import all MultirateClos.Discount
import all MultirateClos.PaidRouting
import all MultirateClos.Symmetric
import all MultirateClos.Local
import all MultirateClos.Strict
import all MultirateClos.Palettes
import all MultirateClos.Unit
import all MultirateClos.Front
import all MultirateClos.Weighted
import all MultirateClos.RateFloor
import all MultirateClos.RadixLower
import all MultirateClos.Square
import all MultirateClos.FourPorts
import all MultirateClos.Exact
import all MultirateClos.Segments
import all MultirateClos.Transfer
import all Solution
meta import Lean

#print axioms MultirateClos.weak_discrepancy_exact
#print axioms MultirateClos.two_order_ceiling_obstruction
#print axioms MultirateClos.shifted_segment_prefixes
#print axioms MultirateClos.two_label_discrepancy
#print axioms MultirateClos.heterogeneous_discrepancy
#print axioms MultirateClos.prefix_expansion_bound
#print axioms MultirateClos.stage_expansion_bound
#print axioms MultirateClos.prefix_optimized_bound
#print axioms MultirateClos.profile_load_envelope
#print axioms MultirateClos.fixed_depth_bound
#print axioms MultirateClos.unit_capacity_of_budget
#print axioms MultirateClos.unit_capacity_two_boundary
#print axioms MultirateClos.unit_capacity_fourfold
#print axioms MultirateClos.exists_unit_expansion
#print axioms MultirateClos.noncontracting_fluid_limit
#print axioms MultirateClos.prefix_cut_necessary
#print axioms MultirateClos.contracting_counterexample
#print axioms MultirateClos.uniform_speedup_iff
#print axioms MultirateClos.uniform_fluid_iff
#print axioms MultirateClos.strict_extension
#print axioms MultirateClos.unit_capacity_local
#print axioms MultirateClos.unit_capacity_half
#print axioms MultirateClos.unit_capacity_front
#print axioms MultirateClos.unit_capacity_cumulative
#print axioms MultirateClos.unit_capacity_all_rates
#print axioms MultirateClos.heterogeneous_81_div_25
#print axioms MultirateClos.rearrangeablyNonblocking_81_div_25
#print axioms MultirateClos.profile_harmonic_floor
#print axioms MultirateClos.optimal_above_third
#print axioms MultirateClos.fixed_rate_floor_iff
#print axioms MultirateClos.four_port_cutoff_iff
#print axioms MultirateClos.binary_three_stage_exact
#print axioms MultirateClos.fixed_radix_lower
#print axioms MultirateClos.heterogeneous_outer_lower
#print axioms MultirateClos.profile_field_iff
#print axioms MultirateClos.fixed_field_iff
#print axioms MultirateClos.sharpened_speedup_bounds
#print axioms MultirateClos.rearrangeablyNonblocking_204_div_35
#print axioms MultirateClos.exists_constant_speedup
#print axioms MultirateClos.speedup_ge_three_halves
#print axioms MultirateClos.constant_speedup_bounds

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`MultirateClos).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
