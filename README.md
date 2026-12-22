# Constant speedup for unbounded-stage multirate Clos networks

**Internal capacity `81/25 = 3.24` suffices at every finite depth**, even when the switch
radices change from one level to the next. This assumes unit external port budgets, positive
unsplittable rates at most one, and at least as many middle subnetworks as the radix at each
level. A bound independent of depth answers the constant-speedup question posed by Turner and
Melen for the symmetric case. It does not determine the optimal constant.

The [mathematical development](MONOGRAPH.md) explains the proof, the five-row rational
certificate, the converse results and the limits of interval discrepancy. The formal interface
is [Challenge.lean](Challenge.lean); the independent proofs are in
[Solution.lean](Solution.lean) and [MultirateClos/](MultirateClos/). All 41 target statements
are registered in [comparator.json](comparator.json).

## Model and results

Number the outer-to-inner pairs of stages by `l : Fin k`. Their radices are `n l`, their
middle counts are `m l`, and the central crossbar has size `inner`. The network has `2k+1`
stages and `inner * ∏ l, n l` ports on each side. A request makes **one** choice in `Fin (m l)`
at each level; the two sides use the same path. The model allows parallel requests and imposes
unit total rate separately at every input and every output.

Write `U_t` and `M_t` for the products of the first `t` radices and middle counts. All prefix
conditions below concern `1 ≤ t ≤ k`.

| Result | Main declarations in `MultirateClos` |
| --- | --- |
| Full-rate heterogeneous upper bound `81/25` when `m l ≥ n l` | `heterogeneous_81_div_25`, `rearrangeablyNonblocking_81_div_25` |
| A family admits a common finite speedup **iff** `M_t/U_t` has a common positive lower bound | `uniform_speedup_iff`, `prefix_cut_necessary`, `contracting_counterexample` |
| For `M_t ≥ α U_t`, maximum rate `B` and `0 < q < 1`, capacity `1/(αq) + B/(1−q)` suffices | `prefix_expansion_bound`, `prefix_optimized_bound`, `stage_expansion_bound` |
| At non-contraction, arbitrarily small rates route at `1+ε`, uniformly in the entire profile. More generally the cut bound gives the exact uniform fluid criterion. | `noncontracting_fluid_limit`, `uniform_fluid_iff` |
| Unit capacity at **all** rates with `3m l ≥ 8n l` at each level, or sevenfold expansion only at the outside followed by non-contraction, or `M_t ≥ 8U_t` even with local contractions | `unit_capacity_all_rates`, `unit_capacity_front`, `unit_capacity_cumulative` |
| Unit capacity for `B ≤ 1/2` with `m l ≥ 2n l − 1`; a strict extension theorem keeps installed paths fixed under its stated residual-space condition | `unit_capacity_half`, `unit_capacity_local`, `strict_extension` |
| Unit capacity whenever the prefix bound is at most one, for example fourfold expansion with `B ≤ 1/4`; every `B < 1` has a sufficient expansion factor | `unit_capacity_of_budget`, `unit_capacity_two_boundary`, `unit_capacity_fourfold`, `exists_unit_expansion` |
| Load-envelope and depth-dependent bounds; without contraction, the harmonic number `H_M` suffices for rates above `1/(M+1)` | `profile_load_envelope`, `fixed_depth_bound`, `profile_harmonic_floor` |
| Every universal symmetric speedup is at least `3/2`. This lower bound holds for **each** fixed symmetric network except the three-stage binary one, whose exact value is `4/3`, and, given enough ports, for profiles whose outer level does not expand. | `sharpened_speedup_bounds`, `fixed_radix_lower`, `binary_three_stage_exact`, `heterogeneous_outer_lower` |
| For rates in `(θ,1]`, `1/3 ≤ θ < 1`, exact capacities for every fixed symmetric network; for the four-port network an exact formula for every cutoff `θ < 1` | `optimal_above_third`, `fixed_rate_floor_iff`, `four_port_cutoff_iff` |
| Simultaneous ceiling rounding on the two port trees, with independently chosen endpoint labels (and its shared-label case) | `two_label_discrepancy`, `heterogeneous_discrepancy` |
| Rounding along arbitrary pairs of orders: a multilevel shift-two bound, the exact palette range for a weak ceiling, and an obstruction to exact ceilings | `shifted_segment_prefixes`, `weak_discrepancy_exact`, `two_order_ceiling_obstruction` |
| Rational budgets and thresholds give equivalent routing predicates for demands in any Archimedean ordered field, including the reals | `profile_field_iff`, `fixed_field_iff` |

The cutoff predicate `FixedAbove k n θ S` accepts any rational cutoff. For `θ < 0` it
quantifies over signed rates: zero and negative values are permitted and can offset positive
rates in port and link sums. `four_port_cutoff_iff` then still gives `4/3`, and
`fixed_field_iff` transfers this extension to ordered fields; see Sections 1 and 9 of the
monograph. All other upper bounds concern positive rates.

A **per-level** inequality `m l ≥ α n l` is sufficient for the stated prefix bound when
`α ≥ 1`. For `0 < α < 1` it is not: repeated contractions make the necessary speedup
unbounded. The cumulative theorem works for every `α > 0`.

The symmetric predicate `RearrangeablyNonblocking` is unchanged: `k ≥ 1`, `n ≥ 2`,
`m = n`, `inner = n`, and `N = n^(k+1)`. The four original declarations, including the independent
`204/35` argument, remain available. The unrounded price certificate gives the slightly smaller
upper bound `10916257337/3369504600 ≈ 3.239722` in [PaidRouting.lean](MultirateClos/PaidRouting.lean).
It is checked directly in `sharpened_speedup_bounds`. The best universal value for
unrestricted rates remains open between `3/2` and that bound.

## Relation to earlier work

For three stages at unit capacity this is classical multirate rearrangeability, where
published bounds such as Khan and Singh's `⌈2.2223n⌉` middle switches, applied level by
level, are stronger than the `8n/3` space factor of `unit_capacity_all_rates`. The
three-stage case of `unit_capacity_local` is the condition `S ≥ B + (n−B)/m` recorded by
Turner and Melen. The depth-independent constant concerns `m = n` with speedup, where
level-by-level composition does not give a bound. No novelty is claimed for the individual
lemmas; see the [monograph](MONOGRAPH.md#relation-to-earlier-work).

## Why the improved constant works

The future port-quotient blocks on each side are nested or disjoint. A common coloring rounds
counts in **both** families to within one integer step, and the ceilings compose exactly
through the products `M_t`. At each stage the current blocks can additionally be refined by
rate thresholds. That controls the largest rates in each label. Finally each port can give a
few requests a lower accounting price. The two endpoints need not choose the same discounts;
their simultaneous coloring still gives one unsplit path. This last distinction is what makes
the finite certificate possible; `two_label_discrepancy` states the counting part of it.

## Verification

Lean `4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With the dependencies and
bundled external checkers installed, run:

```sh
./scripts/verify-all.sh
```

This runs the independent finite checks, `lake --wfail build`, the full declaration audit,
`lake env leanchecker` separately on every library module and both entry modules, and
`./scripts/verify-comparator.sh`. The latter checks the same solution export with the Lean
kernel, `con-ron --verified` and `nanoda_bin`. For the full set of bundled checkers, also run
`lake comparator --config comparator.json --paranoid`. A sandboxed Comparator run requires
a host supporting its sandbox. Kernel acceptance alone does not establish sandbox isolation.

Only the isolated challenge contains intentional statement placeholders. The audit imports
all project proof modules with `import all`, including private declarations, and rejects any
axiom outside `[propext, Classical.choice, Quot.sound]`. The finite checks use Python's standard
library, not a solver or an oracle for the proofs. See [formalization.yaml](formalization.yaml)
for the complete result inventory. [Apache-2.0](LICENSE).

## References

* R. Melen and J. S. Turner, *Nonblocking multirate networks*, SIAM J. Comput. 18(2), 301–313
  (1989), [DOI](https://doi.org/10.1137/0218021).
* J. S. Turner and R. Melen, *Multirate Clos Networks*, IEEE Communications Magazine 41(10),
  38–44 (2003), [author preprint](https://www.arl.wustl.edu/~jon.turner/pubs/2003/commMag03.pdf).
* S.-P. Chung and K. W. Ross, *On nonblocking multirate interconnection networks*, SIAM J.
  Comput. 20(4), 726–736 (1991), [DOI](https://doi.org/10.1137/0220046).
* D. Z. Du, B. Gao, F. K. Hwang and J. H. Kim, *On multirate rearrangeable Clos networks*,
  SIAM J. Comput. 28(2), 463–470 (1998), [DOI](https://doi.org/10.1137/S0097539795284716).
* J. R. Correa and M. X. Goemans, *Improved bounds on nonblocking 3-stage Clos networks*,
  SIAM J. Comput. 37(3), 870–894 (2007), [DOI](https://doi.org/10.1137/060656413).
* A. Khan and M. Singh, *On weighted bipartite edge coloring*, FSTTCS 2015, LIPIcs 45,
  136–150, [DOI](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.136).
