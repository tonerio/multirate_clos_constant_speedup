# Constant speedup for unbounded-stage multirate Clos networks

**A valid arbitrary-depth family admits a common finite rearrangeable speedup if and only if
its prefix expansion ratios `M_t / U_t` have a uniform positive lower bound** (`uniform_speedup_iff`).
When `m l ≥ n l` at every level, **internal capacity `32388369685 / 10000000000 = 3.2388369685 < 81/25 = 3.24`
suffices at every finite depth** ([Frontier/Upper.lean](Frontier/Upper.lean), sharpening `81/25` from
[MultirateClos/](MultirateClos/)), assuming unit external port budgets and positive unsplittable
rates at most one. A bound independent of depth answers the constant-speedup question posed by
Turner and Melen for the symmetric case. Separately, for **strict dynamic insertion** in a
symmetric three-stage network with installed routes fixed, the exact threshold at radix `n ≥ 2`
is `1 + (n − 1) / ⌈n / 2⌉`, uniformly `3` ([Frontier/Lower.lean](Frontier/Lower.lean)).
Unrestricted sub-3 rearrangeable routing remains open, with the symmetric rearrangeable optimum
bracketed between `3/2` and `3.2388369685`.

The [mathematical development](MONOGRAPH.md) explains the proof, the five-row rational
certificate, the converse results and the limits of interval discrepancy. The original 41-target
formal interface is preserved intact in [Challenge.lean](Challenge.lean) and
[comparator.json](comparator.json), with proofs in [Solution.lean](Solution.lean) and
[MultirateClos/](MultirateClos/). The additive [Frontier.lean](Frontier.lean) and
[Frontier/](Frontier/) library contains the 34-row `3.2388369685` rearrangeable certificate, the
exact three-stage strict dynamic threshold, and method-specific charging barriers.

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
`204/35` argument, remain available. The five-row unrounded price certificate gives
`10916257337/3369504600 ≈ 3.239722` in [PaidRouting.lean](MultirateClos/PaidRouting.lean)
(`sharpened_speedup_bounds`), and the 34-row certificate in [Frontier/Upper.lean](Frontier/Upper.lean)
sharpens the rearrangeable upper bound to `32388369685/10000000000 = 3.2388369685`. The best
universal rearrangeable value for unrestricted positive rates in `(0, 1]` remains open between
`3/2` and `3.2388369685`.

## Sharpened upper bound, strict dynamic insertion, and method barriers (`Frontier/`)

The additive `Frontier` library keeps rearrangeable, strict dynamic, and method-specific
quantifiers strictly separated:

| Result | Main declarations in `Frontier` |
| --- | --- |
| Arbitrary-depth rearrangeable upper bound `32388369685 / 10000000000 = 3.2388369685 < 81/25` for `m l ≥ n l` via a 34-row rational price plan + geometric tail | `MultirateClos.Upper.profile`, `MultirateClos.Upper.symmetric`, `MultirateClos.Upper.symmetric_short` ([Frontier/Upper.lean](Frontier/Upper.lean)) |
| Exact symmetric 3-stage **strict dynamic insertion** threshold `1 + (n − 1) / ⌈n / 2⌉` (`3 − 1/m` for `n = 2m`, uniformly `3`), plus `k = 1` embedding into `PortAdmissible` / `WithinLinkCapacity` | `Frontier.Lower.Strict.strict_iff`, `strict_eleven_fourths`, `uniform_iff`, `Witness.to_baseline`, `baseline_even_obstruction` ([Frontier/Lower.lean](Frontier/Lower.lean)) |
| Rearrangeable capacity `3` whenever all rates are at most `341/448`, plus a 13-row bound `1451/448` and ordered-field transfer | `Frontier.Formal.three_at_341_div_448`, `thirteen_field` ([Frontier/Formal.lean](Frontier/Formal.lean)) |
| Method-specific charging barriers (delimit specific proof schemas only; do **not** lower-bound unrestricted network capacity) | `Frontier.Formal.monotone_partition_iff` (`13/6 + 2/√3`), `price_plan_barrier` (`> 123/40`), `count_rank_barrier` (`115/36`); `MultirateClos.Upper.pricePlan_barrier` (`77/25`); `Frontier.Orthogonal.lower` / `upper` (`3061/1020`); `Frontier.NewTiers.joint_barrier` (`1207/400`) |

**Strict insertion vs. rearrangeable routing (`n = 8`, 57 calls).** Split the `8` middle
switches into two groups of `4` and reserve local port `0` at input module `0` and output
module `1`. Across the other `7` ports, install `56` quarter-rate (`1/4`) calls: on each port
`1 ≤ p ≤ 7`, route four `1/4` calls from input module `0` to output module `0` across middles
`0..3`, and four `1/4` calls from input module `1` to output module `1` across middles `4..7`.
Every used port carries load `1`, every used middle link carries `7/4`, and both reserved ports
are empty. With installed routes frozen, a `57`th unit-rate arrival between the two reserved
ports forces load `11/4` on at least one side of every middle switch (`strict_eleven_fourths`),
blocking strict insertion whenever `S < 11/4`. Yet the **exact same 57 simultaneous calls**
admit a rearranged routing at capacity **`1`**: send all four quarter-rate calls of local port
`p` (`1 ≤ p ≤ 7`) through middle `p − 1` on each diagonal module pair, and route the unit call
through middle `7`. Consequently, the strict dynamic lower bounds (`11/4` at `n = 8`, `3`
uniformly) do **not** yield a rearrangeable lower bound, and unrestricted sub-3 rearrangeable
capacity remains open.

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

This runs the independent finite checks, `lake --wfail build`, the full declaration audit across
`MultirateClos`, `Solution`, and `Frontier`, `lake env leanchecker` separately on every library
and entry module, and `./scripts/verify-comparator.sh`. The latter checks the 41-target solution
export against [Challenge.lean](Challenge.lean) with the Lean kernel, `con-ron --verified` and
`nanoda_bin`. For the full set of bundled checkers, also run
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
