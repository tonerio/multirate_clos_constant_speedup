/- Copyright 2026 tonerio. Licensed under the Apache License, Version 2.0 (see LICENSE).
SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Card

/-!
# Recursive multirate Clos networks

A demand is an unsplittable request with a source port, a destination port and a rate. A family is
port-admissible when every port carries total rate at most `1`. `WithinLinkCapacity` describes the
symmetric recursive network of radix `n` with `2k + 1` stages and `n ^ (k + 1)` ports, and
`WithinProfileCapacity` allows outer radices `n l`, middle counts `m l` and a central crossbar of
size `inner`. In both, one route serves the input and output sides.
`RearrangeablyNonblocking`, `ProfileNonblocking` and `FieldProfile` use positive rates only.
`FixedAbove`, `NonblockingAbove` and `FieldFixed` use rates in `(θ, 1]` for any cutoff `θ`. For
`θ < 0` this includes zero and negative rates, which can offset positive rates in port and link
sums. `four_port_cutoff_iff` and `fixed_field_iff` cover that signed-rate range as well.
-/

@[expose] public section
namespace MultirateClos
open scoped BigOperators

/-- Middle-subnetwork choices made before depth `t` in the symmetric network. -/
def subnetworkPath {k n : ℕ} (c : Fin k → Fin n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => if h : t < k then subnetworkPath c t ++ [c ⟨t, h⟩] else subnetworkPath c t
/-- Level-`l` crossbar (subnetwork path, block `p / n ^ (l + 1)`) traversed by port `p`. -/
def stageCrossbar {k n : ℕ} (p : ℕ) (c : Fin k → Fin n) (l : Fin k) : List (Fin n) × ℕ :=
  (subnetworkPath c l.val, p / n ^ (l.val + 1))
/-- Every input port and every output port carries total rate at most `1`. -/
def PortAdmissible {N m : ℕ} (src dst : Fin m → Fin N) (rate : Fin m → ℚ) : Prop :=
  (∀ i : Fin N, (Finset.univ.filter fun r => src r = i).sum rate ≤ 1) ∧
  (∀ o : Fin N, (Finset.univ.filter fun r => dst r = o).sum rate ≤ 1)
/-- Every input-side and output-side link of the symmetric network carries at most `S`. -/
def WithinLinkCapacity {k n m : ℕ} (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ)
    (route : Fin m → Fin k → Fin n) (S : ℚ) : Prop :=
  ∀ (l : Fin k) (mid : Fin n) (sw : List (Fin n) × ℕ),
    (Finset.univ.filter fun r =>
        stageCrossbar (src r).val (route r) l = sw ∧ route r l = mid).sum rate ≤ S ∧
    (Finset.univ.filter fun r =>
        stageCrossbar (dst r).val (route r) l = sw ∧ route r l = mid).sum rate ≤ S
/-- All depths `k ≥ 1`, radices `n ≥ 2` and admissible rates in `(0, 1]` route at capacity `S`. -/
def RearrangeablyNonblocking (S : ℚ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
    ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, 0 < rate r ∧ rate r ≤ 1) → PortAdmissible src dst rate →
      ∃ route : Fin m → Fin k → Fin n, WithinLinkCapacity src dst rate route S
/-- Product of the first `t` entries of a profile, starting at the outside. -/
def prefixProduct {k : ℕ} (v : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∏ l : Fin k with l.val < t, v l
/-- One middle-subnetwork choice per level for an unsplit request. -/
abbrev Choices {k : ℕ} (m : Fin k → ℕ) := (l : Fin k) → Fin (m l)
/-- The first `t` middle choices, recorded as natural numbers. -/
def path {k : ℕ} {m : Fin k → ℕ} (c : Choices m) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] fun t p =>
    if h : t < k then p ++ [(c ⟨t, h⟩).val] else p
/-- Requests using the level-`l` link with external block `a` and choice prefix `p`. -/
def link {k N d : ℕ} (n : Fin k → ℕ) {m : Fin k → ℕ} (x : Fin d → Fin N)
    (route : Fin d → Choices m) (l : Fin k) (a : ℕ) (p : List ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun e => (x e).val / prefixProduct n (l.val + 1) = a ∧
    path (route e) (l.val + 1) = p
/-- Every link on both sides of the heterogeneous network carries at most `S`. -/
def WithinProfileCapacity {k N d : ℕ} (n : Fin k → ℕ) {m : Fin k → ℕ}
    (src dst : Fin d → Fin N) (rate : Fin d → ℚ) (route : Fin d → Choices m) (S : ℚ) : Prop :=
  ∀ (l : Fin k) (a : ℕ) (p : List ℕ),
    (link n src route l a p).sum rate ≤ S ∧ (link n dst route l a p).sum rate ≤ S
/-- All admissible rates in `(0, B]` on `inner * ∏ l, n l` ports route at capacity `S`. -/
def ProfileNonblocking {k : ℕ} (n m : Fin k → ℕ) (inner : ℕ) (B S : ℚ) : Prop :=
  ∀ (d : ℕ) (src dst : Fin d → Fin (inner * ∏ l, n l)) (rate : Fin d → ℚ),
    (∀ e, 0 < rate e ∧ rate e ≤ B) → PortAdmissible src dst rate →
    ∃ route : Fin d → Choices m, WithinProfileCapacity n src dst rate route S
/-- Cumulative expansion `α * (n 0 * ⋯ * n l) ≤ m 0 * ⋯ * m l` at every level. -/
def PrefixExpansion {k : ℕ} (n m : Fin k → ℕ) (α : ℚ) : Prop :=
  ∀ l : Fin k, α * (prefixProduct n (l.val + 1) : ℚ) ≤ prefixProduct m (l.val + 1)
/-- The depth-`k`, radix-`n` network routes all admissible rates in `(θ, 1]` at capacity `S`.
The cutoff `θ` is arbitrary. For `θ < 0`, zero and negative rates are included. -/
def FixedAbove (k n : ℕ) (θ S : ℚ) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (n ^ (k + 1))) (v : Fin d → ℚ),
    (∀ e, θ < v e ∧ v e ≤ 1) → PortAdmissible x y v →
    ∃ r : Fin d → Fin k → Fin n, WithinLinkCapacity x y v r S
/-- `FixedAbove` uniformly for every depth `k ≥ 1` and radix `n ≥ 2`. -/
def NonblockingAbove (θ S : ℚ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
    ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, θ < rate r ∧ rate r ≤ 1) → PortAdmissible src dst rate →
      ∃ route : Fin m → Fin k → Fin n, WithinLinkCapacity src dst rate route S
/-- The harmonic number `1 + 1/2 + ⋯ + 1/M`. -/
def harmonicSum (M : ℕ) : ℚ := ∑ i ∈ Finset.range M, 1 / ((i : ℚ) + 1)
/-- `s` contains every element whose key lies between the keys of two of its members. -/
def Segment {E K : Type} [Preorder K] (f : E → K) (s : Finset E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ e, f a ≤ f e → f e ≤ f b → e ∈ s
/-- Each color meets each `f`-segment `s` in at most `|s| / m + 1` items (stated without division). -/
def WeakOne {d m : ℕ} (f : Fin d → ℕ) (c : Fin d → Fin m) : Prop :=
  ∀ s : Finset (Fin d), Segment f s → ∀ j, (s.filter fun a => c a = j).card * m ≤ s.card + m
/-- Port admissibility for field-valued rates. -/
def FieldAdmissible {K : Type} [Field K] [LinearOrder K] {d N : ℕ}
    (x y : Fin d → Fin N) (v : Fin d → K) : Prop :=
  (∀ i, (Finset.univ.filter fun e => x e = i).sum v ≤ 1) ∧
  (∀ i, (Finset.univ.filter fun e => y e = i).sum v ≤ 1)
/-- `ProfileNonblocking` for rates in `K`. -/
def FieldProfile (K : Type) [Field K] [LinearOrder K] {k : ℕ} (n m : Fin k → ℕ)
    (inner : ℕ) (B S : K) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (inner * ∏ i, n i)) (v : Fin d → K),
    (∀ e, 0 < v e ∧ v e ≤ B) → FieldAdmissible x y v →
    ∃ r : Fin d → Choices m, ∀ (l : Fin k) (a : ℕ) (p : List ℕ),
      (link n x r l a p).sum v ≤ S ∧ (link n y r l a p).sum v ≤ S
/-- `FixedAbove` for rates in `K`. For `θ < 0`, zero and negative rates are included. -/
def FieldFixed (K : Type) [Field K] [LinearOrder K] (k n : ℕ) (θ S : K) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (n ^ (k + 1))) (v : Fin d → K),
    (∀ e, θ < v e ∧ v e ≤ 1) → FieldAdmissible x y v →
    ∃ r : Fin d → Fin k → Fin n, ∀ (l : Fin k) (j : Fin n) (sw : List (Fin n) × ℕ),
      (Finset.univ.filter fun e => stageCrossbar (x e).val (r e) l = sw ∧ r e l = j).sum v ≤ S ∧
      (Finset.univ.filter fun e => stageCrossbar (y e).val (r e) l = sw ∧ r e l = j).sum v ≤ S

set_option warn.sorry false
/-- Arbitrary pairs of orders admit this weak rounding exactly for palettes of size at most two. -/
theorem weak_discrepancy_exact (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : ℕ, ∀ f g : Fin d → ℕ, ∃ c : Fin d → Fin m, WeakOne f c ∧ WeakOne g c) ↔ m ≤ 2 := by sorry
/-- Two colors need not meet the exact ceiling `⌈|s| / 2⌉` on the segments of two orders. -/
theorem two_order_ceiling_obstruction :
    ∃ f g : Fin 3 → ℕ, ∀ c : Fin 3 → Fin 2, ∃ s : Finset (Fin 3), ∃ j,
      (Segment f s ∨ Segment g s) ∧ ((s.filter fun e => c e = j).card - 1) * 2 > s.card - 1 := by sorry

/-- On every segment of two arbitrary orders and every choice prefix of length `t`, the excess over
two shrinks by the product of the first `t` middle counts. -/
theorem shifted_segment_prefixes {k d : ℕ} (m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (f g : Fin d → ℕ) : ∃ r : Fin d → Choices m, ∀ u ∈ ({f, g} : Set (Fin d → ℕ)),
      ∀ t ≤ k, ∀ p : List ℕ, ∀ s : Finset (Fin d), Segment u s →
        ((s.filter fun e => path (r e) t = p).card - 2) * prefixProduct m t ≤ s.card - 2 := by sorry
/-- Simultaneous ceiling rounding with independent endpoint labels: `w` at the source side and `v`
at the destination side. With `z = 1`, a link carries at most `⌈s / M⌉` requests of a label,
where `s` counts that label in its external block and `M = m 0 * ⋯ * m l`. -/
theorem two_label_discrepancy {k N d : ℕ} (n m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (x y : Fin d → Fin N) (w v : Fin d → ℕ) :
    ∃ r : Fin d → Choices m, ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i z : ℕ), 0 < z →
      (((link n x r l a p).filter fun e => w e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (x e).val / prefixProduct n (l.val + 1) = a ∧ w e = i).card - z ∧
      (((link n y r l a p).filter fun e => v e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (y e).val / prefixProduct n (l.val + 1) = a ∧ v e = i).card - z := by sorry
/-- Shared-label specialization of `two_label_discrepancy`, using one map `w` at both sides. -/
theorem heterogeneous_discrepancy {k N d : ℕ} (n m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (x y : Fin d → Fin N) (w : Fin d → ℕ) :
    ∃ r : Fin d → Choices m, ∀ f ∈ ({x, y} : Set (Fin d → Fin N)),
      ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i z : ℕ), 0 < z →
      (((link n f r l a p).filter fun e => w e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (f e).val / prefixProduct n (l.val + 1) = a ∧ w e = i).card - z := by sorry

/-- Cumulative expansion `α` gives capacity `1 / (α q) + B / (1 - q)` for any `0 < q < 1`. -/
theorem prefix_expansion_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / (α * q) + B / (1 - q)) := by sorry
/-- Per-level expansion with `α ≥ 1` gives both the prefix bound and the two-boundary bound. -/
theorem stage_expansion_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 1 ≤ α) (exp : ∀ l, α * (n l : ℚ) ≤ m l)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / (α * q) + B / (1 - q)) ∧
    ProfileNonblocking n m inner B (1 / α / q + 2 * B / (1 - q)) := by sorry
/-- If `B ≤ α u ^ 2` then capacity `1 / α + B + 2 u` suffices. -/
theorem prefix_optimized_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B u : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hu : 0 < u) (hub : B ≤ α * u ^ 2) :
    ProfileNonblocking n m inner B (1 / α + B + 2 * u) := by sorry
/-- Any nonnegative supersolution `L` of the load recurrence bounds every link. -/
theorem profile_load_envelope {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (L : ℕ → ℚ) (pos : ∀ t, 0 ≤ L t) (start : 1 ≤ L 0)
    (step : ∀ l : Fin k, (n l : ℚ) * L l.val + (m l - (1 : ℚ)) * B ≤ (m l : ℚ) * L (l.val + 1))
    (bound : ∀ l : Fin k, L (l.val + 1) ≤ S) : ProfileNonblocking n m inner B S := by sorry
/-- Capacity `1 + k (1 - 1 / n)` suffices at depth `k` for rates in `(0, 1]`. -/
theorem fixed_depth_bound {k n : ℕ} (hn : 2 ≤ n) :
    FixedAbove k n 0 (1 + (k : ℚ) * (1 - 1 / (n : ℚ))) := by sorry
/-- No speedup is needed when the prefix bound is at most one. -/
theorem unit_capacity_of_budget {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (h : 1 / (α * q) + B / (1 - q) ≤ 1) :
    ProfileNonblocking n m inner B 1 := by sorry
/-- No speedup is needed when the two-boundary bound is at most one. -/
theorem unit_capacity_two_boundary {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (h : 1 / α / q + 2 * B / (1 - q) ≤ 1) :
    ProfileNonblocking n m inner B 1 := by sorry
/-- Fourfold expansion at every level with rates at most `1 / 4` needs no speedup. -/
theorem unit_capacity_fourfold {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 4 * n l ≤ m l) (hb : B ≤ 1 / 4) :
    ProfileNonblocking n m inner B 1 := by sorry
/-- Each rate cap below one admits unit capacity at some finite cumulative expansion. -/
theorem exists_unit_expansion {B : ℚ} (hB : 0 < B) (hb : B < 1) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ),
      (∀ l, 1 ≤ n l) → (∀ l, 1 ≤ m l) → PrefixExpansion n m C → ProfileNonblocking n m inner B 1 := by sorry
/-- Without contraction, small enough rates route at `1 + ε`, uniformly in the profile. -/
theorem noncontracting_fluid_limit {ε : ℚ} (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ) (B : ℚ),
      (∀ l, 1 ≤ n l) → (∀ l, n l ≤ m l) → 0 < B → B ≤ δ → ProfileNonblocking n m inner B (1 + ε) := by sorry
/-- The cut bound is necessary for every positive rate cap. -/
theorem prefix_cut_necessary {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ}
    (hi : 1 ≤ inner) (hn : ∀ l, 1 ≤ n l) (hB : 0 < B) (h : ProfileNonblocking n m inner B S)
    (l : Fin k) : (prefixProduct n (l.val + 1) : ℚ) ≤ prefixProduct m (l.val + 1) * S := by sorry
/-- A fixed per-level contraction `α < 1` admits no depth-independent speedup. -/
theorem contracting_counterexample {α B : ℚ} (ha : α < 1) (hB : 0 < B) (S : ℚ) :
    ∃ k n m : ℕ, 1 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ α * (n : ℚ) ≤ m ∧
      ¬ProfileNonblocking (fun _ : Fin k => n) (fun _ => m) 1 B S := by sorry
/-- A family has a uniform finite speedup iff its cumulative expansion is bounded below. -/
theorem uniform_speedup_iff {F : (k : ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop}
    (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l)) {B : ℚ} (hB : 0 < B) :
    (∃ S : ℚ, 1 ≤ S ∧ ∀ k n m i, F k n m i → ProfileNonblocking n m i B S) ↔
    (∃ α : ℚ, 0 < α ∧ ∀ k n m i, F k n m i → PrefixExpansion n m α) := by sorry
/-- A family admits `C + ε` at small rates iff `n 0 * ⋯ * n l ≤ C * (m 0 * ⋯ * m l)` throughout. -/
theorem uniform_fluid_iff {F : (k : ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop}
    (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l)) {C : ℚ} (hc : 0 < C) :
    (∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ k n m i, F k n m i → ProfileNonblocking n m i δ (C + ε)) ↔
    (∀ k n m i, F k n m i → PrefixExpansion n m (1 / C)) := by sorry
/-- Add the other requests at unit capacity without moving routes on `s`, given residual space. -/
theorem strict_extension {k N d : ℕ} {n m : Fin k → ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    {x y : Fin d → Fin N} {v : Fin d → ℚ} (hv : ∀ e, 0 < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v)
    (s : Finset (Fin d)) (r : Fin d → Choices m)
    (installed : ∀ l a p, (s ∩ link n x r l a p).sum v ≤ 1 ∧ (s ∩ link n y r l a p).sum v ≤ 1)
    (space : ∀ e ∉ s, ∀ l, ∃ D : ℕ, (n l : ℚ) ≤ D * (1 - v e) ∧ 2 * D ≤ m l + 1) :
    ∃ z : Fin d → Choices m, (∀ e ∈ s, z e = r e) ∧ WithinProfileCapacity n x y v z 1 := by sorry
/-- The local space condition `n l + (m l - 1) B ≤ m l` gives unit capacity. -/
theorem unit_capacity_local {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (space : ∀ l, (n l : ℚ) + (m l - (1 : ℚ)) * B ≤ m l) : ProfileNonblocking n m inner B 1 := by sorry
/-- Rates at most `1 / 2` with `m l ≥ 2 n l - 1` need no speedup. -/
theorem unit_capacity_half {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (space : ∀ l, 2 * n l ≤ m l + 1) (hb : B ≤ 1 / 2) :
    ProfileNonblocking n m inner B 1 := by sorry
/-- Sevenfold expansion at the outer level, then no contraction, needs no speedup. -/
theorem unit_capacity_front {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (head : ∀ l : Fin k, l.val = 0 → 7 * n l ≤ m l)
    (rest : ∀ l, l.val ≠ 0 → n l ≤ m l) : ProfileNonblocking n m inner 1 1 := by sorry
/-- Cumulative expansion eight needs no speedup, even with local contractions. -/
theorem unit_capacity_cumulative {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (exp : PrefixExpansion n m 8) :
    ProfileNonblocking n m inner 1 1 := by sorry
/-- A sufficient, not sharp, space factor: `3 m l ≥ 8 n l` at every level needs no speedup. -/
theorem unit_capacity_all_rates {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (exp : ∀ l, 8 * n l ≤ 3 * m l) : ProfileNonblocking n m inner 1 1 := by sorry
/-- Every non-contracting profile routes all rates in `(0, 1]` at capacity `81 / 25`. -/
theorem heterogeneous_81_div_25 {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) : ProfileNonblocking n m inner 1 (81 / 25) := by sorry
/-- The symmetric family at capacity `81 / 25`. -/
theorem rearrangeablyNonblocking_81_div_25 : RearrangeablyNonblocking (81 / 25) := by sorry
/-- Rates above `1 / (M + 1)` route at the harmonic number `H_M` without contraction. -/
theorem profile_harmonic_floor {k N d : ℕ} {n m : Fin k → ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (M : ℕ) {x y : Fin d → Fin N} {v : Fin d → ℚ}
    (hv : ∀ e, 1 / ((M : ℚ) + 1) < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Choices m, WithinProfileCapacity n x y v r (harmonicSum M) := by sorry
/-- The least uniform capacity for cutoffs `1 / 3 ≤ θ < 1 / 2` is `3 / 2`. -/
theorem optimal_above_third {θ S : ℚ} (lo : 1 / 3 ≤ θ) (hi : θ < 1 / 2) :
    NonblockingAbove θ S ↔ 3 / 2 ≤ S := by sorry
/-- Exact capacity of every fixed symmetric network for cutoffs `1 / 3 ≤ θ < 1`. -/
theorem fixed_rate_floor_iff {k n : ℕ} {θ S : ℚ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (lo : 1 / 3 ≤ θ) (hi : θ < 1) : FixedAbove k n θ S ↔
      (if 1 / 2 ≤ θ then 1 else if k = 1 ∧ n = 2 then 2 * (1 - θ) else 3 / 2) ≤ S := by sorry
/-- Exact four-port capacity for every cutoff `θ < 1`. For `θ < 0` this covers zero and negative
rates, and the capacity remains `4 / 3`. -/
theorem four_port_cutoff_iff {θ S : ℚ} (ht : θ < 1) :
    FixedAbove 1 2 θ S ↔ max 1 (min (4 / 3) (2 * (1 - θ))) ≤ S := by sorry
/-- The four-port network has exact capacity `4 / 3` for rates in `(0, 1]`. -/
theorem binary_three_stage_exact (S : ℚ) : FixedAbove 1 2 0 S ↔ 4 / 3 ≤ S := by sorry
/-- Every other fixed symmetric network needs `3 / 2` when `θ < 1 / 2`. -/
theorem fixed_radix_lower {k n : ℕ} {θ S : ℚ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (other : k ≠ 1 ∨ n ≠ 2) (ht : θ < 1 / 2) (h : FixedAbove k n θ S) : 3 / 2 ≤ S := by sorry
/-- With enough ports, a non-expanding outer level forces `3 / 2` whatever happens deeper. -/
theorem heterogeneous_outer_lower {k inner : ℕ} {n m : Fin k → ℕ} {S : ℚ} (l : Fin k) (hl : l.val = 0)
    (hn : 2 ≤ n l) (hm : m l ≤ n l) (size : 2 * n l < inner * ∏ i, n i)
    (h : ProfileNonblocking n m inner 1 S) : 3 / 2 ≤ S := by sorry
/-- Rational testing is equivalent to rates in any Archimedean ordered field. -/
theorem profile_field_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ} :
    ProfileNonblocking n m inner B S ↔ FieldProfile K n m inner B S := by sorry
/-- The same transfer for the fixed network, including the signed-rate range `θ < 0`. -/
theorem fixed_field_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {k n : ℕ} {θ S : ℚ} : FixedAbove k n θ S ↔ FieldFixed K k n θ S := by sorry
/-- Unrounded upper bound for non-contracting and symmetric networks, and the `3 / 2` lower bound. -/
theorem sharpened_speedup_bounds :
    (∀ (k inner : ℕ) (n m : Fin k → ℕ), (∀ l, 1 ≤ n l) → (∀ l, n l ≤ m l) →
      ProfileNonblocking n m inner 1 (10916257337 / 3369504600)) ∧
    RearrangeablyNonblocking (10916257337 / 3369504600) ∧
    (∀ S : ℚ, RearrangeablyNonblocking S → (3 / 2 : ℚ) ≤ S) := by sorry
/-- The constant `204 / 35 < 6` suffices at every depth and radix. -/
theorem rearrangeablyNonblocking_204_div_35 : RearrangeablyNonblocking (204 / 35) := by sorry
/-- Affirmative answer to Turner and Melen (2003): one speedup serves every number of stages. -/
theorem exists_constant_speedup : ∃ S : ℚ, 1 ≤ S ∧ RearrangeablyNonblocking S := by sorry
/-- Any universal constant speedup is at least `3 / 2`. -/
theorem speedup_ge_three_halves (S : ℚ) (h : RearrangeablyNonblocking S) : (3 / 2 : ℚ) ≤ S := by sorry
/-- A universal speedup exists in `[3 / 2, 204 / 35]` and nothing below `3 / 2` works. -/
theorem constant_speedup_bounds :
    (∃ S : ℚ, (3 / 2 : ℚ) ≤ S ∧ S ≤ 204 / 35 ∧ RearrangeablyNonblocking S) ∧
    (∀ S : ℚ, RearrangeablyNonblocking S → (3 / 2 : ℚ) ≤ S) := by sorry

end MultirateClos
