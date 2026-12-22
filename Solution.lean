/-
Copyright 2026 tonerio.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import MultirateClos.Family
public import MultirateClos.LowerBound
public import MultirateClos.OrderLimits
public import MultirateClos.Exact
public import MultirateClos.Front
public import MultirateClos.Segments
public import MultirateClos.Transfer
public import MultirateClos.Weighted

@[expose] public section
namespace MultirateClos

/-- The unrestricted two-order question has a different answer from the port-tree problem. -/
theorem weak_discrepancy_exact (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : ℕ, ∀ f g : Fin d → ℕ, ∃ c : Fin d → Fin m, WeakOne f c ∧ WeakOne g c) ↔ m ≤ 2 :=
  weak_one_iff m hm

theorem two_order_ceiling_obstruction :
    ∃ f g : Fin 3 → ℕ, ∀ c : Fin 3 → Fin 2, ∃ s : Finset (Fin 3), ∃ j,
      (Segment f s ∨ Segment g s) ∧ ((s.filter fun e => c e = j).card - 1) * 2 > s.card - 1 :=
  ⟨_, _, binary_ceiling_fails⟩

/-- Every segment of either arbitrary order at every prefix, with varying multiplicities. -/
theorem shifted_segment_prefixes {k d : ℕ} (m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (f g : Fin d → ℕ) : ∃ r : Fin d → Choices m, ∀ u ∈ ({f, g} : Set (Fin d → ℕ)),
      ∀ t ≤ k, ∀ p : List ℕ, ∀ s : Finset (Fin d), Segment u s →
        ((s.filter fun e => path (r e) t = p).card - 2) * prefixProduct m t ≤ s.card - 2 := by
  obtain ⟨r, left, right⟩ := segment_routes f g hm k le_rfl
  refine ⟨r, ?_⟩
  intro u hu
  rcases hu with eq | eq
  · exact eq ▸ left
  · exact (show u = g from eq) ▸ right

/-- Independent labels at the two endpoints: one routing meets every shifted ceiling on both
sides. This is `route_cells` together with `LinkQuota.shift`. -/
theorem two_label_discrepancy {k N d : ℕ} (n m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (x y : Fin d → Fin N) (w v : Fin d → ℕ) :
    ∃ r : Fin d → Choices m, ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i z : ℕ), 0 < z →
      (((link n x r l a p).filter fun e => w e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (x e).val / prefixProduct n (l.val + 1) = a ∧ w e = i).card - z ∧
      (((link n y r l a p).filter fun e => v e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (y e).val / prefixProduct n (l.val + 1) = a ∧ v e = i).card - z := by
  obtain ⟨r, hx, hy⟩ := route_cells n hm x y w v
  refine ⟨r, fun l a p i z hz => ⟨?_, ?_⟩⟩
  · simpa only [cell, portBlock, Finset.filter_filter] using hx.shift hm l a p i z hz
  · simpa only [cell, portBlock, Finset.filter_filter] using hy.shift hm l a p i z hz

/-- All prefix link counts obey every positive shift, including the shifts one and two. -/
theorem heterogeneous_discrepancy {k N d : ℕ} (n m : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l)
    (x y : Fin d → Fin N) (w : Fin d → ℕ) :
    ∃ r : Fin d → Choices m, ∀ f ∈ ({x, y} : Set (Fin d → Fin N)),
      ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i z : ℕ), 0 < z →
      (((link n f r l a p).filter fun e => w e = i).card - z) * prefixProduct m (l.val + 1) ≤
        (Finset.univ.filter fun e => (f e).val / prefixProduct n (l.val + 1) = a ∧ w e = i).card - z := by
  obtain ⟨r, hx, hy⟩ := route_cells n hm x y w w
  refine ⟨r, ?_⟩
  intro f hf l a p i z hz
  have h : LinkQuota n f w r := by
    rcases hf with eq | eq
    · exact eq ▸ hx
    · exact (show f = y from eq) ▸ hy
  simpa only [cell, portBlock, Finset.filter_filter] using h.shift hm l a p i z hz

/-- One ceiling error for arbitrary successive products, including compensated contractions. -/
theorem prefix_expansion_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / (α * q) + B / (1 - q)) :=
  profile_geometric hn hm hα exp hB hq hq'

/-- Per-stage expansion, with both the one- and two-boundary formulas. -/
theorem stage_expansion_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 1 ≤ α) (exp : ∀ l, α * (n l : ℚ) ≤ m l)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / (α * q) + B / (1 - q)) ∧
    ProfileNonblocking n m inner B (1 / α / q + 2 * B / (1 - q)) :=
  ⟨profile_geometric hn hm (zero_lt_one.trans_le hα) (stage_expansion hα exp) hB hq hq',
    two_boundary_profile hn hm (zero_lt_one.trans_le hα) (stage_expansion hα exp) hB hq hq'⟩

theorem prefix_optimized_bound {k inner : ℕ} {n m : Fin k → ℕ} {α B u : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hu : 0 < u) (hub : B ≤ α * u ^ 2) :
    ProfileNonblocking n m inner B (1 / α + B + 2 * u) := optimized_profile hn hm hα exp hB hu hub

theorem profile_load_envelope {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (L : ℕ → ℚ) (pos : ∀ t, 0 ≤ L t) (start : 1 ≤ L 0)
    (step : ∀ l : Fin k, (n l : ℚ) * L l.val + (m l - (1 : ℚ)) * B ≤ (m l : ℚ) * L (l.val + 1))
    (bound : ∀ l : Fin k, L (l.val + 1) ≤ S) : ProfileNonblocking n m inner B S :=
  profile_envelope hn hm hB L pos start step bound

/-- The local estimate is sometimes better for shallow networks. -/
theorem fixed_depth_bound {k n : ℕ} (hn : 2 ≤ n) :
    FixedAbove k n 0 (1 + (k : ℚ) * (1 - 1 / (n : ℚ))) := by
  let L (i : ℕ) := 1 + (i : ℚ) * (1 - 1 / (n : ℚ))
  let u (_ : Fin k) := n
  have nz : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have one : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0 : ℚ) ≤ 1 - 1 / (n : ℚ) := sub_nonneg.mpr ((div_le_one nz).mpr one)
  have pn (i) : 1 ≤ u i := le_trans (by decide : 1 ≤ 2) hn
  have h : ProfileNonblocking u u n 1 (L k) := by
    apply profile_envelope pn pn zero_lt_one L (fun i => by unfold L; positivity) (by simp [L])
    · intro l
      unfold u L
      push_cast
      apply le_of_eq
      field_simp
      ring
    · intro l
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l.isLt) pos) _
  unfold ProfileNonblocking u at h
  rw [Finset.prod_const, Finset.card_fin, ← pow_succ'] at h
  intro d x y v hv valid
  obtain ⟨r, ok⟩ := h d x y v hv valid
  refine ⟨r, ?_⟩
  rintro l j ⟨p, a⟩
  rw [link_constant, link_constant]
  exact ok l a _

/-- A rational inequality guaranteeing unit internal capacity. -/
theorem unit_capacity_of_budget {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (h : 1 / (α * q) + B / (1 - q) ≤ 1) :
    ProfileNonblocking n m inner B 1 := unit_of_budget hn hm hα exp hB hq hq' h

theorem unit_capacity_two_boundary {k inner : ℕ} {n m : Fin k → ℕ} {α B q : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (h : 1 / α / q + 2 * B / (1 - q) ≤ 1) :
    ProfileNonblocking n m inner B 1 :=
  (two_boundary_profile hn hm hα exp hB hq hq').weaken le_rfl h

theorem unit_capacity_fourfold {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 4 * n l ≤ m l) (hb : B ≤ 1 / 4) :
    ProfileNonblocking n m inner B 1 :=
  unit_four hn (fun l => by have := hn l; have := hm l; omega)
    (stage_expansion (by norm_num) (fun l => by exact_mod_cast hm l)) hb

/-- The constant is independent of the entire profile, not just its depth. -/
theorem exists_unit_expansion {B : ℚ} (hB : 0 < B) (hb : B < 1) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ),
      (∀ l, 1 ≤ n l) → (∀ l, 1 ≤ m l) → PrefixExpansion n m C → ProfileNonblocking n m inner B 1 :=
  unit_integer_expansion hB hb

theorem noncontracting_fluid_limit {ε : ℚ} (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ) (B : ℚ),
      (∀ l, 1 ≤ n l) → (∀ l, n l ≤ m l) → 0 < B → B ≤ δ → ProfileNonblocking n m inner B (1 + ε) := by
  obtain ⟨δ, hd, h1, h⟩ := fluid_budget hε
  exact ⟨δ, hd, h1, fun k n m i B hn hm => h k n m i B hn (fun l => (hn l).trans (hm l))
    (noncontracting hm)⟩

theorem prefix_cut_necessary {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ}
    (hi : 1 ≤ inner) (hn : ∀ l, 1 ≤ n l) (hB : 0 < B) (h : ProfileNonblocking n m inner B S)
    (l : Fin k) : (prefixProduct n (l.val + 1) : ℚ) ≤ prefixProduct m (l.val + 1) * S :=
  profile_cut hi hn hB h l

theorem contracting_counterexample {α B : ℚ} (ha : α < 1) (hB : 0 < B) (S : ℚ) :
    ∃ k n m : ℕ, 1 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ α * (n : ℚ) ≤ m ∧
      ¬ProfileNonblocking (fun _ : Fin k => n) (fun _ => m) 1 B S :=
  contraction_obstruction ha hB S

theorem uniform_speedup_iff {F : (k : ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop}
    (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l)) {B : ℚ} (hB : 0 < B) :
    (∃ S : ℚ, 1 ≤ S ∧ ∀ k n m i, F k n m i → ProfileNonblocking n m i B S) ↔
    (∃ α : ℚ, 0 < α ∧ ∀ k n m i, F k n m i → PrefixExpansion n m α) := bounded_iff valid hB

theorem uniform_fluid_iff {F : (k : ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop}
    (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l)) {C : ℚ} (hc : 0 < C) :
    (∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ k n m i, F k n m i → ProfileNonblocking n m i δ (C + ε)) ↔
    (∀ k n m i, F k n m i → PrefixExpansion n m (1 / C)) := fluid_iff valid hc

/-- Add all remaining requests without disturbing any route already installed. -/
theorem strict_extension {k N d : ℕ} {n m : Fin k → ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    {x y : Fin d → Fin N} {v : Fin d → ℚ} (hv : ∀ e, 0 < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v)
    (s : Finset (Fin d)) (r : Fin d → Choices m)
    (installed : ∀ l a p, (s ∩ link n x r l a p).sum v ≤ 1 ∧ (s ∩ link n y r l a p).sum v ≤ 1)
    (space : ∀ e ∉ s, ∀ l, ∃ D : ℕ, (n l : ℚ) ≤ D * (1 - v e) ∧ 2 * D ≤ m l + 1) :
    ∃ z : Fin d → Choices m, (∀ e ∈ s, z e = r e) ∧ WithinProfileCapacity n x y v z 1 := by
  have eq (f : Fin d → Fin N) (l : Fin k) (a p) :
      s ∩ link n f r l a p = bundle n f r s (l.val + 1) a p := by ext; simp [link, bundle]
  simp_rw [eq] at installed
  obtain ⟨z, keep, hx, hy⟩ := fill_routes hn hm hv valid (r := r) (s := s)
    (fun l a p => (installed l a p).1) (fun l a p => (installed l a p).2) space Finset.univ
  rw [show s ∪ Finset.univ = Finset.univ by ext; simp] at hx hy
  exact ⟨z, keep, fun l a p => ⟨hx l a p, hy l a p⟩⟩

theorem unit_capacity_local {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (space : ∀ l, (n l : ℚ) + (m l - (1 : ℚ)) * B ≤ m l) : ProfileNonblocking n m inner B 1 :=
  local_unit hn hm hB space

theorem unit_capacity_half {k inner : ℕ} {n m : Fin k → ℕ} {B : ℚ}
    (hn : ∀ l, 1 ≤ n l) (space : ∀ l, 2 * n l ≤ m l + 1) (hb : B ≤ 1 / 2) :
    ProfileNonblocking n m inner B 1 := by
  have hm (l) : 1 ≤ m l := by have := hn l; have := space l; omega
  apply (local_unit hn hm (B := 1 / 2) (by norm_num) ?_).weaken hb le_rfl
  intro l
  have h : (2 : ℚ) * n l ≤ m l + (1 : ℚ) := by exact_mod_cast space l
  linarith

theorem unit_capacity_front {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (head : ∀ l : Fin k, l.val = 0 → 7 * n l ≤ m l)
    (rest : ∀ l, l.val ≠ 0 → n l ≤ m l) : ProfileNonblocking n m inner 1 1 := front_seven hn head rest

theorem unit_capacity_cumulative {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (exp : PrefixExpansion n m 8) :
    ProfileNonblocking n m inner 1 1 := cumulative_eight hn hm exp

theorem unit_capacity_all_rates {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (exp : ∀ l, 8 * n l ≤ 3 * m l) : ProfileNonblocking n m inner 1 1 :=
  unit_eight_thirds hn exp

/-- Arbitrary non-contracting heterogeneous profiles, at all rates up to one. -/
theorem heterogeneous_81_div_25 {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) : ProfileNonblocking n m inner 1 (81 / 25) :=
  profile_81_div_25 hn hm

theorem rearrangeablyNonblocking_81_div_25 : RearrangeablyNonblocking (81 / 25) :=
  symmetric_81_div_25

/-- Harmonic rank bounds under a rate floor; no ceiling loss at any level. -/
theorem profile_harmonic_floor {k N d : ℕ} {n m : Fin k → ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (M : ℕ) {x y : Fin d → Fin N} {v : Fin d → ℚ}
    (hv : ∀ e, 1 / ((M : ℚ) + 1) < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Choices m, WithinProfileCapacity n x y v r (harmonicSum M) := route_above hn hm M hv valid

theorem optimal_above_third {θ S : ℚ} (lo : 1 / 3 ≤ θ) (hi : θ < 1 / 2) :
    NonblockingAbove θ S ↔ 3 / 2 ≤ S := nonblocking_above_iff lo hi

theorem fixed_rate_floor_iff {k n : ℕ} {θ S : ℚ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (lo : 1 / 3 ≤ θ) (hi : θ < 1) :
    FixedAbove k n θ S ↔
      (if 1 / 2 ≤ θ then 1 else if k = 1 ∧ n = 2 then 2 * (1 - θ) else 3 / 2) ≤ S :=
  fixed_above_exact hk hn lo hi

theorem four_port_cutoff_iff {θ S : ℚ} (ht : θ < 1) :
    FixedAbove 1 2 θ S ↔ max 1 (min (4 / 3) (2 * (1 - θ))) ≤ S := four_exact ht

theorem binary_three_stage_exact (S : ℚ) : FixedAbove 1 2 0 S ↔ 4 / 3 ≤ S := by
  rw [four_exact (by norm_num)]
  norm_num

theorem fixed_radix_lower {k n : ℕ} {θ S : ℚ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (other : k ≠ 1 ∨ n ≠ 2) (ht : θ < 1 / 2) (h : FixedAbove k n θ S) : 3 / 2 ≤ S :=
  radix_obstruction hk hn (room_for_test hk hn other) ht h

theorem heterogeneous_outer_lower {k inner : ℕ} {n m : Fin k → ℕ} {S : ℚ} (l : Fin k) (hl : l.val = 0)
    (hn : 2 ≤ n l) (hm : m l ≤ n l) (size : 2 * n l < inner * ∏ i, n i)
    (h : ProfileNonblocking n m inner 1 S) : 3 / 2 ≤ S := profile_outer_lower l hl hn hm size h

/-- A rational cap and speedup can be tested on rational rates without loss,
including when the actual requests have arbitrary real rates. -/
theorem profile_field_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {k inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ} :
    ProfileNonblocking n m inner B S ↔ FieldProfile K n m inner B S := transfer_profile K

theorem fixed_field_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {k n : ℕ} {θ S : ℚ} : FixedAbove k n θ S ↔ FieldFixed K k n θ S := transfer_fixed K

/-- Original symmetric constant, retained with its original independent proof. -/
theorem rearrangeablyNonblocking_204_div_35 : RearrangeablyNonblocking (204 / 35) :=
  explicit_speedup

theorem exists_constant_speedup : ∃ S : ℚ, 1 ≤ S ∧ RearrangeablyNonblocking S :=
  ⟨81 / 25, by norm_num, symmetric_81_div_25⟩

theorem speedup_ge_three_halves (S : ℚ) (h : RearrangeablyNonblocking S) : (3 / 2 : ℚ) ≤ S :=
  lower_bound_three_halves S h

theorem constant_speedup_bounds :
    (∃ S : ℚ, (3 / 2 : ℚ) ≤ S ∧ S ≤ 204 / 35 ∧ RearrangeablyNonblocking S) ∧
    (∀ S : ℚ, RearrangeablyNonblocking S → (3 / 2 : ℚ) ≤ S) :=
  ⟨⟨81 / 25, by norm_num, by norm_num, symmetric_81_div_25⟩, lower_bound_three_halves⟩

/-- Unrounded bound on arbitrary non-contracting profiles and on the original family. -/
theorem sharpened_speedup_bounds :
    (∀ (k inner : ℕ) (n m : Fin k → ℕ), (∀ l, 1 ≤ n l) → (∀ l, n l ≤ m l) →
      ProfileNonblocking n m inner 1 (10916257337 / 3369504600)) ∧
    RearrangeablyNonblocking (10916257337 / 3369504600) ∧
    (∀ S : ℚ, RearrangeablyNonblocking S → (3 / 2 : ℚ) ≤ S) := by
  refine ⟨fun _ _ _ _ => profile_table_bound, symmetric_of_profile ?_, lower_bound_three_halves⟩
  intro k n _ hn
  exact profile_table_bound (fun _ => le_trans (by decide : 1 ≤ 2) hn) (fun _ => le_rfl)

end MultirateClos
