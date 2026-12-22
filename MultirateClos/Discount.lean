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

public import MultirateClos.Prices
public import MultirateClos.Ranks

/-! At one port and one price, choose a maximum set of discounts subject to the rank
limits. If not everyone qualifies, the cheapest excluded request witnesses a tight
threshold. Everyone below that threshold has a discount; above it the packing test pays
for the entire class. Both ends of an edge may do this independently. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {E : Type} [DecidableEq E] {q a b x y : ℚ}

def Permitted (q a b x y : ℚ) (v : E → ℚ) (t : Finset E) : Prop :=
  ∀ θ j, Tier q a b x y θ j → #(t.filter fun e => θ < v e) ≤ j

/-- A binding tier certifies the bill for the expensive part of the class. -/
theorem binding_charge {s t : Finset E} {v : E → ℚ} (sub : t ⊆ s) (row : PriceRow q a b x y)
    (hv : ∀ e ∈ s, 0 < v e) (mass : s.sum v ≤ 1) {θ : ℚ} {j : ℕ} (tier : Tier q a b x y θ j)
    (tight : #(t.filter fun e => θ < v e) = j) :
    (s.filter fun e => θ < v e).sum (fun e => q * (if e ∈ t then b else a)) ≤
      (s.filter fun e => θ < v e).sum v := by
  let u := s.filter fun e => θ < v e
  by_cases ne : u.Nonempty
  · have size : (#u : ℚ) * θ < u.sum v := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty ne fun e he => (mem_filter.mp he).2
    have small : u.sum v ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ s)
      (fun e he _ => (hv e he).le)).trans mass
    have pay := row.pack θ j tier #u (size.trans_le small)
    have select : (u.filter fun e => e ∈ t) = t.filter fun e => θ < v e := by
      ext e
      simp only [u, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    have eq (e : E) : q * (if e ∈ t then b else a) = q * a - if e ∈ t then q * (a - b) else 0 := by
      split <;> ring
    change u.sum _ ≤ u.sum _
    simp_rw [eq]
    rw [sum_sub_distrib, ← sum_filter, select, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, tight]
    linarith only [pay, size]
  · change u.sum _ ≤ u.sum _
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem choose_discounts {s : Finset E} {v : E → ℚ} (row : PriceRow q a b x y)
    (hb : 0 < b) (hq : q < 1) (low : ∀ e ∈ s, b < v e) (mass : s.sum v ≤ 1) :
    ∃ t ⊆ s, Permitted q a b x y v t ∧
      s.sum (fun e => q * (if e ∈ t then b else a)) ≤ s.sum v := by
  classical
  let F := s.powerset.filter (Permitted q a b x y v)
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ _ _ => by simp⟩
  obtain ⟨t, ht, best⟩ := exists_max_image F card ⟨∅, empty⟩
  obtain ⟨sub, ok⟩ := mem_filter.mp ht
  have sub' := mem_powerset.mp sub
  refine ⟨t, sub', ok, ?_⟩
  have cheap (e) (he : e ∈ s) (et : e ∈ t) : q * (if e ∈ t then b else a) ≤ v e := by
    rw [ite_eq_left et]
    exact (mul_le_of_le_one_left hb.le hq.le).trans (low e he).le
  by_cases all : s ⊆ t
  · exact sum_le_sum fun e he => cheap e he (all he)
  have diff : (s \ t).Nonempty := sdiff_nonempty.mpr all
  obtain ⟨e, he, least⟩ := exists_min_image (s \ t) v diff
  obtain ⟨es, et⟩ := mem_sdiff.mp he
  have no : ¬Permitted q a b x y v (insert e t) := by
    intro good
    have le := best (insert e t) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset es sub'), good⟩)
    rw [card_insert_of_notMem et] at le
    omega
  unfold Permitted at no
  push Not at no
  obtain ⟨θ, j, tier, over⟩ := no
  have cap := ok θ j tier
  rw [filter_insert] at over
  split at over
  · rename_i high
    rw [card_insert_of_notMem (fun h => et (mem_filter.mp h).1)] at over
    have tight : #(t.filter fun e => θ < v e) = j := by omega
    have bind := binding_charge sub' row (fun f hf => hb.trans (low f hf)) mass tier tight
    rw [← sum_filter_add_sum_filter_not s (fun f => θ < v f),
      ← sum_filter_add_sum_filter_not s (fun f => θ < v f) v]
    apply add_le_add bind
    apply sum_le_sum
    intro f hf
    obtain ⟨fs, le⟩ := mem_filter.mp hf
    exact cheap f fs (by
      by_contra ft
      exact le (high.trans_le (least f (mem_sdiff.mpr ⟨fs, ft⟩))))
  · omega

variable {N d : ℕ} {P X Y : ℕ → ℚ} {A : ℚ} {port : Fin d → Fin N} {rate : Fin d → ℚ}

/-- Only the nominal price and a fixed number of within-label ranks pass to the router. -/
structure Billing (q : ℚ) (P X Y : ℕ → ℚ) (port : Fin d → Fin N) (rate : Fin d → ℚ)
    (w : Fin d → ℕ) : Prop where
  total : ∀ j, (univ.filter fun e => port e = j).sum (fun e => q * P (w e)) ≤ 1
  cap : ∀ i θ j, Tier q (P i) (P (i + 1)) (X i) (Y i) θ j → PortRank port w rate (i + 1) θ j

/-- Each port computes its own labels, subject only to its own rate budget. -/
theorem bill_port (hp : PricePlan q P X Y A) (hv : ∀ e, 0 < rate e)
    (valid : ∀ j, (univ.filter fun e => port e = j).sum rate ≤ 1) :
    ∃ w, Billing q P X Y port rate w := by
  choose base low high using fun e => hp.interval (hv e)
  let S (a : Fin N) (i : ℕ) := (univ.filter fun e => port e = a).filter fun e => base e = i
  have group_low (a i) (e) (he : e ∈ S a i) : P (i + 1) < rate e := by
    rw [← (mem_filter.mp he).2]
    exact low e
  have mass (a i) : (S a i).sum rate ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => (hv e).le)).trans (valid a)
  choose t sub cap cost using fun a i => choose_discounts (hp.row i) (hp.pos (i + 1)) hp.ratio.2
    (group_low a i) (mass a i)
  let w (e) := if e ∈ t (port e) (base e) then base e + 1 else base e
  refine ⟨w, ?_, ?_⟩
  · intro a
    let I := univ.image base
    have hi (e : Fin d) : base e ∈ I := mem_image_of_mem _ (mem_univ e)
    apply le_trans _ (valid a)
    rw [← sum_fiberwise_of_maps_to (fun e _ => hi e), ← sum_fiberwise_of_maps_to (fun e _ => hi e) rate]
    apply sum_le_sum
    intro i _
    apply le_trans _ (cost a i)
    apply sum_le_sum
    intro e he
    obtain ⟨he, be⟩ := mem_filter.mp he
    have port_eq := (mem_filter.mp he).2
    unfold w
    rw [port_eq, be]
    split <;> exact le_rfl
  · intro i θ j tier a
    have bot : P (i + 1) ≤ θ := by
      obtain ⟨l, m, u⟩ := (hp.row i).levels
      rcases tier with h | h | h | h <;> linarith [h.1]
    by_cases ha : a < N
    · apply le_trans _ (cap ⟨a, ha⟩ i θ j tier)
      apply card_le_card
      intro e he
      simp only [above, cell, portBlock, mem_filter, mem_univ, true_and, Nat.div_one] at he
      obtain ⟨⟨pa, we⟩, gt⟩ := he
      apply mem_filter.mpr
      refine ⟨?_, gt⟩
      unfold w at we
      split at we
      · rename_i ticket
        rw [show (⟨a, ha⟩ : Fin N) = port e from Fin.ext pa.symm, ← Nat.succ.inj we]
        exact ticket
      · have h := high e
        rw [we] at h
        exact (not_le.mpr (bot.trans_lt gt) (h.resolve_left (Nat.succ_ne_zero i))).elim
    · have emp : above port w rate 1 a (i + 1) θ = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        have eq : (port e).val = a := by
          simpa only [Nat.div_one] using (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
        exact ha (eq ▸ (port e).isLt)
      simp [emp]

end MultirateClos
