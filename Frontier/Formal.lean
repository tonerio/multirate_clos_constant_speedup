/-
Copyright 2026 tonerio.
Licensed under the Apache License, Version 2.0 (see LICENSE).
SPDX-License-Identifier: Apache-2.0

The thirteen-row table modifies the five-row certificate of MultirateClos.Prices.
-/
module

public import MultirateClos.Transfer
public import MultirateClos.LowerBound

/-!
# Capacity and the cost of monotone pricing

All routing claims here use the original network predicates. The obstructions in the
last sections concern proof methods. They quantify over prices, separately from the
quantifiers over networks and traffic.
-/

@[expose] public section

namespace Frontier.Formal

open MultirateClos Finset

set_option maxHeartbeats 1200000 in
/-- Extend the table past 1/36. In row three, 15 requests strictly above
12354/184975 would exceed one. A different bound of 15 still applies above the
lower threshold. The final price starts an infinite geometric remainder. -/
private theorem first_seven {A : ℚ} (t : Priced (24/35) (10000/789869) A) :
    Priced (24/35) (1/3) (36887223516889/62907407228484 + A) := by
  have s₆ := price_step (D := 78) (E := 78) (a := 100 / 5349)
    (x := 211760 / 16587249) (y := 210880 / 16587249)
    t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₅ := price_step (D := 52) (E := 53) (a := 1 / 36)
    (x := 30711 / 1622530) (y := 1174 / 62405)
    s₆ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₄ := price_step (D := 35) (E := 35) (a := 1 / 24) (x := 104 / 3675) (y := 103 / 3675)
    s₅ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₃ := price_step (D := 23) (E := 23) (a := 48 / 755)
    (x := 26099 / 607775) (y := 25702 / 607775)
    s₄ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₂ := price_step (D := 14) (E := 15) (a := 1 / 10)
    (x := 12354 / 184975) (y := 1724 / 26425)
    s₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₁ := price_step (D := 9) (E := 9) (a := 1 / 6) (x := 172 / 1575) (y := 164 / 1575)
    s₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, x, y, hp, start⟩ := price_step (D := 4) (E := 5) (a := 1 / 3) (x := 1 / 5)
    (y := 32 / 175) s₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨p, x, y, ⟨hp.ratio, hp.pos, hp.row, fun n => (hp.budget n).trans
    (by norm_num [← add_assoc])⟩, start⟩

private theorem increase_budget {a q A B : ℚ} (t : Priced q a A) (le : A ≤ B) :
    Priced q a B := by
  obtain ⟨p, x, y, hp, eq⟩ := t
  exact ⟨p, x, y, ⟨hp.ratio, hp.pos, hp.row, fun n => (hp.budget n).trans le⟩, eq⟩

theorem seven_rows : Priced (24 / 35) (1 / 3) (4482650246096509 / 1383962959026648 - 21 / 8) :=
  increase_budget (first_seven (price_tail (by norm_num) (by norm_num) (by norm_num))) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- Six further transitions, followed by the geometric tail at 80359/62500000.
All three packing tests at each transition are rational inequalities. -/
theorem thirteen_rows : Priced (24/35) (1/3) (275/448) := by
  have t := price_tail (q := 24/35) (a := 80359/62500000) (by norm_num)
    (by norm_num) (by norm_num)
  have s₁₂ := price_step (D := 777) (E := 777) (a := 1877327/1000000000)
    (x := 182261437/141640625000) (y := 1457499913/1133125000000)
    t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₁₁ := price_step (D := 532) (E := 532) (a := 342831/125000000)
    (x := 874934049/465500000000) (y := 2186037141/1163750000000)
    s₁₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₁₀ := price_step (D := 363) (E := 364) (a := 200507/50000000)
    (x := 90900833/33085937500) (y := 546433491/199062500000)
    s₁₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₉ := price_step (D := 248) (E := 249) (a := 1174107/200000000)
    (x := 872419371/217000000000) (y := 8331671/2075000000)
    s₁₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₈ := price_step (D := 169) (E := 170) (a := 8609531/1000000000)
    (x := 335139633/56875000000) (y := 2187213417/371875000000)
    s₉ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₇ := price_step (D := 115) (E := 116) (a := 10000/789869)
    (x := 3440401204924317/397402840625000000) (y := 1730401204924317/200429258750000000)
    s₈ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact increase_budget (first_seven s₇) (by norm_num)

theorem profile_1451_div_448 {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (1451/448) :=
  (paid_profile thirteen_rows hn hm).weaken le_rfl (by norm_num)

/-- All positive rational rates up to one. No upper bound on depth or radix. -/
theorem symmetric_1451_div_448 : RearrangeablyNonblocking (1451/448) := by
  apply symmetric_of_profile
  intro k n _ hn
  exact profile_1451_div_448 (fun _ => by omega) (fun _ => le_rfl)

theorem profile_seven_rows {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (4482650246096509 / 1383962959026648) :=
  (paid_profile seven_rows hn hm).weaken le_rfl (by norm_num)

theorem symmetric_seven_rows :
    RearrangeablyNonblocking (4482650246096509 / 1383962959026648) := by
  apply symmetric_of_profile
  intro k n _ hn
  exact profile_seven_rows (fun _ => by omega) (fun _ => le_rfl)

theorem symmetric_3239 : RearrangeablyNonblocking (3239 / 1000) :=
  symmetric_seven_rows.mono (by norm_num)

theorem comparison :
    (1451/448 : ℚ) < 4482650246096509 / 1383962959026648 ∧
    (4482650246096509 / 1383962959026648 : ℚ) < 3239 / 1000 ∧
    (3239 / 1000 : ℚ) < 10916257337 / 3369504600 ∧
    (10916257337 / 3369504600 : ℚ) < 81 / 25 := by norm_num

/-- The original stage-crossbar formulation over any Archimedean ordered field.
The strict floor is zero, and every input and output uses the same route. -/
theorem symmetric_field (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    FieldFixed K k n 0 (1451/448) := by
  have r : FixedAbove k n 0 (1451/448) := symmetric_1451_div_448 k n hk hn
  simpa using (transfer_fixed K).mp r

/-- The network lower bound, transported using an explicit depth-two witness. -/
theorem symmetric_field_lower (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (S : ℚ)
    (h : ∀ k n : ℕ, 1 ≤ k → 2 ≤ n → FieldFixed K k n 0 (S : K)) : 3 / 2 ≤ S := by
  apply lower_bound_three_halves
  intro k n hk hn
  exact (transfer_fixed K (k := k) (n := n) (θ := 0) (S := S)).mpr (by
    simpa using h k n hk hn)

section Peak

/- The accounting below adapts the label and fiber sums of MultirateClos.PaidRouting.
The saving from the first two ranks is taken exactly once, even for an empty head. -/

variable {k N d inner : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
    {P X Y : ℕ → ℚ} {q A B : ℚ} {x : Fin d → Fin N} {v : Fin d → ℚ} {w : Fin d → ℕ}

private theorem peak_head (s : Finset (Fin d)) (hb : 1/3 ≤ B) (top : ∀ e, v e ≤ B)
    (one : #(s.filter fun e => 1/2 < v e) ≤ 1)
    (two : #(s.filter fun e => 1/3 < v e) ≤ 2) :
    s.sum v + (3/2 - (B + min B (1/2))) ≤ ((#s - 1 : ℕ) : ℚ) * (1/3) + 7/6 := by
  let c := min B (1/2)
  have lo : 1/3 ≤ c := le_min hb (by norm_num)
  have hi : c ≤ B := min_le_left _ _
  have first : #(s.filter fun e => c < v e) ≤ 1 := by
    refine le_trans (card_le_card ?_) one
    intro e he
    obtain ⟨mem, le⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem, (min_lt_iff.mp le).resolve_left (not_lt_of_ge (top e))⟩
  have cost (e) (_ : e ∈ s) : v e ≤ 1/3 + (if 1/3 < v e then c-1/3 else 0) +
      (if c < v e then B-c else 0) := by
    split_ifs <;> linarith [top e]
  have sum := sum_le_sum cost
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at sum
  have a := step_charge s lo two
  have b := step_charge s hi first
  push_cast at a b
  have cnt : (#s : ℚ) ≤ ((#s - 1 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (show #s ≤ #s - 1 + 1 by omega)
  change s.sum v + (3/2 - (B+c)) ≤ _
  linarith only [cnt, sum, a, b]

private theorem peak_label (hp : PricePlan q P X Y A) (start : P 0 = 1 / 3)
    (bill : Billing q P X Y x v w) (hm : ∀ l, 1 ≤ m l) (hb : 1/3 ≤ B) (hi : B ≤ 1)
    (hv : ∀ e, 0 < v e ∧ v e ≤ B) (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (h : Ranked n x w v r) (l : Fin k) (a : ℕ) (p : List ℕ) (i : ℕ) :
    ((link n x r l a p).filter fun e => w e = i).sum v +
      (if i = 0 then 3/2 - (B + min B (1/2)) else 0) ≤
      (cell x w (prefixProduct n (l.val + 1)) a i).sum (fun e => P (w e)) /
        (prefixProduct m (l.val + 1) : ℚ) + allowance q P X Y i := by
  by_cases zero : i = 0
  · subst i
    rw [ite_eq_left rfl, allowance]
    let s := cell x w (prefixProduct n (l.val+1)) a 0
    let t := (link n x r l a p).filter fun e => w e = 0
    let M := prefixProduct m (l.val+1)
    have one := h.2 l a p 0 (1/2) 1 (by norm_num)
      (port_rank (fun e => (hv e).1) valid w 0 (by norm_num) (by norm_num))
    have two := h.2 l a p 0 (1/3) 2 (by norm_num)
      (port_rank (fun e => (hv e).1) valid w 0 (by norm_num) (by norm_num))
    have count : ((#t - 1 : ℕ) : ℚ) * (M : ℚ) ≤ #s := by
      exact_mod_cast (h.1.shift hm l a p 0 1 (by decide)).trans (Nat.sub_le _ _)
    have pos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos hm _
    apply (peak_head t hb (fun e => (hv e).2) one two).trans
    apply add_le_add_left
    rw [← start, le_div_iff₀ pos, mul_right_comm]
    apply (mul_le_mul_of_nonneg_right count (hp.pos 0).le).trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => le_of_eq (congrArg P (mem_filter.mp he).2.symm)
  · rw [ite_eq_right zero, add_zero]
    exact label_bound hp start bill hm (fun e => ⟨(hv e).1, (hv e).2.trans hi⟩) valid h l a p i

private theorem peak_load (hp : PricePlan q P X Y A) (start : P 0 = 1/3)
    (bill : Billing q P X Y x v w) (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hb : 1/3 ≤ B) (hi : B ≤ 1) (hv : ∀ e, 0 < v e ∧ v e ≤ B)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1) (h : Ranked n x w v r)
    (l : Fin k) (a : ℕ) (p : List ℕ) :
    (link n x r l a p).sum v + (3/2 - (B + min B (1/2))) ≤ 1/q + (7/6 + A) := by
  let U := prefixProduct n (l.val+1)
  let M := prefixProduct m (l.val+1)
  let W := insert 0 (univ.image w)
  have hW (e : Fin d) : w e ∈ W := mem_insert_of_mem (mem_image_of_mem w (mem_univ e))
  have zero : 0 ∈ W := mem_insert_self _ _
  have mp (j) := (hn j).trans (hm j)
  have sum := sum_le_sum (s := W) fun i _ => peak_label hp start bill mp hb hi hv valid h l a p i
  unfold cell at sum
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left zero, ← sum_div,
    sum_fiberwise_of_maps_to (fun e _ => hW e) v,
    sum_fiberwise_of_maps_to (fun e _ => hW e) (fun e => P (w e))] at sum
  have mass : (portBlock x U a).sum (fun e => q * P (w e)) ≤ (U : ℚ) :=
    block_mass x _ bill.total U a (prefixProduct_pos hn _)
  rw [← mul_sum, mul_comm] at mass
  have big : (U : ℚ) ≤ M := by exact_mod_cast prefix_mono hm (l.val+1)
  have pos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos mp (l.val+1)
  have mean : (portBlock x U a).sum (fun e => P (w e)) / (M : ℚ) ≤ 1/q := by
    rw [div_le_div_iff₀ pos hp.ratio.1, one_mul]
    exact mass.trans big
  exact sum.trans (add_le_add mean (allowance_sum hp W))

/-- A uniform improvement depending on the maximum individual rate.
There is no positive lower cutoff. -/
theorem peak_profile (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hb : 1/3 ≤ B) (hi : B ≤ 1) :
    ProfileNonblocking n m inner B (779/448 + B + min B (1/2)) := by
  obtain ⟨P, X, Y, hp, start⟩ := thirteen_rows
  intro d x y v hv valid
  obtain ⟨w, bw⟩ := bill_port hp (fun e => (hv e).1) valid.1
  obtain ⟨z, bz⟩ := bill_port hp (fun e => (hv e).1) valid.2
  obtain ⟨r, h⟩ := refine_layers (layer_nested n x w v) (layer_nested n y z v)
    (fun l => (hn l).trans (hm l)) k le_rfl
  have hx := h.ranked (fun _ => subset_union_left) hn hm (fun e => (hv e).1)
  have hy := h.ranked (fun _ => subset_union_right) hn hm (fun e => (hv e).1)
  refine ⟨r, fun l a p => ⟨?_, ?_⟩⟩
  · linarith only [peak_load hp start bw hn hm hb hi hv valid.1 hx l a p]
  · linarith only [peak_load hp start bz hn hm hb hi hv valid.2 hy l a p]

theorem peak_symmetric {n : ℕ} (hn : 2 ≤ n) (hb : 1/3 ≤ B) (hi : B ≤ 1)
    {x y : Fin d → Fin (n^(k+1))} (hv : ∀ e, 0 < v e ∧ v e ≤ B)
    (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Fin k → Fin n, WithinLinkCapacity x y v r (779/448 + B + min B (1/2)) := by
  have prof := peak_profile (n := fun _ : Fin k => n) (m := fun _ => n) (inner := n)
    (fun _ => by omega) (fun _ => le_rfl) hb hi
  unfold ProfileNonblocking at prof
  rw [prod_const, card_fin, ← pow_succ'] at prof
  obtain ⟨r, ok⟩ := prof d x y v hv valid
  refine ⟨r, ?_⟩
  rintro l j ⟨p, a⟩
  rw [link_constant, link_constant]
  exact ok l a _

theorem three_at_341_div_448 {n : ℕ} (hn : 2 ≤ n) {x y : Fin d → Fin (n^(k+1))}
    (hv : ∀ e, 0 < v e ∧ v e ≤ 341/448) (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Fin k → Fin n, WithinLinkCapacity x y v r 3 := by
  simpa only [show (779/448 + 341/448 + min (341/448) (1/2) : ℚ) = 3 by norm_num [min_def]]
    using peak_symmetric hn (by norm_num) (by norm_num) hv valid

/-- Any network instance refuting 5/2 must simultaneously contain a small
rate and a large one. This is a necessary condition for a counterexample. -/
theorem blocked_five_halves {n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {x y : Fin d → Fin (n^(k+1))} (hv : ∀ e, 0 < v e ∧ v e ≤ 1)
    (valid : PortAdmissible x y v)
    (blocked : ¬ ∃ r : Fin d → Fin k → Fin n, WithinLinkCapacity x y v r (5/2)) :
    (∃ e, v e ≤ 1/7) ∧ (∃ e, 341/896 < v e) := by
  constructor
  · by_contra! high
    have h : NonblockingAbove (1/7) (5/2) :=
      (nonblocking_above 6).mono (by norm_num) (by norm_num [harmonicSum, sum_range_succ])
    exact blocked (h k n hk hn d x y v (fun e => ⟨high e, (hv e).2⟩) valid)
  · by_contra! low
    have cap (e) := And.intro (hv e).1 (low e)
    apply blocked
    simpa only [show (779/448 + 341/896 + min (341/896) (1/2) : ℚ) = 5/2 by norm_num [min_def]]
      using peak_symmetric hn (by norm_num) (by norm_num) cap valid

end Peak

section TableBarrier

variable {q a b x y : ℚ}

/-- A necessary cost per unit of price decrease. Even the three-customer
population fits above each intermediate threshold. When the next price is
small enough, five customers also pass the last population test. -/
private theorem row_floor (h : PriceRow q a b x y) (hq : 0 < q) (hu : q < 1)
    (ha : a ≤ 1 / 3) (hb : 0 < b) :
    (6 * q - 11 / 4) * (a - b) ≤ q * a + x + y - 2 * b := by
  obtain ⟨by', yx, xa⟩ := h.levels
  have qa : q * a < 1 / 3 := by linarith [mul_le_mul_of_nonneg_left ha hq.le]
  have ax := h.pack x 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 3 (by push_cast; linarith)
  have ay := h.pack y 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) 3 (by push_cast; linarith)
  push_cast at ax ay
  have basic : 2*q*(a-b) + (3*q-2)*b ≤ q*a + x + y - 2*b := by linarith
  have ba := by'.trans (yx.trans xa)
  have d : 0 < a - b := by
    have pos : 0 < a := pos_of_mul_pos_right (hb.trans_le ba) hq.le
    exact sub_pos.mpr (ba.trans_lt (mul_lt_of_lt_one_left pos hu))
  apply le_trans _ basic
  rcases le_total q (2 / 3) with small | large
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
    have m := mul_nonneg (show 0 ≤ 2 - 3*q by linarith) (sub_nonneg.mpr ba)
    have t := mul_nonneg (show 0 ≤ 7*(q-5/8)^2 + 1/64 by positivity) d.le
    linarith only [m, t]
  · by_cases near : 4 * (a-b) ≤ 3*b
    · linarith only [mul_nonneg (show 0 ≤ 3*q-2 by linarith)
        (sub_nonneg.mpr near), d]
    have ab := h.pack b 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) 5
      (by push_cast; linarith)
    push_cast at ab
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
    have m := mul_le_mul_of_nonneg_left ab (show 0 ≤ 3*q-2 by linarith)
    have t := mul_nonneg (show 0 ≤ (208*q-151)^2 + 79 by positivity) d.le
    linarith only [m, t]

/-- This obstruction applies to every table accepted by PricePlan, including
infinitely many transitions and all rational ratios. -/
theorem price_plan_barrier {A : ℚ} (plan : Priced q (1 / 3) A) :
    (123 / 40 : ℚ) < 1 / q + (7 / 6 + A) := by
  obtain ⟨P, X, Y, hp, start⟩ := plan
  obtain ⟨pos, small⟩ := hp.ratio
  have top (i : ℕ) : P i ≤ 1 / 3 := by
    induction i with
    | zero => exact start.le
    | succ i ih =>
      exact (hp.decay i).trans ((mul_le_of_le_one_left (hp.pos i).le small.le).trans ih)
  let c := 6*q-11/4
  have budget (i : ℕ) : c * (P 0 - P i) ≤ A := by
    have s := sum_le_sum (s := range i) fun j _ =>
      row_floor (hp.row j) pos small (top j) (hp.pos (j+1))
    rw [← mul_sum, sum_range_sub'] at s
    exact s.trans (hp.budget i)
  have cost : c * (1 / 3) ≤ A := by
    by_cases hc : 0 < c
    · by_contra! bad
      obtain ⟨i, hi, _⟩ := hp.interval (div_pos (sub_pos.mpr bad) hc)
      have h := budget (i+1)
      rw [start] at h
      linarith only [h, (lt_div_iff₀ hc).mp hi]
    · have h := budget 0
      linarith
  unfold c at cost
  have aux : 113 / 40 < 1/q + 2*q := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ pos]
    linarith [sq_nonneg (q-113/160)]
  linarith

end TableBarrier

/-- An instance, its actual routing consequence, and the obstruction for *all*
instances of exactly the same pricing rule. -/
theorem table_barrier_nonempty :
    (∃ q A : ℚ, Priced q (1 / 3) A ∧
      1 / q + (7 / 6 + A) = 1451/448 ∧
      RearrangeablyNonblocking (1 / q + (7 / 6 + A))) ∧
    (∀ q A : ℚ, Priced q (1 / 3) A → 123 / 40 < 1 / q + (7 / 6 + A)) := by
  refine ⟨⟨_, _, thirteen_rows, by norm_num, ?_⟩, fun _ _ => price_plan_barrier⟩
  apply symmetric_of_profile
  intro k n _ hn
  exact paid_profile thirteen_rows (fun _ => by omega) (fun _ => le_rfl)

section Intervals

/-- Sum of the first m+1 local rank bounds in one rate interval with top a. -/
def rankSum (a : ℚ) : ℕ → ℚ
  | 0 => a
  | m+1 => rankSum a m + min a (1 / ((m : ℚ) + 2))

/-- A restricted proof method. Interval i is (u (i+1), u i]. Its price P i
is charged against B times each individual rate. The first hit costs a
separate allowance C i. Each subsequent hit is paid from one further price.
We test all lengths allowed by the per-port rank envelope 1, 1/2, 1/3, ...
and budget the allowances by finite partial sums. -/
structure MonotonePartition (B A : ℚ) (u P C : ℕ → ℚ) : Prop where
  multiplier : 1 ≤ B
  start : u 0 = 1
  pos : ∀ i, 0 < u i
  down : ∀ i, u (i+1) < u i
  covers : ∀ ε : ℚ, 0 < ε → ∃ i, u i < ε
  charge : ∀ i v, u (i+1) < v → v ≤ u i → P i ≤ B*v
  ranks : ∀ i (m : ℕ), u (i+1) < 1 / ((m : ℚ)+1) →
    rankSum (u i) m ≤ C i + (m : ℚ) * P i
  budget : ∀ n, ∑ i ∈ range n, C i ≤ A

variable {B A : ℚ} {u P C : ℕ → ℚ}

private theorem interval_price (h : MonotonePartition B A u P C) (i : ℕ) :
    P i ≤ B * u (i+1) := by
  have pos : 0 < B := lt_of_lt_of_le zero_lt_one h.multiplier
  by_contra! bad
  obtain ⟨v, lo, hi⟩ := exists_between (lt_min (h.down i) ((lt_div_iff₀ pos).mpr
    (by simpa [mul_comm] using bad) : u (i+1) < P i / B))
  obtain ⟨le, gt⟩ := lt_min_iff.mp hi
  linarith only [h.charge i v lo le.le, (lt_div_iff₀ pos).mp gt]

private theorem rank_linear {a : ℚ} (m : ℕ) (h : a ≤ 1 / ((m : ℚ) + 1)) :
    rankSum a m = ((m : ℚ)+1)*a := by
  induction m with
  | zero => simp [rankSum]
  | succ m ih =>
    push_cast at h
    rw [show (m : ℚ)+1+1 = m+2 by ring] at h
    rw [rankSum, min_eq_left h, ih (h.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))]
    push_cast
    ring

/-- Charge the decrease in the truncated harmonic sum. If a rank is below
the interval, its clipped contribution is constant and we drop that rank. -/
private theorem interval_step (h : MonotonePartition B A u P C) (i m : ℕ) :
    rankSum (u i) m - rankSum (u (i+1)) m ≤ C i + ((m : ℚ)*(B-1)-1)*u (i+1) := by
  have top : u i ≤ 1 := by
    induction i with
    | zero => exact h.start.le
    | succ j ih => exact (h.down j).le.trans ih
  have full (j : ℕ) (hj : u (i+1) < 1 / ((j : ℚ)+1)) :
      rankSum (u i) j - rankSum (u (i+1)) j ≤ C i + ((j : ℚ)*(B-1)-1)*u (i+1) := by
    rw [rank_linear j hj.le]
    linarith only [h.ranks i j hj, mul_le_mul_of_nonneg_left (interval_price h i)
      (Nat.cast_nonneg (α := ℚ) j)]
  induction m with
  | zero => apply full; simpa using (h.down i).trans_le top
  | succ m ih =>
    by_cases hi : u (i+1) < 1 / (((m+1 : ℕ) : ℚ)+1)
    · exact full _ hi
    have bottom : 1 / ((m : ℚ)+2) ≤ u (i+1) := by
      push_cast at hi
      rw [show (m : ℚ)+2 = m+1+1 by ring]
      exact le_of_not_gt hi
    rw [rankSum, rankSum, min_eq_right (bottom.trans (h.down i).le), min_eq_right bottom]
    push_cast
    linarith only [ih, mul_nonneg (sub_nonneg.mpr h.multiplier) (h.pos (i+1)).le]

private theorem interval_prefix (h : MonotonePartition B A u P C) (n m : ℕ) (hm : m ≤ 5) :
    rankSum 1 m ≤ A + ((m : ℚ)*(B-1)-1)*(∑ i ∈ range n, u (i+1)) + 6 * u n := by
  have s := sum_le_sum (s := range n) fun i _ => interval_step h i m
  rw [sum_range_sub', sum_add_distrib, ← mul_sum, h.start] at s
  have upper : rankSum (u n) m ≤ ((m : ℚ)+1) * u n := by
    clear s hm
    induction m with
    | zero => simp [rankSum]
    | succ m ih =>
      rw [rankSum]
      push_cast
      linarith [min_le_left (u n) (1 / ((m : ℚ)+2))]
  have z : (m : ℚ) ≤ 5 := by exact_mod_cast hm
  linarith only [s, h.budget n, upper, mul_le_mul_of_nonneg_right z (h.pos n).le]

/-- A finite dual certificate. Write t = (B-1) + sum of lower endpoints.
Use only ranks 1, 2, 3, 4 and 6. The term m*(B-1)*sum is at most m*t²/4. -/
private theorem five_tests {r t W : ℚ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr2 : 3*r^2 ≤ 4)
    (test : ∀ m : ℕ, m ≤ 5 → 1 + t + rankSum 1 m - m*t^2/4 ≤ W) :
    13/6 + r ≤ W := by
  have bound : r ≤ 7/6 := by nlinarith
  rcases le_total (4/3) t with big | small
  · have a := test 0 (by decide)
    norm_num [rankSum] at a
    linarith
  rcases le_total r t with high | low
  · have a := test 1 (by decide)
    norm_num [rankSum, min_def] at a
    linarith only [a, hr2, mul_nonneg (sub_nonneg.mpr high)
      (show 0 ≤ 4 - (t+r) by linarith)]
  rcases le_total 1 t with high | low'
  · have a := test 2 (by decide)
    norm_num [rankSum, min_def] at a
    linarith only [a, hr2, mul_nonneg (sub_nonneg.mpr low)
      (show 0 ≤ r+t-2 by linarith)]
  rcases le_total (1/2) t with high | low''
  · have a := test 3 (by decide)
    norm_num [rankSum, min_def] at a
    linarith only [a, bound, mul_nonneg (show 0 ≤ 3*t-1 by linarith) (sub_nonneg.mpr low')]
  · have a := test 5 (by decide)
    norm_num [rankSum, min_def] at a
    linarith only [a, bound, mul_nonneg ht (show 0 ≤ 4-5*t by linarith)]

/-- Every monotone partition with these per-item and rank charges costs at
least 13/6 + 2/√3, expressed by its rational lower cuts. -/
theorem monotone_partition_barrier (h : MonotonePartition B A u P C)
    {r : ℚ} (hr : 0 ≤ r) (hr2 : 3*r^2 ≤ 4) : 13/6 + r ≤ B + A := by
  by_contra! bad
  obtain ⟨n, hn⟩ := h.covers ((13/6 + r - (B + A))/6) (by linarith)
  let T := ∑ i ∈ range n, u (i+1)
  have pos : 0 ≤ T := sum_nonneg fun i _ => (h.pos (i+1)).le
  have cost : 13/6 + r ≤ B + A + 6*u n := by
    apply five_tests (t := B-1+T) (by linarith [h.multiplier]) hr hr2
    intro m hm
    have step := interval_prefix h n m hm
    change rankSum 1 m ≤ A + ((m : ℚ)*(B-1)-1)*T + 6*u n at step
    linarith only [step, mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg (B-1-T))]
  linarith

theorem monotone_partition_above_three (h : MonotonePartition B A u P C) :
    33213 / 10000 < B + A := by
  have h' := monotone_partition_barrier h (r := 11547/10000) (by norm_num) (by norm_num)
  linarith

private theorem rank_unit (m : ℕ) : rankSum 1 m ≤ (1/3+5/6) + (m : ℚ)*(1/3) := by
  induction m with
  | zero => norm_num [rankSum]
  | succ m ih =>
    cases m with
    | zero => norm_num [rankSum, min_def]
    | succ m =>
      rw [rankSum]
      have le := (min_le_right (1 : ℚ) (1 / (((m+1 : ℕ) : ℚ)+2))).trans
        (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) (by push_cast; linarith))
      push_cast at le ih ⊢
      linarith

private theorem rank_le_linear (a : ℚ) (m : ℕ) : rankSum a m ≤ ((m : ℚ)+1)*a := by
  induction m with
  | zero => simp [rankSum]
  | succ m ih =>
    rw [rankSum]
    push_cast
    linarith [min_le_left a (1 / ((m : ℚ)+2))]

/-- Realize the undiscounted method by clipping the head at a third.
Every positive rational rate lies in a class, however small it is. -/
theorem geometric_partition {q : ℚ} (hq : 0 < q) (hu : q < 1) :
    ∃ u P C, MonotonePartition (1 / q) ((1/3)/(1-q)+5/6) u P C := by
  let P := scale (1/3) q
  let u (i : ℕ) := if i = 0 then 1 else P i
  let C (i : ℕ) := P i + if i = 0 then 5/6 else 0
  have pos (i) : 0 < P i := by unfold P scale; positivity
  have step (i) : u (i+1) = P i * q := by simp [u, P, scale, pow_succ, mul_assoc]
  have one (i) : P i ≤ u i := by
    by_cases z : i = 0
    · subst i; norm_num [u, P, scale]
    · simp [u, z]
  refine ⟨u, P, C, (le_div_iff₀ hq).mpr (by linarith), by simp [u], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (pos i).trans_le (one i)
  · intro i
    rw [step]
    exact (mul_lt_of_lt_one_right (pos i) hu).trans_le (one i)
  · intro ε hε
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε hu
    refine ⟨i+1, ?_⟩
    rw [step]
    exact (mul_lt_of_lt_one_right (pos i) hu).trans_le
      ((mul_le_of_le_one_left (pow_nonneg hq.le i) (by norm_num : (1/3 : ℚ) ≤ 1)).trans hi.le)
  · intro i v hv _
    rw [step] at hv
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hq).mpr hv.le
  · intro i m _
    by_cases z : i = 0
    · subst i
      simpa [u, C, P, scale] using rank_unit m
    · simpa [C, u, z, add_mul, add_comm] using rank_le_linear (P i) m
  · intro n
    unfold C
    rw [sum_add_distrib]
    refine add_le_add (scale_sum (by norm_num) hq hu _) ?_
    rw [sum_ite_eq']
    split <;> norm_num

/-- A speed S pays for this interval method exactly on the rational upper
ray with endpoint 13/6 + 2/√3. Only the forward obstruction is method-specific.
The reverse direction also gives an actual single routing for each instance. -/
theorem monotone_partition_iff (S : ℚ) :
    (∃ B A u P C, MonotonePartition B A u P C ∧ B + A ≤ S) ↔
      13/6 < S ∧ 4/3 ≤ (S-13/6)^2 := by
  constructor
  · rintro ⟨B, A, u, P, C, h, bound⟩
    have high := (monotone_partition_above_three h).trans_le bound
    refine ⟨by linarith, ?_⟩
    let x := S - 13/6
    change 4/3 ≤ x^2
    by_contra! below
    have x0 : 0 ≤ x := by unfold x; linarith
    have x2 : x ≤ 7/6 := by nlinarith
    let r := x + (4-3*x^2)/12
    have right : x < r := by unfold r; linarith
    have left : 0 ≤ r := x0.trans right.le
    have small : 3*r^2 ≤ 4 := by
      have r2 : r+x ≤ 4 := by unfold r; linarith [sq_nonneg x]
      linarith only [mul_le_mul_of_nonneg_left r2 (sub_nonneg.mpr right.le),
        show r-x = (4-3*x^2)/12 by unfold r; ring]
    have impossible := (monotone_partition_barrier h left small).trans bound
    unfold x at right
    linarith
  · rintro ⟨hS, sq⟩
    let z := (S-13/6)/2
    have hz : 0 < z := by unfold z; linarith
    let q := 1/(1+z)
    have pos : 0 < q := by unfold q; positivity
    have lt : q < 1 := (div_lt_one (by positivity : 0 < 1+z)).mpr (by linarith)
    obtain ⟨u, P, C, plan⟩ := geometric_partition pos lt
    refine ⟨_, _, u, P, C, plan, ?_⟩
    have eq : 1/q + ((1/3)/(1-q)+5/6) = 13/6 + z + (1/3)/z := by
      unfold q
      rw [show 1-1/(1+z) = z/(1+z) by field_simp; ring]
      field_simp
      ring
    rw [eq]
    have part : (1/3)/z ≤ z := (div_le_iff₀ hz).mpr (by unfold z; nlinarith)
    linarith [show S = 13/6 + 2*z by unfold z; ring]

theorem monotone_partition_routes {S : ℚ}
    (h : ∃ B A u P C, MonotonePartition B A u P C ∧ B + A ≤ S) :
    RearrangeablyNonblocking S := by
  obtain ⟨lo, sq⟩ := (monotone_partition_iff S).mp h
  apply symmetric_of_profile
  intro k n _ hn
  exact harmonic_ray (fun _ => by omega) (fun _ => le_rfl) lo sq

end Intervals

section JointBudget

/-- In interval (u(i+1), u(i)], k extra hits cost strictly more than
k * u(i+1) in the mass bound. The local ranks of k+1 hits fit only when
(k+1) * u(i+1) < 1. A proof using only these two tests must bound every
vector passing both. This predicate speaks only about such vectors. -/
def CountRankEnvelope (u : ℕ → ℚ) (S : ℚ) : Prop :=
  ∀ n (k : ℕ → ℕ), (∀ i < n, u (i+1) < 1 / ((k i : ℚ)+1)) →
    (∑ i ∈ range n, (k i : ℚ)*u (i+1)) < 1 →
    (∑ i ∈ range n, rankSum (u i) (k i)) ≤ S

/-- Here the price limit is imposed on *whole* multisets, allowing any
trade between classes. Counts k fit on a port for some rates in the open-left
intervals precisely when their lower endpoints cost strictly less than one. -/
def PortBudget (u P : ℕ → ℚ) (B : ℚ) : Prop :=
  ∀ n (k : ℕ → ℕ), (∑ i ∈ range n, (k i : ℚ)*u (i+1)) < 1 →
    (∑ i ∈ range n, (k i : ℚ)*P i) ≤ B

theorem joint_charges_suffice {u P C : ℕ → ℚ} {B A : ℚ} (port : PortBudget u P B)
    (ranks : ∀ i (m : ℕ), u (i+1) < 1 / ((m : ℚ)+1) →
      rankSum (u i) m ≤ C i + (m : ℚ)*P i)
    (budget : ∀ n, ∑ i ∈ range n, C i ≤ A) : CountRankEnvelope u (B+A) := by
  intro n k fit low
  have h := sum_le_sum (s := range n) fun i hi => ranks _ _ (fit i (mem_range.mp hi))
  rw [sum_add_distrib] at h
  exact h.trans ((add_le_add (budget n) (port n k low)).trans_eq (add_comm A B))

theorem monotone_joint {u P C : ℕ → ℚ} {B A : ℚ}
    (h : MonotonePartition B A u P C) : PortBudget u P B ∧ CountRankEnvelope u (B+A) := by
  have charge : PortBudget u P B := by
    intro n k low
    have step := sum_le_sum (s := range n) fun i _ => mul_le_mul_of_nonneg_left
      (interval_price h i) (Nat.cast_nonneg (α := ℚ) (k i))
    simp_rw [← mul_assoc, mul_comm _ B, mul_assoc] at step
    rw [← mul_sum] at step
    exact step.trans (mul_le_of_le_one_right (by linarith [h.multiplier]) low.le)
  exact ⟨charge, joint_charges_suffice charge h.ranks h.budget⟩

/-- Use as many of the first m extras as the lower endpoint permits.
The difference after paying the extras is a telescoping expression. -/
private theorem fit_extras {a b : ℚ} (down : b ≤ a) (top : b < 1) (m : ℕ) :
    ∃ j : ℕ, j ≤ m ∧ b < 1/((j : ℚ)+1) ∧
      rankSum a j - (j : ℚ)*b = b + (rankSum a m - rankSum b m) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simpa, by simp [rankSum]⟩
  | succ m ih =>
    by_cases hi : b < 1/(((m+1 : ℕ) : ℚ)+1)
    · refine ⟨_, le_rfl, hi, ?_⟩
      rw [rank_linear _ hi.le]
      ring
    obtain ⟨j, le, fit, eq⟩ := ih
    have lo : 1/((m : ℚ)+2) ≤ b := by
      push_cast at hi
      rw [show (m : ℚ)+2 = m+1+1 by ring]
      exact le_of_not_gt hi
    refine ⟨j, by omega, fit, ?_⟩
    rw [rankSum, rankSum, min_eq_right (lo.trans down), min_eq_right lo]
    linarith

private theorem fill_remaining {a b r : ℚ} (down : b ≤ a) (top : b < 1) (pos : 0 < b)
    (room : 0 < r) (cap : r ≤ 1) :
    ∃ j : ℕ, b < 1/((j : ℚ)+1) ∧ (j : ℚ)*b < r ∧ r - 2*b ≤ rankSum a j := by
  obtain ⟨d, hd⟩ := exists_nat_gt (r/b)
  have ex : ∃ i : ℕ, r ≤ (i : ℚ)*b := ⟨d, ((div_lt_iff₀ pos).mp hd).le⟩
  let j := Nat.find ex - 2
  have near : r ≤ ((j : ℚ)+2)*b := by
    have le : (Nat.find ex : ℚ) ≤ j + (2 : ℚ) := by
      exact_mod_cast (show Nat.find ex ≤ j+2 by unfold j; omega)
    exact (Nat.find_spec ex).trans (mul_le_mul_of_nonneg_right le pos.le)
  have fit : b < 1/((j : ℚ)+1) ∧ (j : ℚ)*b < r := by
    by_cases small : Nat.find ex < 2
    · have zero : j = 0 := by unfold j; omega
      simpa [zero] using And.intro top room
    have lo : ((j : ℚ)+1)*b < r := by
      have lt := lt_of_not_ge (Nat.find_min ex (m := j+1) (by unfold j; omega))
      simpa using lt
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith), by linarith⟩
  refine ⟨_, fit.1, fit.2, ?_⟩
  have mono (i : ℕ) : rankSum b i ≤ rankSum a i := by
    induction i with
    | zero => exact down
    | succ i ih =>
      rw [rankSum, rankSum]
      exact add_le_add ih (min_le_min down le_rfl)
  have le := mono j
  rw [rank_linear j fit.1.le] at le
  linarith

variable {u : ℕ → ℚ} {S : ℚ}

private theorem endpoint_test (h : CountRankEnvelope u S)
    (pos : ∀ i, 0 < u i) (start : u 0 = 1) (down : ∀ i, u (i+1) < u i)
    (n m l : ℕ) (hl : l ≤ 4)
    (fit : (m : ℚ)*u 1 + l*(∑ i ∈ range n, u (i+2)) < 1) :
    1 + (u 1 + ∑ i ∈ range n, u (i+2)) + rankSum 1 m +
      (rankSum (u 1) l - rankSum (u 1) m) ≤ S + 7*u (n+1) := by
  let target (i : ℕ) := if i = 0 then m else l
  have top (i : ℕ) : u i ≤ 1 := by
    induction i with
    | zero => exact start.le
    | succ i ih => exact (down i).le.trans ih
  choose k le size eq using fun i => fit_extras (down i).le
    ((down i).trans_le (top i)) (target i)
  let D := ∑ i ∈ range (n+1), (k i : ℚ) * u (i+1)
  have small : D < 1 := by
    have z := sum_le_sum (s := range (n+1)) fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr (le i)) (pos (i+1)).le
    apply lt_of_le_of_lt z
    rw [sum_range_succ', add_comm]
    simp only [target, Nat.succ_ne_zero, ↓reduceIte, ← mul_sum]
    exact fit
  have step := sum_congr (s₁ := range (n+1)) rfl (fun i _ => eq i)
  rw [sum_sub_distrib, sum_add_distrib, sum_range_succ' (f := fun i => u (i+1)), sum_range_succ'
    (f := fun i => rankSum (u i) (target i) - rankSum (u (i+1)) (target i))] at step
  simp only [target, Nat.succ_ne_zero, ↓reduceIte, start] at step
  rw [sum_range_sub' (fun i => rankSum (u (i+1)) l)] at step
  obtain ⟨j, sj, cj, rj⟩ := fill_remaining (down (n+1)).le
    ((down (n+1)).trans_le (top _)) (pos _) (sub_pos.mpr small)
    (sub_le_self _ (show 0 ≤ D from sum_nonneg fun i _ => mul_nonneg (by positivity) (pos _).le))
  let w (i) := if i = n+1 then j else k i
  have price : ∑ i ∈ range (n+2), (w i : ℚ)*u (i+1) < 1 := by
    rw [sum_range_succ, sum_congr (s₂ := range (n+1)) (g := fun i => (k i : ℚ)*u (i+1))
      rfl (fun i hi => by simp only [w, (mem_range.mp hi).ne, ↓reduceIte])]
    simp only [w, ↓reduceIte]
    exact (lt_sub_iff_add_lt'.mp cj)
  have valid (i : ℕ) : u (i+1) < 1 / ((w i : ℚ)+1) := by
    unfold w
    split
    · subst i
      exact sj
    · exact size i
  have bound := h _ w (fun i _ => valid i) price
  rw [sum_range_succ, sum_congr (s₂ := range (n+1)) (g := fun i => rankSum (u i) (k i))
    rfl (fun i hi => by simp only [w, (mem_range.mp hi).ne, ↓reduceIte])] at bound
  simp only [w, ↓reduceIte] at bound
  have last : rankSum (u (n+1)) l ≤ 5*u (n+1) :=
    (rank_le_linear _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show l+1 ≤ 5 by omega)) (pos _).le)
  unfold D at rj
  linarith only [step, bound, rj, last, down (n+1)]

set_option maxHeartbeats 900000 in
/-- T is the sum of the positive lower endpoints in a prefix, y its first one.
The first interval and the rest receive different numbers of extra hits.
The smallest lower estimate in these cases is 115/36. -/
private theorem head_tail_tests {T y W : ℚ} (hy : 0 < y) (ht : y ≤ T)
    (pay : ∀ m l : ℕ, l ≤ 4 → (m : ℚ)*y + l*(T-y) < 1 →
      1 + T + rankSum 1 m + (rankSum y l - rankSum y m) ≤ W) : 115/36 ≤ W := by
  have same (m : ℕ) (hm : m ≤ 4) (room : (m : ℚ)*T < 1) :
      1 + T + rankSum 1 m ≤ W := by
    simpa using pay m m hm (by linarith)
  by_cases a : T < 1/4
  · have e := same 4 (by decide) (by push_cast; linarith)
    norm_num [rankSum, min_def] at e
    linarith
  by_cases b : T < 1/3
  · have e := same 3 (by decide) (by push_cast; linarith)
    norm_num [rankSum, min_def] at e
    linarith
  by_cases c : T < 13/36
  · by_cases d : y < 1/8
    · have e := pay 3 2 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at e
      split_ifs at e <;> linarith
    · have e := pay 2 3 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at e
      split_ifs at e <;> linarith
  by_cases d : T < 1/2
  · have e := same 2 (by decide) (by push_cast; linarith)
    norm_num [rankSum, min_def] at e
    linarith
  by_cases e : T < 5/9
  · by_cases f : y ≤ 7/36
    · have z := pay 3 1 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
    · have z := pay 1 2 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
  by_cases f : T < 23/36
  · by_cases g : y ≤ T - 13/36
    · have z := pay 2 1 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
    · have z := pay 1 2 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
  by_cases g : T < 25/36
  · by_cases i : 2*y < 43/36 - T
    · have z := pay 2 1 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
    · have z := pay 0 2 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
  by_cases i : T < 1
  · have z := same 1 (by decide) (by push_cast; linarith)
    norm_num [rankSum, min_def] at z
    linarith
  by_cases j : T < 43/36
  · by_cases small : y ≤ 1/4
    · have z := pay 1 0 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
    · have z := pay 0 1 (by decide) (by push_cast; linarith)
      norm_num [rankSum, min_def] at z
      split_ifs at z <;> linarith
  have z := same 0 (by decide) (by norm_num)
  norm_num [rankSum] at z
  linarith

/-- Even without prices, a bound based on the separate ceiling and harmonic
rank tests in each interval must pay at least 115/36. The two tests are a
relaxation. No claim of simultaneous realizability as network loads is used. -/
theorem count_rank_barrier (h : CountRankEnvelope u S) (start : u 0 = 1)
    (pos : ∀ i, 0 < u i) (down : ∀ i, u (i+1) < u i)
    (covers : ∀ ε : ℚ, 0 < ε → ∃ i, u i < ε) : 115/36 ≤ S := by
  by_contra! bad
  obtain ⟨n, small⟩ := covers ((115/36-S)/7) (by linarith)
  let T := u 1 + ∑ i ∈ range n, u (i+2)
  have top : u 1 ≤ T := le_add_of_nonneg_right (sum_nonneg fun i _ => (pos (i+2)).le)
  have bound : 115/36 ≤ S + 7*u (n+1) := by
    apply head_tail_tests (pos 1) top
    intro m l hl cost
    apply endpoint_test h pos start down n m l hl
    simpa [T] using cost
  linarith [down n]

/-- Full-port price constraints suffice for the obstruction, even if individual
prices need not be bounded by a common multiplier times each rate. -/
theorem joint_port_barrier {P C : ℕ → ℚ} {A B : ℚ} (start : u 0 = 1)
    (pos : ∀ i, 0 < u i) (down : ∀ i, u (i+1) < u i)
    (covers : ∀ ε : ℚ, 0 < ε → ∃ i, u i < ε) (port : PortBudget u P B)
    (ranks : ∀ i (m : ℕ), u (i+1) < 1 / ((m : ℚ)+1) →
      rankSum (u i) m ≤ C i + (m : ℚ)*P i)
    (budget : ∀ n, ∑ i ∈ range n, C i ≤ A) : 115/36 ≤ B + A :=
  count_rank_barrier (joint_charges_suffice port ranks budget) start pos down covers

theorem envelope_nonempty :
    ∃ u P C B A, MonotonePartition B A u P C ∧ PortBudget u P B ∧
      CountRankEnvelope u (B+A) ∧ 115/36 ≤ B+A ∧ B+A ≤ 10/3 := by
  obtain ⟨u, P, C, h⟩ := geometric_partition (q := 2/3) (by norm_num) (by norm_num)
  exact ⟨u, P, C, _, _, h, (monotone_joint h).1, (monotone_joint h).2, by norm_num, by norm_num⟩

private theorem interval_load {d : ℕ} {a : ℚ} {v : Fin d → ℚ} (ha : 0 < a)
    (s : Finset (Fin d)) (top : ∀ e ∈ s, v e ≤ a)
    (rank : ∀ i : ℕ, #(s.filter fun e => 1 / ((i : ℚ) + 1) < v e) ≤ i) :
    s.sum v ≤ rankSum a (#s - 1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases tiny : #s ≤ 1
    · rw [Nat.sub_eq_zero_of_le tiny, rankSum]
      have b := sum_le_card_nsmul s v a top
      rw [nsmul_eq_mul] at b
      exact b.trans (mul_le_of_le_one_left ha.le (by exact_mod_cast tiny))
    obtain ⟨e, he, least⟩ := exists_min_image s v (card_pos.mp (by omega))
    let i := #s - 1
    have lo : v e ≤ 1 / ((i : ℚ)+1) := by
      by_contra! gt
      have over := rank i
      rw [filter_true_of_mem (fun f hf => gt.trans_le (least f hf))] at over
      unfold i at over
      omega
    have smaller := ih (s.erase e) (erase_ssubset he)
      (fun f hf => top f (mem_of_mem_erase hf))
      (fun j => (card_le_card (filter_subset_filter _ (erase_subset e s))).trans (rank j))
    rw [card_erase_of_mem he] at smaller
    rw [← sum_erase_add _ _ he, show #s-1 = (#s-1-1)+1 by omega, rankSum]
    apply add_le_add smaller
    apply le_min (top e he)
    have eq : ((#s - 1 - 1 : ℕ) : ℚ) + 2 = (i : ℚ) + 1 := by
      exact_mod_cast (show #s - 1 - 1 + 2 = i + 1 by unfold i; omega)
    rwa [eq]

private theorem envelope_load {k d N : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
    {x : Fin d → Fin N} {w : Fin d → ℕ} {v : Fin d → ℚ} (h : CountRankEnvelope u S)
    (pos : ∀ i, 0 < u i) (start : u 0 = 1) (down : ∀ i, u (i+1) < u i)
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (lab : ∀ e, u (w e+1) < v e ∧ v e ≤ u (w e))
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (ok : Ranked n x w v r) (l : Fin k) (a : ℕ) (p : List ℕ) :
    (link n x r l a p).sum v ≤ S := by
  let U := prefixProduct n (l.val+1)
  let M := prefixProduct m (l.val+1)
  let t (i : ℕ) := (link n x r l a p).filter fun e => w e = i
  let b (i : ℕ) := #(t i) - 1
  let z := univ.sup w + 1
  have rangeW (e) : w e ∈ range z := mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := w) (mem_univ e)))
  have rank (i j : ℕ) : #((t i).filter fun e => 1 / ((j : ℚ)+1) < v e) ≤ j :=
    ok.2 l a p i _ j (by positivity)
      (port_rank (fun e => (pos _).trans (lab e).1) valid w i (by positivity)
        (by field_simp; exact le_rfl))
  have fit (i : ℕ) (_ : i < z) : u (i+1) < 1 / ((b i : ℚ)+1) := by
    have top (j) : u j ≤ 1 := by
      induction j with
      | zero => exact start.le
      | succ j ih => exact (down j).le.trans ih
    by_cases empty : #(t i) = 0
    · simpa [b, empty] using (down i).trans_le (top i)
    by_contra! large
    have bad := rank i (b i)
    rw [filter_true_of_mem (fun e he => large.trans_lt
      (by rw [← (mem_filter.mp he).2]; exact (lab e).1))] at bad
    unfold b at bad
    omega
  have mp (j) := (hn j).trans (hm j)
  have mpos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos mp (l.val+1)
  have small : ∑ i ∈ range z, (b i : ℚ)*u (i+1) < 1 := by
    have count (i : ℕ) : (M : ℚ) * ((b i : ℚ)*u (i+1)) ≤
        (cell x w U a i).sum (fun e => u (w e+1)) := by
      have q : (b i : ℚ) * (M : ℚ) ≤ #(cell x w U a i) := by
        exact_mod_cast (ok.1.shift mp l a p i 1 (by decide)).trans (Nat.sub_le _ _)
      rw [← mul_assoc, mul_comm (M : ℚ)]
      apply (mul_le_mul_of_nonneg_right q (pos (i+1)).le).trans
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun e he => by rw [(mem_filter.mp he).2]
    have sum := sum_le_sum (s := range z) fun i _ => count i
    unfold cell at sum
    rw [← mul_sum, sum_fiberwise_of_maps_to (fun e _ => rangeW e) (fun e => u (w e+1))] at sum
    apply lt_of_mul_lt_mul_left _ mpos.le
    rw [mul_one]
    apply lt_of_le_of_lt sum
    by_cases ne : (portBlock x U a).Nonempty
    · have mass : (portBlock x U a).sum v ≤ (U : ℚ) :=
        block_mass x v valid U a (prefixProduct_pos hn _)
      have big : (U : ℚ) ≤ M := by exact_mod_cast prefix_mono hm (l.val+1)
      exact (sum_lt_sum_of_nonempty ne (fun e _ => (lab e).1)).trans_le (mass.trans big)
    · simpa [not_nonempty_iff_eq_empty.mp ne] using mpos
  apply le_trans _ (h z b fit small)
  rw [← sum_fiberwise_of_maps_to (fun e _ => rangeW e) v]
  apply sum_le_sum
  intro i _
  apply interval_load (pos i) _ _ (rank i)
  intro e he
  rw [← (mem_filter.mp he).2]
  exact (lab e).2

/-- Soundness for the same unsplit routing on both sides, at all depths.
The estimate is sufficient. Its converse for networks is not assumed. -/
theorem envelope_profile {k inner : ℕ} {n m : Fin k → ℕ} (h : CountRankEnvelope u S)
    (start : u 0 = 1) (pos : ∀ i, 0 < u i) (down : ∀ i, u (i+1) < u i)
    (covers : ∀ ε : ℚ, 0 < ε → ∃ i, u i < ε)
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) : ProfileNonblocking n m inner 1 S := by
  intro d x y v hv valid
  have getLabel (e : Fin d) : ∃ i, u (i+1) < v e ∧ v e ≤ u i := by
    have ex := covers _ (hv e).1
    have lo := Nat.find_spec ex
    have ne : Nat.find ex ≠ 0 := by
      intro z
      rw [z, start] at lo
      exact (not_lt_of_ge (hv e).2) lo
    refine ⟨Nat.find ex - 1, ?_, le_of_not_gt (Nat.find_min ex (by omega))⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]
  choose w lab using getLabel
  obtain ⟨r, hx, hy⟩ := route_ranked hn hm x y w (fun e => (hv e).1)
  exact ⟨r, fun l a p => ⟨envelope_load h pos start down hn hm lab valid.1 hx l a p,
    envelope_load h pos start down hn hm lab valid.2 hy l a p⟩⟩

theorem envelope_symmetric (h : CountRankEnvelope u S) (start : u 0 = 1)
    (pos : ∀ i, 0 < u i) (down : ∀ i, u (i+1) < u i)
    (covers : ∀ ε : ℚ, 0 < ε → ∃ i, u i < ε) :
    RearrangeablyNonblocking S ∧ 115/36 ≤ S := by
  refine ⟨symmetric_of_profile ?_, count_rank_barrier h start pos down covers⟩
  intro k n _ hn
  exact envelope_profile h start pos down covers (fun _ => by omega) (fun _ => le_rfl)

end JointBudget

end Frontier.Formal
