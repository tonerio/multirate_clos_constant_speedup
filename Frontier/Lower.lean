/-
Copyright 2026 tonerio. Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import MultirateClos.Model
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Strict nonblocking in a symmetric three-stage multirate Clos network

`Strict.strict_iff` gives the exact threshold at each radix and
`Strict.uniform_iff` the exact common threshold. `Strict.Witness.to_baseline`
embeds the physical obstruction in the k = 1 predicates of MultirateClos.Model.
These results quantify over installed routings and impose no policy.

The final section separately analyzes a fixed sequence for a particular
reuse rule, including its deterministic maximum-index variant `unique`.
-/

@[expose] public section
namespace Frontier.Lower

variable {n B d w k : ℕ}

/-! ## Strict nonblocking without any policy condition

A cell R a p b q c represents traffic already routed from port (a,p) to
port (b,q) through middle c. A positive cell can itself be one call. A zero
cell is absent. Parallel calls on the same triple may equivalently be added.
The two marginals are the actual port-by-middle loads of the outer modules.
-/
namespace Strict
open Finset

abbrev Panel (n : ℕ) := Fin n → Fin n → ℚ
abbrev Installed (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Fin n → ℚ

def input (R : Installed n) (a : Fin n) : Panel n :=
  fun p c => ∑ b, ∑ q, R a p b q c

def output (R : Installed n) (b : Fin n) : Panel n :=
  fun q c => ∑ a, ∑ p, R a p b q c

def port (x : Panel n) (p : Fin n) := ∑ c, x p c
def link (x : Panel n) (c : Fin n) := ∑ p, x p c

def Within (x : Panel n) (S : ℚ) : Prop :=
  (∀ p, port x p ≤ 1) ∧ ∀ c, link x c ≤ S

def Legal (R : Installed n) (S : ℚ) : Prop :=
  (∀ a p b q c, 0 ≤ R a p b q c) ∧
  (∀ a, Within (input R a) S) ∧ ∀ b, Within (output R b) S

/-- Every preinstalled routing must extend on a single common middle. -/
def Nonblocking (n : ℕ) (S : ℚ) : Prop :=
  ∀ R : Installed n, Legal R S → ∀ (a p b q : Fin n) (w : ℚ), 0 < w → w ≤ 1 →
    port (input R a) p + w ≤ 1 → port (output R b) q + w ≤ 1 →
    ∃ c, link (input R a) c + w ≤ S ∧ link (output R b) c + w ≤ S

/-- Explicit existential failure at a unit arrival. -/
def Witness (n : ℕ) (S : ℚ) : Prop :=
  ∃ (R : Installed n) (a p b q : Fin n), Legal R S ∧
    port (input R a) p = 0 ∧ port (output R b) q = 0 ∧
    ∀ c, S < link (input R a) c + 1 ∨ S < link (output R b) c + 1

theorem Witness.refutes {S : ℚ} (h : Witness n S) : ¬ Nonblocking n S := by
  obtain ⟨R,a,p,b,q,ok,hp,hq,block⟩ := h
  intro nb
  obtain ⟨c,x,y⟩ := nb R ok a p b q 1 zero_lt_one le_rfl (by simp [hp]) (by simp [hq])
  exact (block c).elim (not_lt.mpr x) (not_lt.mpr y)

/-- Only matching module and port indices carry traffic. The witness uses two pairs. -/
def diagonal (f : Fin n → Panel n) : Installed n :=
  fun a p b q c => if a = b then (if p = q then f a p c else 0) else 0

theorem diagonal_input (f : Fin n → Panel n) (a : Fin n) :
    input (diagonal f) a = f a := by
  funext p c
  simp [input, diagonal]

theorem diagonal_output (f : Fin n → Panel n) (b : Fin n) :
    output (diagonal f) b = f b := by
  funext q c
  simp [output, diagonal]

theorem diagonal_legal {S : ℚ} {f : Fin n → Panel n}
    (nonneg : ∀ a p c, 0 ≤ f a p c) (ok : ∀ a, Within (f a) S) :
    Legal (diagonal f) S := by
  refine ⟨?_,by simpa only [diagonal_input] using ok,by simpa only [diagonal_output] using ok⟩
  intro a p b q c
  unfold diagonal
  split_ifs <;> first | exact nonneg a p c | exact le_rfl

def half (n : ℕ) := (n+1)/2
def threshold (n : ℕ) : ℚ := 1 + ((n:ℚ)-1)/(half n : ℚ)

/-- Reserve p. The other n-1 ports send t/(n-1) to every middle in A. -/
def fan (p : Fin n) (A : Finset (Fin n)) (t : ℚ) : Panel n :=
  fun q c => if q ≠ p then (if c ∈ A then t/((n:ℚ)-1) else 0) else 0

theorem fan_port (p q : Fin n) (A : Finset (Fin n)) (t : ℚ) :
    port (fan p A t) q = if q ≠ p then (A.card:ℚ) * (t / ((n:ℚ)-1)) else 0 := by
  by_cases e : q ≠ p
  · simp only [port, fan, ite_eq_left e]
    rw [← sum_filter]
    simp
  simp [port, fan, e]

theorem fan_link (hn : 2 ≤ n) (p c : Fin n) (A : Finset (Fin n)) (t : ℚ) :
    link (fan p A t) c = if c ∈ A then t else 0 := by
  have nn : (2 : ℚ) ≤ n := by exact_mod_cast hn
  by_cases e : c ∈ A
  · simp only [link, fan, ite_eq_left e]
    rw [← sum_filter, filter_ne', sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact mul_div_cancel₀ t (by linarith)
  simp [link, fan, e]

theorem strict_witness (hn : 2 ≤ n) {S : ℚ} (hS : 0 ≤ S) (low : S < threshold n) :
    Witness n S := by
  have nn : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℚ)-1 := by linarith
  have hq : 0 < (half n : ℚ) := by
    exact_mod_cast (show 0 < half n by unfold half; omega)
  let t := min S (((n:ℚ)-1)/(half n : ℚ))
  have ht : 0 ≤ t := le_min hS (div_nonneg hn'.le hq.le)
  have cap : t ≤ S := min_le_left _ _
  have blocks : S < t + 1 := by
    unfold threshold at low
    unfold t
    rcases min_choice S (((n:ℚ)-1)/(half n : ℚ)) with eq | eq <;> rw [eq] <;> linarith
  have small : (half n : ℚ) * t ≤ (n:ℚ)-1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp (min_le_right _ _)
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := half n) (by
      rw [card_univ, Fintype.card_fin]; unfold half; omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have different : b ≠ a := by simp [a,b]
  let colors : Fin n → Finset (Fin n) :=
    fun v => if v = a then A else if v = b then Aᶜ else ∅
  have few (v : Fin n) : (colors v).card ≤ half n := by
    unfold colors
    split_ifs
    · exact ha.le
    · rw [card_compl, Fintype.card_fin, ha]
      unfold half
      omega
    · simp
  let f := fun v => fan a (colors v) t
  have ok : Legal (diagonal f) S := by
    apply diagonal_legal
    · intro v p c
      unfold f fan
      split_ifs <;> first | exact div_nonneg ht hn'.le | exact le_rfl
    intro v
    constructor
    · intro p
      rw [show f v = fan a (colors v) t from rfl, fan_port]
      split
      · rw [← mul_div_assoc, div_le_iff₀ hn', one_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast few v) ht).trans small
      exact zero_le_one
    intro c
    rw [show f v = fan a (colors v) t from rfl, fan_link hn]
    split <;> assumption
  refine ⟨diagonal f,a,a,b,a,ok,?_,?_,?_⟩
  · simp [diagonal_input, f, fan_port]
  · simp [diagonal_output, f, fan_port]
  intro c
  by_cases e : c ∈ A
  · left
    simpa [diagonal_input, f, fan_link hn, colors, e] using blocks
  · right
    simpa [diagonal_output, f, fan_link hn, colors, different, e] using blocks

/-- At n=8 and S=5/2 there are 56 old rate-1/4 calls.
The next unit needs capacity 11/4 under every possible choice. -/
theorem eight_witness {S : ℚ} (hS : 0 ≤ S) (low : S < 11/4) : Witness 8 S :=
  strict_witness (by decide) hS (by norm_num [threshold,half]; exact low)

theorem strict_eleven_fourths {S : ℚ} (hS : 0 ≤ S) (h : Nonblocking 8 S) : 11/4 ≤ S :=
  le_of_not_gt fun low => (eight_witness hS low).refutes h

end Strict

namespace Strict
open Finset

/-- Exact extension calculation including partially occupied external ports. -/
private theorem few_blocked {S w : ℚ} (hn : 2 ≤ n) (hs : threshold n ≤ S) (hw : w ≤ 1)
    {x : Panel n} (hx : Within x S) (nonneg : ∀ p c, 0 ≤ x p c)
    {p : Fin n} (room : port x p + w ≤ 1)
    (A : Finset (Fin n)) (bad : ∀ c ∈ A, S < link x c + w) :
    A.card < half n := by
  have nn : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hq : (1 : ℚ) ≤ half n := by
    exact_mod_cast (show 1 ≤ half n by unfold half; omega)
  have qp : (0 : ℚ) < half n := by linarith
  have bound : (n:ℚ)-w ≤ (half n : ℚ)*(S-w) := by
    unfold threshold at hs
    have h := (div_le_iff₀ qp).mp (show ((n:ℚ)-1)/(half n : ℚ) ≤ S - 1 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hw)]
  have total : (∑ c, link x c) ≤ (n:ℚ)-w := by
    unfold link
    rw [sum_comm]
    change (∑ i, port x i) ≤ _
    have other := sum_le_card_nsmul (univ.erase p) (port x) 1 (fun i _ => hx.1 i)
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at other
    rw [← sum_erase_add _ _ (mem_univ p)]
    linarith
  by_contra! h
  have ne : A.Nonempty := card_pos.mp (by unfold half at h; omega)
  have large : (A.card:ℚ)*(S-w) < ∑ c ∈ A, link x c := by
    have e := sum_lt_sum_of_nonempty (f := fun _ => S-w) (g := link x) ne
      (fun i hi => by linarith [bad i hi])
    simpa [mul_sub] using e
  have pos : 0 ≤ S - w := by
    have z := div_nonneg (show (0:ℚ) ≤ (n:ℚ)-1 by linarith) qp.le
    unfold threshold at hs
    linarith
  have le : (half n:ℚ)*(S-w) ≤ (A.card:ℚ)*(S-w) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos
  have sub : (∑ c ∈ A, link x c) ≤ ∑ c, link x c :=
    sum_le_univ_sum_of_nonneg (fun c => sum_nonneg fun p _ => nonneg p c)
  linarith

theorem strict_upper (hn : 2 ≤ n) {S : ℚ} (hs : threshold n ≤ S) : Nonblocking n S := by
  rintro R ⟨hR,hx,hy⟩ a p b q w _ hw hp hq
  let A := univ.filter fun c => S < link (input R a) c + w
  have small := few_blocked hn hs hw (hx a)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hR _ _ _ _ _)
    hp A (fun _ h => (mem_filter.mp h).2)
  by_contra none
  have bad (c : Fin n) (hc : c ∈ Aᶜ) : S < link (output R b) c + w := by
    have yes : link (input R a) c + w ≤ S := by simpa [A] using hc
    exact lt_of_not_ge (fun e => none ⟨c,yes,e⟩)
  have other := few_blocked hn hs hw (hy b)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hR _ _ _ _ _)
    hq Aᶜ bad
  rw [card_compl, Fintype.card_fin] at other
  unfold half at small other
  omega

theorem strict_iff (hn : 2 ≤ n) {S : ℚ} (hS : 0 ≤ S) :
    Nonblocking n S ↔ threshold n ≤ S :=
  ⟨fun h => le_of_not_gt fun low => (strict_witness hn hS low).refutes h, strict_upper hn⟩

theorem even_threshold {m : ℕ} (hm : 0 < m) :
    threshold (2*m) = 3 - 1/(m:ℚ) := by
  have e : half (2*m) = m := by unfold half; omega
  have hp : 0 < (m:ℚ) := by exact_mod_cast hm
  unfold threshold
  rw [e, Nat.cast_mul, Nat.cast_ofNat, sub_div, mul_div_cancel_right₀ _ hp.ne']
  linarith

/-- For any sub-three speedup there is an even radix with an actual blocker. -/
theorem even_obstruction {S : ℚ} (hS : 0 ≤ S) (hs : S < 3) :
    ∃ m : ℕ, 1 ≤ m ∧ Witness (2*m) S := by
  have pos : 0 < 3 - S := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (3-S))
  have mp : 0 < (m:ℚ) := (div_pos zero_lt_one pos).trans hm
  have mn : 0 < m := by exact_mod_cast mp
  refine ⟨m,mn,strict_witness (by omega) hS ?_⟩
  rw [even_threshold mn]
  have h := (div_lt_iff₀ pos).mp hm
  have r : 1 / (m:ℚ) < 3-S := (div_lt_iff₀ mp).mpr (by linarith)
  linarith

theorem uniform_lower (S : ℚ) (hS : 0 ≤ S)
    (h : ∀ n : ℕ, 2 ≤ n → Nonblocking n S) : 3 ≤ S := by
  by_contra! low
  obtain ⟨m,hm,w⟩ := even_obstruction hS low
  exact w.refutes (h (2*m) (by omega))

theorem uniform_iff {S : ℚ} (hS : 0 ≤ S) :
    (∀ n : ℕ, 2 ≤ n → Nonblocking n S) ↔ 3 ≤ S := by
  refine ⟨uniform_lower S hS,fun hs n hn => strict_upper hn ?_⟩
  have qpos : 0 < (half n : ℚ) := by
    exact_mod_cast (show 0 < half n by unfold half; omega)
  have hq : (n:ℚ) ≤ 2 * (half n:ℚ) := by
    exact_mod_cast (show n ≤ 2 * half n by unfold half; omega)
  have hh : ((n:ℚ)-1)/(half n:ℚ) ≤ 2 := (div_le_iff₀ qpos).mpr (by linarith)
  unfold threshold
  linarith

end Strict

/-! ## Embedding the installed state in the baseline at k = 1

Enumerate just the positive cells. This preserves both external sums and all
link sums. It also retains the *chosen* middle of every installed request.
-/
namespace Strict
open Finset MultirateClos
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n × Fin n × Fin n

def amount (R : Installed n) (z : Cell n) := R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

abbrev Live (R : Installed n) := {z : Cell n // 0 < amount R z}
abbrev Index (R : Installed n) := Fin (Fintype.card (Live R))

def entry (R : Installed n) (i : Index R) : Cell n :=
  ((Fintype.equivFin (Live R)).symm i).val

def addr (n : ℕ) : Fin n × Fin n ≃ Fin (n^(1+1)) :=
  finProdFinEquiv.trans (finCongr (by simp [pow_two]))

def src (R : Installed n) (i : Index R) := addr n ((entry R i).1,(entry R i).2.1)
def dst (R : Installed n) (i : Index R) := addr n ((entry R i).2.2.1,(entry R i).2.2.2.1)
def rate (R : Installed n) (i : Index R) := amount R (entry R i)
def path (R : Installed n) (i : Index R) (_ : Fin 1) := (entry R i).2.2.2.2

variable {R : Installed n} {S : ℚ}

private theorem all_cells (h : Legal R S) (P : Cell n → Prop) [DecidablePred P] :
    (∑ i : Index R, if P (entry R i) then rate R i else 0) =
    ∑ a, ∑ p, ∑ b, ∑ q, ∑ c, if P (a,p,b,q,c) then R a p b q c else 0 := by
  let f : Cell n → ℚ := fun z => if P z then amount R z else 0
  change (∑ i, f (((Fintype.equivFin (Live R)).symm i).val)) = _
  rw [(Fintype.equivFin (Live R)).symm.sum_comp (fun x => f x.val)]
  have empty : (∑ z : {z : Cell n // ¬ 0 < amount R z}, f z.val) = 0 := by
    apply sum_eq_zero
    rintro ⟨z,hz⟩ _
    have nn : 0 ≤ amount R z := h.1 _ _ _ _ _
    have e := le_antisymm (le_of_not_gt hz) nn
    simp [f,e]
  have decomp := Fintype.sum_subtype_add_sum_subtype (fun z => 0 < amount R z) f
  rw [empty, add_zero] at decomp
  rw [decomp]
  simp only [Fintype.sum_prod_type, f, amount]

theorem input_port (h : Legal R S) (a p : Fin n) :
    (univ.filter fun i => src R i = addr n (a,p)).sum (rate R) = port (input R a) p := by
  unfold src
  rw [sum_filter, all_cells h (fun z => addr n (z.1,z.2.1) = addr n (a,p))]
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ↓reduceIte]
  unfold port input
  rw [sum_comm (f := fun c b => ∑ q, R a p b q c)]
  exact sum_congr rfl fun b _ => sum_comm

theorem output_port (h : Legal R S) (b q : Fin n) :
    (univ.filter fun i => dst R i = addr n (b,q)).sum (rate R) = port (output R b) q := by
  unfold dst
  rw [sum_filter, all_cells h (fun z => addr n (z.2.2.1,z.2.2.2.1) = addr n (b,q))]
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ↓reduceIte]
  unfold port output
  rw [sum_comm (f := fun c a => ∑ p, R a p b q c)]
  exact sum_congr rfl fun a _ => sum_comm

theorem stage_addr (a p : Fin n) (r : Fin 1 → Fin n) :
    stageCrossbar (addr n (a,p)).val r 0 = ([],a.val) := by
  change ([], (p.val + n*a.val)/n^(0+1)) = (([] : List (Fin n)),a.val)
  rw [pow_one, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt p.isLt), Nat.div_eq_of_lt p.isLt, zero_add]

/-- Exactly the filtered sum in WithinLinkCapacity, at depth zero. -/
def old {m : ℕ} (x : Fin m → Fin (n^(1+1))) (v : Fin m → ℚ)
    (r : Fin m → Fin 1 → Fin n) (sw : List (Fin n) × ℕ) (c : Fin n) :=
  (univ.filter fun i => stageCrossbar (x i).val (r i) 0 = sw ∧ r i 0 = c).sum v

theorem input_link (h : Legal R S) (a c : Fin n) :
    old (src R) (rate R) (path R) ([],a.val) c = link (input R a) c := by
  unfold old src
  simp only [stage_addr, Prod.mk.injEq, true_and, Fin.val_inj]
  unfold path
  rw [sum_filter, all_cells h (fun z => z.1 = a ∧ z.2.2.2.2 = c)]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [link,input]
  intro v _ hv
  simp [hv]

theorem output_link (h : Legal R S) (b c : Fin n) :
    old (dst R) (rate R) (path R) ([],b.val) c = link (output R b) c := by
  unfold old dst
  simp only [stage_addr, Prod.mk.injEq, true_and, Fin.val_inj]
  unfold path
  rw [sum_filter, all_cells h (fun z => z.2.2.1 = b ∧ z.2.2.2.2 = c)]
  unfold link output
  rw [sum_comm (f := fun q a => ∑ p, R a p b q c)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (f := fun q p => R a p b q c)]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp
  intro v _ hv
  simp [hv]

theorem baseline_ports (h : Legal R S) : PortAdmissible (src R) (dst R) (rate R) := by
  constructor
  · intro u
    obtain ⟨⟨a,p⟩,rfl⟩ := (addr n).surjective u
    rw [input_port h]
    exact (h.2.1 a).1 p
  intro v
  obtain ⟨⟨b,q⟩,rfl⟩ := (addr n).surjective v
  rw [output_port h]
  exact (h.2.2 b).1 q

theorem baseline_rates (h : Legal R S) (i : Index R) : 0 < rate R i ∧ rate R i ≤ 1 := by
  have hp (j : Index R) : 0 < rate R j := ((Fintype.equivFin (Live R)).symm j).property
  refine ⟨hp i, le_trans ?_ ((baseline_ports h).1 (src R i))⟩
  exact single_le_sum (f := rate R) (fun j _ => (hp j).le) (mem_filter.mpr ⟨mem_univ i,rfl⟩)

theorem baseline_links (h : Legal R S) (hs : 0 ≤ S) :
    WithinLinkCapacity (k := 1) (n := n) (src R) (dst R) (rate R) (path R) S := by
  intro l c sw
  have e : l = 0 := Subsingleton.elim _ _
  subst l
  change old (src R) (rate R) (path R) sw c ≤ S ∧ old (dst R) (rate R) (path R) sw c ≤ S
  by_cases here : ∃ a : Fin n, ([],a.val) = sw
  · obtain ⟨a,rfl⟩ := here
    rw [input_link h, output_link h]
    exact ⟨(h.2.1 a).2 c,(h.2.2 a).2 c⟩
  have no (a : Fin n) : (([] : List (Fin n)),a.val) ≠ sw := fun eq => here ⟨a,eq⟩
  simp [old, src, dst, stage_addr, no, hs]

/-- The new request is indexed by zero. Every old one keeps its index
shifted by one, so `push r oldPath` freezes the entire preinstalled routing. -/
abbrev push {α : Type} {m : ℕ} (x : α) (xs : Fin m → α) : Fin (m+1) → α :=
  Fin.cases x xs

/-- A failure in the original predicates, even though the enlarged frame
satisfies the port budgets. Only the old routing is fixed. -/
def BaselineBlock (n : ℕ) (S : ℚ) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → Fin (n^(1+1))) (v : Fin m → ℚ)
    (r : Fin m → Fin 1 → Fin n) (u z : Fin (n^(1+1))),
    (∀ i, 0 < v i ∧ v i ≤ 1) ∧ PortAdmissible x y v ∧
    WithinLinkCapacity x y v r S ∧
    PortAdmissible (push u x) (push z y) (push 1 v) ∧
    ∀ f : Fin 1 → Fin n, ¬ WithinLinkCapacity (push u x) (push z y)
      (push 1 v) (push f r) S

private theorem push_port {m N : ℕ} {u : Fin N} {x : Fin m → Fin N} {v : Fin m → ℚ}
    (h : ∀ a, (univ.filter fun i => x i = a).sum v ≤ 1)
    (empty : (univ.filter fun i => x i = u).sum v = 0) (a : Fin N) :
    (univ.filter fun i => push u x i = a).sum (push 1 v) ≤ 1 := by
  rw [sum_filter, Fin.sum_univ_succ]
  change (if u = a then (1:ℚ) else 0) + (∑ i, if x i = a then v i else 0) ≤ 1
  rw [← sum_filter]
  by_cases e : u = a
  · subst a
    simp [empty]
  simpa [e] using h a

private theorem push_link {m : ℕ} (x : Fin m → Fin (n^(1+1))) (v : Fin m → ℚ)
    (r : Fin m → Fin 1 → Fin n) (a p : Fin n) (f : Fin 1 → Fin n) :
    old (push (addr n (a,p)) x) (push 1 v) (push f r) ([],a.val) (f 0) =
      1 + old x v r ([],a.val) (f 0) := by
  unfold old
  rw [sum_filter, sum_filter, Fin.sum_univ_succ]
  simp only [push, Fin.cases_zero, Fin.cases_succ,
    stage_addr, and_self, ↓reduceIte]
  rfl

theorem Witness.to_baseline (hs : 0 ≤ S) (w : Witness n S) : BaselineBlock n S := by
  obtain ⟨R,a,p,b,q,h,hp,hq,block⟩ := w
  refine ⟨_,src R,dst R,rate R,path R,addr n (a,p),addr n (b,q),baseline_rates h,
    baseline_ports h,baseline_links h hs,⟨?_,?_⟩,?_⟩
  · exact push_port (baseline_ports h).1 ((input_port h a p).trans hp)
  · exact push_port (baseline_ports h).2 ((output_port h b q).trans hq)
  intro f valid
  have left := (valid 0 (f 0) ([],a.val)).1
  have right := (valid 0 (f 0) ([],b.val)).2
  change old (push (addr n (a,p)) (src R)) (push 1 (rate R)) (push f (path R))
    ([],a.val) (f 0) ≤ S at left
  change old (push (addr n (b,q)) (dst R)) (push 1 (rate R)) (push f (path R))
    ([],b.val) (f 0) ≤ S at right
  rw [push_link, input_link h] at left
  rw [push_link, output_link h] at right
  rcases block (f 0) with bad | bad <;> linarith

theorem baseline_strict_lower (hn : 2 ≤ n) (hs : 0 ≤ S) (low : S < threshold n) :
    BaselineBlock n S :=
  (strict_witness hn hs low).to_baseline hs

theorem baseline_even_obstruction (hs : 0 ≤ S) (low : S < 3) :
    ∃ m : ℕ, 1 ≤ m ∧ BaselineBlock (2*m) S := by
  obtain ⟨m,hm,w⟩ := even_obstruction hs low
  exact ⟨m,hm,w.to_baseline hs⟩

end
end Strict

/-! ## Policy-specific sequence, separate from the strict theorem

Rates are ticks of size 1/d. The active input modules are X,Z and the
output modules are W,Y. `Pick` forces reuse of a unique feasible occupied
middle. Unrestricted routing need not follow this rule. `Route true` selects
the largest allowed index (`unique`), and `Route false`
leaves every tie free. Neither flag removes the reuse requirement.
-/

abbrev Loads (n : ℕ) := Fin n → ℕ

def add (u : Loads n) (c : Fin n) (w : ℕ) : Loads n :=
  fun i => if i = c then u i + w else u i

def Fits (B w : ℕ) (x y : Loads n) (c : Fin n) : Prop :=
  x c + w ≤ B ∧ y c + w ≤ B

def Reuse (B w : ℕ) (x y : Loads n) (c : Fin n) : Prop :=
  Fits B w x y c ∧ (0 < x c ∨ 0 < y c)

/-- A single unsplit arrival. It has the same color at the two ends. -/
def Pick (B w : ℕ) (x y : Loads n) (c : Fin n) : Prop :=
  Fits B w x y c ∧ ∀ i, Reuse B w x y i → (∀ j, Reuse B w x y j → j = i) → c = i

/-- With the flag set this is precisely the deterministic rule `unique`
selecting the maximum eligible index. Otherwise leave every tie to the router. -/
def Route (highest : Bool) (B w : ℕ) (x y : Loads n) (c : Fin n) : Prop :=
  Pick B w x y c ∧ (highest = true → ∀ j, Pick B w x y j → j ≤ c)

abbrev unique (B w : ℕ) (x y : Loads n) := Route true B w x y

theorem unique_deterministic {x y : Loads n} {i j : Fin n}
    (a : unique B w x y i) (b : unique B w x y j) : i = j :=
  le_antisymm (b.2 rfl i a.1) (a.2 rfl j b.1)

theorem unique_available {x y : Loads n} (h : ∃ c, Fits B w x y c) :
    ∃ c, unique B w x y c := by
  classical
  have somePick : ∃ c, Pick B w x y c := by
    by_cases one : ∃! c, Reuse B w x y c
    · obtain ⟨c,hc,ht⟩ := one
      exact ⟨c,hc.1,fun _ hi _ => (ht _ hi).symm⟩
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hc,fun i hi ht => (one ⟨i,hi,ht⟩).elim⟩
  let S := Finset.univ.filter (Pick B w x y)
  have ne : S.Nonempty := by
    obtain ⟨c,hc⟩ := somePick
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  exact ⟨S.max' ne, (Finset.mem_filter.mp (S.max'_mem ne)).2, fun _ j hj =>
    S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

/-- Exactly k transitions, retaining all intermediate choices existentially. -/
inductive Steps {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (x) : Steps R 0 x x
  | snoc {j x y z} : Steps R j x y → R y z → Steps R (j+1) x z

/-- X to W, whose loads are identical throughout. -/
def Diag (mode : Bool) (B w : ℕ) (x y : Loads n) : Prop :=
  ∃ c, Route mode B w x x c ∧ y = add x c w

/-- One group of B tiny calls. Track both the live loads and the subset
that will survive the scheduled departures. Each group retains its first L. -/
def Group (mode : Bool) (B L : ℕ) (s t : Loads n × Loads n) : Prop :=
  ∃ mid, Steps (Diag mode B 1) L s.1 mid ∧ Steps (Diag mode B 1) (B-L) mid t.1 ∧
    t.2 = fun i => s.2 i + (mid i - s.1 i)

/-- X to Y, Z to Y, remove the first call, Z to Y. At round boundaries
X has its original loads and the Z and Y load vectors agree. -/
def Cross (mode : Bool) (B d : ℕ) (x r t : Loads n) : Prop :=
  ∃ i j l, Route mode B d x r i ∧ Route mode B d r (add r i d) j ∧
    Route mode B d (add r j d) (add r j d) l ∧ t = add (add r j d) l d

def Closed (B w : ℕ) (x : Loads n) : Prop :=
  ∀ i, x i = 0 ∨ B < x i + w

def used (x : Loads n) : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i

private theorem vacant {x : Loads n} (h : Closed B w x) (i : Fin n)
    (f : x i + w ≤ B) : x i = 0 := (h i).resolve_right (by omega)

private theorem closed_add {x : Loads n} (h : Closed B w x) {i : Fin n}
    {m : ℕ} (big : B < m+w) : Closed B w (add x i m) := by
  intro j
  by_cases e : j = i
  · right
    simp only [add, ite_eq_left e]
    omega
  · simpa only [add, ite_eq_right e] using h j

private theorem card_add {x : Loads n} {i : Fin n} {m : ℕ} (hi : x i = 0) (hm : 0 < m) :
    (used (add x i m)).card = (used x).card + 1 := by
  have e : used (add x i m) = insert i (used x) := by
    ext j
    simp only [used, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : j = i
    · subst j
      simp [add, hi, hm]
    · simp [add, h]
  rw [e, Finset.card_insert_of_notMem]
  simp [used, hi]

/-- Until the current color is full there is just one possible reuse. -/
private theorem force {x y : Loads n} {i j : Fin n}
    (h : ∀ c, c ≠ i → x c = 0 ∨ B < x c + w)
    (g : ∀ c, c ≠ i → y c = 0 ∨ B < y c + w)
    (ok : Reuse B w x y i) (p : Pick B w x y j) : j = i := by
  apply p.2 i ok
  rintro c ⟨⟨hx,hy⟩,hc⟩
  by_contra ne
  specialize h c ne
  specialize g c ne
  omega

private theorem off {x : Loads n} (h : Closed B w x) (i : Fin n) (m : ℕ) :
    ∀ j, j ≠ i → add x i m j = 0 ∨ B < add x i m j + w := by
  intro j hj
  simpa only [add, ite_eq_right hj] using h j

private theorem add_add (x : Loads n) (i : Fin n) (a b : ℕ) :
    add (add x i a) i b = add x i (a+b) := by
  funext j
  by_cases e : j = i <;> simp [add, e, Nat.add_assoc]

variable {mode : Bool}

private theorem extend {x t : Loads n} {i : Fin n} {m : ℕ}
    (hc : Closed B w x) (hi : x i = 0) (hm : 0 < m)
    (hw : 0 < w) (h : Steps (Diag mode B w) k (add x i m) t)
    (cap : m + k*w ≤ B) : t = add x i (m + k*w) := by
  induction k generalizing t with
  | zero => cases h; simp
  | succ j ih =>
    cases h with | snoc prev step =>
    rw [Nat.succ_mul] at cap ⊢
    obtain ⟨a,p,rfl⟩ := step
    rw [ih prev (by omega)] at p ⊢
    have ok : Reuse B w (add x i (m+j*w)) (add x i (m+j*w)) i := by
      simp only [Reuse, Fits, add, ↓reduceIte, hi]
      omega
    have eq := force (off hc i _) (off hc i _) ok p.1
    rw [eq, add_add, Nat.add_assoc]

private theorem batch {x t : Loads n} (hc : Closed B w x) (hw : 0 < w)
    (hk : 0 < k) (h : Steps (Diag mode B w) k x t) (cap : k*w ≤ B) :
    ∃ i, x i = 0 ∧ t = add x i (k*w) := by
  induction h with
  | nil => omega
  | @snoc j s v t prev step ih =>
    obtain ⟨a,p,rfl⟩ := step
    rw [Nat.succ_mul] at cap ⊢
    by_cases e : j = 0
    · subst j
      cases prev
      exact ⟨a, vacant hc a p.1.1.1, by simp⟩
    obtain ⟨i,hi,rfl⟩ := ih hc (by omega) (by omega)
    have pos := Nat.mul_pos (Nat.pos_of_ne_zero e) hw
    have ok : Reuse B w (add s i (j*w)) (add s i (j*w)) i := by
      simp only [Reuse, Fits, add, ↓reduceIte, hi]
      omega
    have eq := force (off hc i _) (off hc i _) ok p.1
    exact ⟨i,hi,by rw [eq, add_add]⟩

private theorem group_run {L : ℕ} {s : Loads n × Loads n}
    (pos : 0 < L) (lt : L ≤ B)
    (run : Steps (Group mode B L) k (fun _ => 0, fun _ => 0) s) :
    (used s.2).card = k ∧ ∀ i, (s.1 i = 0 ∧ s.2 i = 0) ∨ (s.1 i = B ∧ s.2 i = L) := by
  induction k generalizing s with
  | zero =>
    cases run
    simp [used]
  | succ j ih =>
    cases run with
    | @snoc _ _ r _ prev step =>
      obtain ⟨count,shape⟩ := ih prev
      obtain ⟨mid,kept,spare,save⟩ := step
      have hc : Closed B 1 r.1 := by
        intro i
        specialize shape i
        omega
      obtain ⟨i,hi,e⟩ := batch hc (by decide) pos kept (by omega)
      rw [Nat.mul_one] at e
      subst mid
      have all := extend hc hi pos (by decide) spare (by omega)
      rw [Nat.mul_one, Nat.add_sub_of_le lt] at all
      have zero : r.2 i = 0 := by
        specialize shape i
        omega
      have saved : s.2 = add r.2 i L := by
        rw [save]
        funext a
        by_cases e : a = i <;> simp [add, e]
      rw [saved, all, card_add zero pos, count]
      refine ⟨rfl,fun a => ?_⟩
      by_cases eq : a = i
      · simp [eq, add, hi, zero]
      · simpa only [add, ite_eq_right eq] using shape a

private theorem units {x u : Loads n}
    (pos : 0 < d) (lo : 2*d ≤ B) (hi : B < 3*d)
    (hc : Closed B d x) (run : Steps (Diag mode B d) (2*k) x u) :
    Closed B d u ∧ (used u).card = (used x).card + k := by
  induction k generalizing u with
  | zero =>
    rw [Nat.mul_zero] at run
    cases run
    exact ⟨hc,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at run
    cases run with
    | snoc h last =>
      cases h with
      | @snoc _ _ y _ prev first =>
        obtain ⟨cy,ey⟩ := ih prev
        have two : Steps (Diag mode B d) 2 y u := .snoc (.snoc (.nil y) first) last
        obtain ⟨i,e,rfl⟩ := batch cy pos (by decide) two lo
        exact ⟨closed_add cy (by omega),by rw [card_add e (by omega),ey,Nat.add_assoc]⟩

private theorem crosses {x r : Loads n}
    (pos : 0 < d) (lo : 2*d ≤ B) (hi : B < 3*d)
    (cx : Closed B d x) (run : Steps (Cross mode B d x) k (fun _ => 0) r) :
    Closed B d r ∧ (used (fun i => x i + r i)).card = (used x).card + k := by
  induction k generalizing r with
  | zero =>
    cases run
    exact ⟨fun _ => .inl rfl, by simp⟩
  | succ k ih =>
    cases run with
    | @snoc _ _ y _ h step =>
      obtain ⟨cy,ey⟩ := ih h
      obtain ⟨i,j,l,p,q,v,rfl⟩ := step
      have xi := vacant cx i p.1.1.1
      have yi := vacant cy i p.1.1.2
      have ok : Reuse B d y (add y i d) i := by
        simp only [Reuse, Fits, add, ↓reduceIte, yi]
        omega
      have eq := force (fun a _ => cy a) (off cy i _) ok q.1
      subst j
      have ok' : Reuse B d (add y i d) (add y i d) i := by
        simp only [Reuse, Fits, add, ↓reduceIte, yi]
        omega
      have eq' := force (off cy i _) (off cy i _) ok' v.1
      subst l
      rw [add_add]
      refine ⟨closed_add cy (by omega),?_⟩
      have e : (fun a => x a + add y i (d+d) a) =
          add (fun a => x a + y a) i (d+d) := by
        funext a
        by_cases he : a = i <;> simp [add, he, Nat.add_assoc]
      rw [e, card_add (by simp [xi, yi]) (by omega), ey,Nat.add_assoc]

/-- Successful prefix ending just before the last X to Y request. The change
from s.1 to s.2 removes exactly the suffix of each tiny group. -/
def Prefix (mode : Bool) (B d : ℕ) (x r : Loads n) : Prop :=
  ∃ s, Steps (Group mode B (B+1-d)) (2*d) (fun _ => 0, fun _ => 0) s ∧
    Steps (Diag mode B d) (2*(d-1)) s.2 x ∧
    Steps (Cross mode B d x) (3*d-2) (fun _ => 0) r

/-- Even lifting the routing restriction on the last request cannot help. -/
def CanFinish (mode : Bool) (n B d : ℕ) : Prop :=
  ∃ (x r : Loads n) (i : Fin n), Prefix mode B d x r ∧ Fits B d x r i

theorem prefix_blocks (hd : 2 ≤ d) (lo : 2*d ≤ B) (hi : B ≤ 3*d-2)
    {x r : Loads (6*d-3)} (run : Prefix mode B d x r) (i : Fin (6*d-3)) :
    ¬ Fits B d x r i := by
  obtain ⟨s,g,u,c⟩ := run
  obtain ⟨cs,hs⟩ := group_run (by omega) (by omega) g
  have hc : Closed B d s.2 := by
    intro j
    specialize hs j
    omega
  obtain ⟨cx,ex⟩ := units (by omega) lo (by omega) hc u
  obtain ⟨cr,er⟩ := crosses (by omega) lo (by omega) cx c
  have all := Finset.eq_univ_of_card (used (fun a => x a + r a)) (by
    rw [Fintype.card_fin,er,ex,cs]
    omega)
  have mem : i ∈ used (fun a => x a + r a) := by rw [all]; exact Finset.mem_univ _
  obtain ⟨_,h⟩ := Finset.mem_filter.mp mem
  rintro ⟨a,b⟩
  simp [vacant cx i a, vacant cr i b] at h

/-- A tick on an external port. Projecting away the tick index gives
a per-port assignment of at most d simultaneous requests of size 1/d. -/
def Pool (count ports d : ℕ) : Prop :=
  ∃ f : Fin count → Fin ports × Fin d, Function.Injective f

private theorem pool_le {a p : ℕ} (hd : 0 < d) (h : a ≤ p*d) : Pool a p d := by
  refine ⟨fun i => (⟨i.val/d, (Nat.div_lt_iff_lt_mul hd).2 (i.isLt.trans_le h)⟩,
    ⟨i.val%d, Nat.mod_lt _ hd⟩), ?_⟩
  intro i j e
  have eq := congrArg (fun pair : Fin p × Fin d => pair.2.val + d*pair.1.val) e
  simpa only [Nat.mod_add_div, Fin.ext_iff] using eq

/-- Port layout for this word. X,W use disjoint pools for permanent
and transient ticks. The second pool is vacated before the diagonal units.
Z,Y use distinct ports for all permanent units. X,Y each reserve their last
port for a single temporary call at a time, then for the final attempt. -/
def PortLayout (n B d : ℕ) : Prop :=
  2 ≤ n ∧ 0 < d ∧ (4*d-2) + 2*(d-1) + 1 ≤ n ∧ 2*(3*d-2) + 1 ≤ n ∧
  Pool (2*d*(B+1-d)) (4*d-2) d ∧ Pool (2*d*(B-(B+1-d))) (2*(d-1)) d

theorem layout (hd : 2 ≤ d) (lo : 2*d ≤ B) (hi : B ≤ 3*d-2) :
    PortLayout (6*d-3) B d := by
  refine ⟨by omega,by omega,by omega,by omega,pool_le (by omega) ?_,pool_le (by omega) ?_⟩
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem fresh {x : Loads n} (lt : (used x).card < n) : ∃ i, x i = 0 := by
  by_contra! no
  have e : used x = Finset.univ := by
    ext i
    simp [used, Nat.pos_of_ne_zero (no i)]
  rw [e, Finset.card_univ, Fintype.card_fin] at lt
  omega

private theorem choose_route {x y : Loads n} (h : ∃ c, Fits B w x y c) :
    ∃ c, Route mode B w x y c := by
  obtain ⟨c,rule⟩ := unique_available h
  exact ⟨c,rule.1,fun _ => rule.2 rfl⟩

private theorem start_batch {x : Loads n} (hc : Closed B w x) (hw : 0 < w)
    (lt : (used x).card < n) (h : k*w ≤ B) :
    ∃ t, Steps (Diag mode B w) k x t := by
  induction k with
  | zero => exact ⟨x,.nil x⟩
  | succ j ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨t,prev⟩ := ih (by omega)
    have fit : ∃ c, Fits B w t t c := by
      by_cases z : j = 0
      · subst j
        cases prev
        obtain ⟨i,hi⟩ := fresh lt
        exact ⟨i,by simp only [Fits,hi]; omega⟩
      obtain ⟨i,hi,rfl⟩ := batch hc hw (by omega) prev (by omega)
      exact ⟨i,by simp only [Fits,add,↓reduceIte,hi]; omega⟩
    obtain ⟨c,r⟩ := choose_route (mode := mode) fit
    exact ⟨_,.snoc prev ⟨c,r,rfl⟩⟩

private theorem split_run {α : Type} {R : α → α → Prop} {x z : α} {a b : ℕ}
    (h : Steps R (a+b) x z) : ∃ y, Steps R a x y ∧ Steps R b y z := by
  induction b generalizing z with
  | zero => exact ⟨z,h,.nil z⟩
  | succ j ih =>
    cases h with | snoc prev step =>
    obtain ⟨y,l,r⟩ := ih prev
    exact ⟨y,l,.snoc r step⟩

private theorem start_groups {L : ℕ} (pos : 0 < L) (lt : L ≤ B) (num : k ≤ n) :
    ∃ s : Loads n × Loads n, Steps (Group mode B L) k (fun _ => 0, fun _ => 0) s := by
  induction k with
  | zero => exact ⟨_, .nil _⟩
  | succ j ih =>
    obtain ⟨s,prev⟩ := ih (by omega)
    obtain ⟨count,hs⟩ := group_run pos lt prev
    have hc : Closed B 1 s.1 := by intro i; specialize hs i; omega
    have e : used s.1 = used s.2 := by
      ext i
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and]
      specialize hs i
      omega
    obtain ⟨t,h⟩ := start_batch (mode := mode) (k := L+(B-L)) hc (by decide)
      (by rw [e,count]; omega) (by omega)
    obtain ⟨mid,kept,spare⟩ := split_run h
    exact ⟨(t,fun i => s.2 i + (mid i - s.1 i)),.snoc prev ⟨mid,kept,spare,rfl⟩⟩

private theorem start_units {x : Loads n}
    (pos : 0 < d) (lo : 2*d ≤ B) (hi : B < 3*d)
    (hc : Closed B d x) (num : (used x).card+k ≤ n) :
    ∃ u, Steps (Diag mode B d) (2*k) x u := by
  induction k with
  | zero => exact ⟨x,by rw [Nat.mul_zero]; exact .nil _⟩
  | succ j ih =>
    obtain ⟨y,h⟩ := ih (by omega)
    obtain ⟨cy,ey⟩ := units pos lo hi hc h
    obtain ⟨u,t⟩ := start_batch (mode := mode) cy pos (by omega) lo
    cases t with | snoc first last =>
      cases first with | snoc empty next =>
        cases empty
        rw [Nat.mul_succ]
        exact ⟨_,.snoc (.snoc h next) last⟩

private theorem start_crosses {x : Loads n}
    (pos : 0 < d) (lo : 2*d ≤ B) (hi : B < 3*d)
    (cx : Closed B d x) (num : (used x).card+k ≤ n) :
    ∃ r, Steps (Cross mode B d x) k (fun _ => 0) r := by
  induction k with
  | zero => exact ⟨_, .nil _⟩
  | succ j ih =>
    obtain ⟨y,prev⟩ := ih (by omega)
    obtain ⟨cy,ey⟩ := crosses pos lo hi cx prev
    obtain ⟨a,ha⟩ := fresh (x := fun i => x i + y i) (by omega)
    obtain ⟨i,p⟩ := choose_route (mode := mode) (B := B) (w := d) (x := x) (y := y)
      ⟨a,by unfold Fits; omega⟩
    have yi := vacant cy i p.1.1.2
    obtain ⟨b,q⟩ := choose_route (mode := mode) (B := B) (w := d) (x := y) (y := add y i d)
      ⟨i,by simp only [Fits,add,↓reduceIte,yi]; omega⟩
    have yb := vacant cy b q.1.1.1
    obtain ⟨l,v⟩ := choose_route (mode := mode) (B := B) (w := d)
      (x := add y b d) (y := add y b d)
      ⟨b,by simp only [Fits,add,↓reduceIte,yb]; omega⟩
    exact ⟨_,.snoc prev ⟨i,b,l,p,q,v,rfl⟩⟩

/-- Every arrival before the last succeeds, including both temporary and
permanent calls of every crossing round. In particular this holds for unique. -/
theorem prefix_exists (mode : Bool) (hd : 2 ≤ d) (lo : 2*d ≤ B) (hi : B ≤ 3*d-2) :
    ∃ x r : Loads (6*d-3), Prefix mode B d x r := by
  obtain ⟨s,g⟩ := start_groups (n := 6*d-3) (mode := mode) (B := B) (k := 2*d)
    (L := B+1-d) (by omega) (by omega) (by omega)
  obtain ⟨cs,hs⟩ := group_run (by omega) (by omega) g
  have hc : Closed B d s.2 := by intro i; specialize hs i; omega
  obtain ⟨x,u⟩ := start_units (mode := mode) (k := d-1) (by omega) lo (by omega) hc (by omega)
  obtain ⟨cx,ex⟩ := units (by omega) lo (by omega) hc u
  obtain ⟨r,c⟩ := start_crosses (mode := mode) (k := 3*d-2) (by omega) lo (by omega) cx (by omega)
  exact ⟨x,r,s,g,u,c⟩

/-- Rational speedup S interpreted on the exact 1/d grid. -/
def Obstruction (mode : Bool) (n d : ℕ) (S : ℚ) : Prop :=
  PortLayout n ⌊S*d⌋₊ d ∧ (∃ x r : Loads n, Prefix mode ⌊S*d⌋₊ d x r) ∧
    ¬ CanFinish mode n ⌊S*d⌋₊ d

theorem packing_grid (hd : 2 ≤ d) {S : ℚ} (lo : 2 ≤ S) (hi : S*d < 3*(d:ℚ)-1) :
    Obstruction mode (6*d-3) d S := by
  have dp : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have ds : (0 : ℚ) ≤ d := by linarith
  have s0 : 0 ≤ S*d := mul_nonneg (by linarith) ds
  have low : 2*d ≤ ⌊S*d⌋₊ := Nat.le_floor (by
    push_cast
    exact mul_le_mul_of_nonneg_right lo ds)
  have top : ⌊S*d⌋₊ < 3*d-1 := (Nat.floor_lt s0).2 (by
    rw [Nat.cast_sub (by omega : 1 ≤ 3*d)]
    push_cast
    exact hi)
  refine ⟨layout hd low (by omega),prefix_exists mode hd low (by omega),?_⟩
  rintro ⟨x,r,i,run,ok⟩
  exact prefix_blocks hd low (by omega) run i ok

/-- The deterministic maximum-index rule `unique` is
mode true. At radix 21 its schedule rejects even with any last-step choice. -/
theorem unique_eleven_fourths {S : ℚ} (lo : 2 ≤ S) (hi : S < 11/4) :
    Obstruction true 21 4 S :=
  packing_grid (d := 4) (by decide) lo (by norm_num; linarith)

/-- No sub-three rational speedup at or above two works uniformly even
for the more permissive rule (arbitrary tie breaking), or for unique. -/
theorem packing_sub_three (mode : Bool) {S : ℚ} (lo : 2 ≤ S) (hi : S < 3) :
    ∃ d : ℕ, 2 ≤ d ∧ Obstruction mode (6*d-3) d S := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(3-S))
  have hp : 0 < 3-S := by linarith
  have h := (div_lt_iff₀ hp).mp hm
  refine ⟨m+2,by omega,packing_grid (by omega) lo ?_⟩
  push_cast
  linarith

end Frontier.Lower
