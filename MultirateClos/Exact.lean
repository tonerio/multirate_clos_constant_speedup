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

public import MultirateClos.FourPorts

/-! Exact capacities, including the exceptional four-port network. The parameterized
five-demand example below forces `2(1-t)` for every `1/3 ≤ t < 1/2`. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k n : ℕ} {θ t S : ℚ}

theorem FixedAbove.unit (hk : 1 ≤ k) (hn : 2 ≤ n) (ht : θ < 1) (h : FixedAbove k n θ S) : 1 ≤ S := by
  let x (_ : Fin 1) : Fin (n ^ (k + 1)) := ⟨0, pow_pos (by omega) _⟩
  obtain ⟨r, ok⟩ := h 1 x x (fun _ => 1) (fun _ => ⟨ht, le_rfl⟩)
    (by simp [PortAdmissible, filter_singleton]; intro i; split <;> simp)
  let l : Fin k := ⟨0, hk⟩
  simpa [filter_singleton] using (ok l (r 0 l) (stageCrossbar (x 0).val (r 0) l)).1

def fourSrc : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]
def fourDst : Fin 5 → Fin 4 := ![0, 2, 3, 2, 3]
def fourRate (t : ℚ) : Fin 5 → ℚ := ![1, t, t, 1 - t, 1 - t]

theorem four_valid (lo : 1 / 3 ≤ t) (hi : t < 1 / 2) :
    PortAdmissible fourSrc fourDst (fourRate t) := by
  constructor <;> intro i <;> simp only [sum_filter, Fin.sum_univ_succ] <;>
    fin_cases i <;> norm_num [fourSrc, fourDst, fourRate] <;> linarith

theorem four_force (lo : 1 / 3 ≤ t) (hi : t < 1 / 2) (gt : θ < t) (h : FixedAbove 1 2 θ S) :
    2 * (1 - t) ≤ S := by
  obtain ⟨r, ok⟩ := h 5 fourSrc fourDst (fourRate t)
    (by intro i; fin_cases i <;> constructor <;> norm_num [fourRate] <;> linarith) (four_valid lo hi)
  have pos (e : Fin 5) : 0 ≤ fourRate t e := by fin_cases e <;> norm_num [fourRate] <;> linarith
  have pair {a b : Fin 5} (ne : a ≠ b) (e : r a 0 = r b 0)
      (meet : (fourSrc a).val / 2 = (fourSrc b).val / 2 ∨ (fourDst a).val / 2 = (fourDst b).val / 2) :=
    first_link_pair (n := 2) (k := 1) (by decide) pos (src := fourSrc) (dst := fourDst) ok ne e meet
  by_contra! bad
  have ne1 : r 0 0 ≠ r 1 0 := by
    intro eq
    have d := pair (by decide) eq (Or.inl (by decide))
    norm_num [fourRate] at d
    linarith
  have ne2 : r 0 0 ≠ r 2 0 := by
    intro eq
    have d := pair (by decide) eq (Or.inl (by decide))
    norm_num [fourRate] at d
    linarith
  have ne3 : r 3 0 ≠ r 4 0 := by
    intro eq
    have d := pair (by decide) eq (Or.inl (by decide))
    norm_num [fourRate] at d
    linarith
  have same : r 2 0 = r 1 0 := by omega
  have triple (i : Fin 5) (eq : r i 0 = r 1 0) (index : i = 3 ∨ i = 4) : False := by
    have sub : ({1, 2, i} : Finset (Fin 5)) ⊆ (univ.filter fun e =>
        stageCrossbar (fourDst e).val (r e) 0 = ([], 1) ∧ r e 0 = r 1 0) := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simp [stageCrossbar, subnetworkPath, fourDst]
      · simp [stageCrossbar, subnetworkPath, fourDst, same]
      · rcases index with rfl | rfl <;> simp [stageCrossbar, subnetworkPath, fourDst, eq]
    have d := (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => pos e)).trans (ok 0 (r 1 0) ([], 1)).2
    rcases index with rfl | rfl <;> norm_num [fourRate] at d <;> linarith
  have hit : r 3 0 = r 1 0 ∨ r 4 0 = r 1 0 := by omega
  exact hit.elim (fun e => triple 3 e (Or.inl rfl)) (fun e => triple 4 e (Or.inr rfl))

/-- Sharp for every cutoff below one, including the unrestricted case `θ=0`. -/
theorem four_exact (ht : θ < 1) :
    FixedAbove 1 2 θ S ↔ max 1 (min (4 / 3) (2 * (1 - θ))) ≤ S := by
  constructor
  · intro h
    have unit := h.unit (by decide) (by decide) ht
    refine max_le unit ?_
    by_contra! bad
    have gap : max (1 / 3) θ < min (1 / 2) (1 - S / 2) := by
      have a := bad.trans_le (min_le_left _ _)
      have b := bad.trans_le (min_le_right _ _)
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      constructor <;> constructor <;> linarith
    obtain ⟨z, l, u⟩ := exists_between gap
    have low := (max_lt_iff.mp l)
    have high := (lt_min_iff.mp u)
    linarith [four_force low.1.le high.1 low.2 h, high.2]
  · intro h
    have unit := (le_max_left _ _).trans h
    have bound := (le_max_right _ _).trans h
    by_cases big : 4 / 3 ≤ S
    · exact four_upper big
    · have le := (min_le_iff.mp bound).resolve_left big
      exact four_upper_floor (by linarith) unit le

/-- Only `(k,n)=(1,2)` lacks room for the `2n+1`-port obstruction. -/
theorem room_for_test (hk : 1 ≤ k) (hn : 2 ≤ n) (other : k ≠ 1 ∨ n ≠ 2) :
    2 * n < n ^ (k + 1) := by
  have pos : 0 < n := by omega
  rcases other with h | h
  · have two : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
    exact two.trans_lt (Nat.pow_lt_pow_right hn (by omega))
  · have two : 2 * n < n ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (by omega) pos
    exact two.trans_le (Nat.pow_le_pow_right pos (by omega))

/-- Sharp for all fixed symmetric networks with a strict cutoff at least one third. -/
theorem fixed_above_exact (hk : 1 ≤ k) (hn : 2 ≤ n) (lo : 1 / 3 ≤ θ) (hi : θ < 1) :
    FixedAbove k n θ S ↔
      (if 1 / 2 ≤ θ then 1 else if k = 1 ∧ n = 2 then 2 * (1 - θ) else 3 / 2) ≤ S := by
  split_ifs with h special
  · exact ⟨FixedAbove.unit hk hn hi, fun le => (nonblocking_above_half.mono h le) k n hk hn⟩
  · obtain ⟨rfl, rfl⟩ := special
    rw [four_exact hi, min_eq_right (by linarith : 2 * (1 - θ) ≤ 4 / 3), max_eq_right (by linarith)]
  · have size := room_for_test hk hn (by omega)
    exact ⟨radix_obstruction hk hn size (lt_of_not_ge h), fun le =>
      ((nonblocking_above_iff lo (lt_of_not_ge h)).mpr le) k n hk hn⟩

end MultirateClos
