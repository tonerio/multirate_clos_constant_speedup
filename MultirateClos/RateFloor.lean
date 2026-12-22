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

public import MultirateClos.Symmetric

/-! When all rates exceed `1/(M+1)`, local ranks alone give the harmonic number `H M`.
This applies even if the radix changes from layer to layer. -/

@[expose] public section
namespace MultirateClos
open Finset

/-- Symmetric networks restricted to demands whose rates all exceed `θ`. -/
def NonblockingAbove (θ S : ℚ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
    ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, θ < rate r ∧ rate r ≤ 1) → PortAdmissible src dst rate →
      ∃ route : Fin m → Fin k → Fin n, WithinLinkCapacity src dst rate route S

/-- Partial sums `1 + 1/2 + ⋯ + 1/M`. -/
def harmonicSum (M : ℕ) : ℚ := ∑ i ∈ range M, 1 / ((i : ℚ) + 1)

/-- Every rate is paid for by the harmonic thresholds that it exceeds. -/
theorem le_threshold_sum (M : ℕ) {v : ℚ} (hv : v ≤ 1) :
    v ≤ 1 / ((M : ℚ) + 1) + ∑ i ∈ range M,
      if 1 / ((i : ℚ) + 2) < v then 1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) else 0 := by
  induction M with
  | zero => simpa using hv
  | succ M ih =>
    have step : 1 / ((M : ℚ) + 2) ≤ 1 / ((M : ℚ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have eq : ((M + 1 : ℕ) : ℚ) + 1 = (M : ℚ) + 2 := by push_cast; ring
    rw [sum_range_succ, eq]
    split_ifs with h
    · linarith
    · have pos : 0 ≤ ∑ i ∈ range M,
          if 1 / ((i : ℚ) + 2) < v then 1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) else 0 := by
        apply sum_nonneg
        intro i _
        split_ifs
        · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
        · exact le_rfl
      linarith

theorem harmonic_abel (M : ℕ) : (M : ℚ) * (1 / ((M : ℚ) + 1)) + ∑ i ∈ range M,
    ((i : ℚ) + 1) * (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2)) = harmonicSum M := by
  induction M with
  | zero => simp [harmonicSum]
  | succ M ih =>
    have eq : ((M + 1 : ℕ) : ℚ) + 1 = (M : ℚ) + 2 := by push_cast; ring
    unfold harmonicSum at ih ⊢
    rw [sum_range_succ, sum_range_succ, ← ih, eq]
    push_cast
    field_simp
    ring

/-- At most `i` requests above `1 / (i + 1)` for every `i` forces load at most `H M`. -/
theorem rank_load {d : ℕ} (s : Finset (Fin d)) (v : Fin d → ℚ) (M : ℕ)
    (hv : ∀ e, 1 / ((M : ℚ) + 1) < v e ∧ v e ≤ 1)
    (rank : ∀ i : ℕ, #(s.filter fun e => 1 / ((i : ℚ) + 1) < v e) ≤ i) :
    s.sum v ≤ harmonicSum M := by
  have total : (#s : ℚ) ≤ M := by
    have h := rank M
    rw [filter_true_of_mem fun e _ => (hv e).1] at h
    exact_mod_cast h
  have pay (i : ℕ) : (∑ e ∈ s, if 1 / ((i : ℚ) + 2) < v e then
      1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) else 0) ≤
      ((i : ℚ) + 1) * (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2)) := by
    have h := rank (i + 1)
    have eq : ((i + 1 : ℕ) : ℚ) + 1 = (i : ℚ) + 2 := by push_cast; ring
    rw [eq] at h
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc s.sum v ≤ ∑ e ∈ s, (1 / ((M : ℚ) + 1) + ∑ i ∈ range M,
          if 1 / ((i : ℚ) + 2) < v e then 1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) else 0) :=
        sum_le_sum fun e _ => le_threshold_sum M (hv e).2
    _ = #s * (1 / ((M : ℚ) + 1)) + ∑ i ∈ range M, ∑ e ∈ s,
          (if 1 / ((i : ℚ) + 2) < v e then 1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) else 0) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    _ ≤ M * (1 / ((M : ℚ) + 1)) + ∑ i ∈ range M,
          ((i : ℚ) + 1) * (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right total (by positivity)) (sum_le_sum fun i _ => pay i)
    _ = harmonicSum M := harmonic_abel M

/-- A single label suffices for the harmonic estimate on non-contracting profiles. -/
theorem route_above {k N d : ℕ} {n m : Fin k → ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (M : ℕ) {x y : Fin d → Fin N} {v : Fin d → ℚ}
    (hv : ∀ e, 1 / ((M : ℚ) + 1) < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Choices m, WithinProfileCapacity n x y v r (harmonicSum M) := by
  have pos (e : Fin d) : 0 < v e := lt_trans (by positivity) (hv e).1
  obtain ⟨r, hx, hy⟩ := route_ranked hn hm x y (fun _ => 0) pos
  have side (z : Fin d → Fin N) (load : ∀ j, (univ.filter fun e => z e = j).sum v ≤ 1)
      (h : Ranked n z (fun _ => 0) v r) (l : Fin k) (a : ℕ) (p : List ℕ) :
      (link n z r l a p).sum v ≤ harmonicSum M := by
    refine rank_load _ v M hv fun i => ?_
    have cap := h.2 l a p 0 (1 / ((i : ℚ) + 1)) i (by positivity)
      (port_rank pos load _ 0 (by positivity) (by field_simp; exact le_rfl))
    simpa using cap
  exact ⟨r, fun l a p => ⟨side x valid.1 hx l a p, side y valid.2 hy l a p⟩⟩

theorem nonblocking_above (M : ℕ) : NonblockingAbove (1 / ((M : ℚ) + 1)) (harmonicSum M) := by
  intro k n _ hn d x y v hv valid
  obtain ⟨r, h⟩ := route_above (n := fun _ : Fin k => n) (m := fun _ => n)
    (fun _ => le_trans (by decide : 1 ≤ 2) hn) (fun _ => le_rfl) M hv valid
  refine ⟨r, ?_⟩
  rintro l j ⟨p, a⟩
  rw [link_constant, link_constant]
  exact h l a _

theorem NonblockingAbove.mono {θ φ S T : ℚ} (h : NonblockingAbove θ S) (hθ : θ ≤ φ) (hS : S ≤ T) :
    NonblockingAbove φ T := by
  intro k n hk hn m x y v hv valid
  obtain ⟨r, ok⟩ := h k n hk hn m x y v (fun e => ⟨hθ.trans_lt (hv e).1, (hv e).2⟩) valid
  exact ⟨r, fun l j a => ⟨(ok l j a).1.trans hS, (ok l j a).2.trans hS⟩⟩

theorem nonblocking_above_half : NonblockingAbove (1 / 2) 1 := by
  apply (nonblocking_above 1).mono <;> norm_num [harmonicSum, sum_range_succ]

end MultirateClos
