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

public import MultirateClos.Palettes

/-! Unit capacity with no restriction on peak rate other than the port constraint.
First route rates above a half with one request per link. On a second palette route
rates in `(1/4,1/2]` with at most two per link. Reuse all colors for the small requests,
which are then strictly nonblocking. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d N inner : ℕ} {n m : Fin k → ℕ} {x y : Fin d → Fin N} {v : Fin d → ℚ}

theorem install_quarters (hn : ∀ l, 1 ≤ n l) (width : ∀ l, 5 * n l ≤ 2 * m l)
    (hv : ∀ e, 0 < v e ∧ v e ≤ 1) (valid : PortAdmissible x y v) :
    let s := univ.filter fun e => 1 / 4 < v e
    ∃ r : Fin d → Choices m, Fits n x v r s ∧ Fits n y v r s := by
  intro s
  let H := univ.filter fun e => 1 / 2 < v e
  let B (l) := m l - n l
  have hb (l) : 3 * n l ≤ 2 * B l := by unfold B; have := width l; omega
  have pos (l) : 1 ≤ B l := by have := hb l; have := hn l; omega
  have pal : Palettes n B m := by
    intro l
    have h := width l
    unfold B
    split_ifs <;> omega
  have exp : PrefixExpansion n B (3 / 2) := by
    apply stage_expansion (by norm_num)
    intro l
    have h : (3 : ℚ) * n l ≤ 2 * B l := by exact_mod_cast hb l
    linarith
  have space (l : Fin k) : prefixProduct n (l.val + 1) * 3 ≤ prefixProduct B (l.val + 1) * 2 := by
    have h : (prefixProduct n (l.val + 1) : ℚ) * 3 ≤ prefixProduct B (l.val + 1) * 2 := by
      linarith [exp l]
    exact_mod_cast h
  have heavy (e) (he : e ∈ s ∩ H) : 1 / 2 < v e ∧ v e ≤ 1 :=
    ⟨(mem_filter.mp (mem_inter.mp he).2).2, (hv e).2⟩
  have medium (e) (he : e ∈ s \ H) : 1 / 4 < v e ∧ v e ≤ 1 / 2 := by
    obtain ⟨hs, no⟩ := mem_sdiff.mp he
    exact ⟨(mem_filter.mp hs).2, le_of_not_gt (fun g => no (mem_filter.mpr ⟨mem_univ e, g⟩))⟩
  have p (e) := (hv e).1
  obtain ⟨r, hx, hy⟩ := degree_routes (D := 1) (J := 1) hn hn (fun _ => le_rfl) p valid
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) heavy
  obtain ⟨z, mx, my⟩ := degree_routes hn pos space p valid
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) medium
  exact ⟨_, merge_fits pal p hx mx, merge_fits pal p hy my⟩

/-- Integer version with roundings retained. -/
theorem unit_rounded (hn : ∀ l, 1 ≤ n l) (head : ∀ l, 5 * n l ≤ 2 * m l)
    (tail : ∀ l, 2 * ((4 * n l + 2) / 3) ≤ m l + 1) : ProfileNonblocking n m inner 1 1 := by
  intro d x y v hv valid
  have hm (l) : 1 ≤ m l := by have := head l; have := hn l; omega
  let s := univ.filter fun e => 1 / 4 < v e
  obtain ⟨r, hx, hy⟩ := install_quarters hn head hv valid
  have wide (e : Fin d) (he : e ∉ s) (l : Fin k) :
      ∃ D : ℕ, (n l : ℚ) ≤ D * (1 - v e) ∧ 2 * D ≤ m l + 1 := by
    let D := (4 * n l + 2) / 3
    refine ⟨D, ?_, tail l⟩
    have small : v e ≤ 1 / 4 := le_of_not_gt fun g => he (mem_filter.mpr ⟨mem_univ e, g⟩)
    have ht : (4 : ℚ) * n l ≤ 3 * D := by exact_mod_cast (show 4 * n l ≤ 3 * D by unfold D; omega)
    nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℚ) D)]
  obtain ⟨c, _, fx, fy⟩ := fill_routes hn hm hv valid hx hy wide univ
  rw [show s ∪ univ = univ by ext; simp] at fx fy
  exact ⟨c, fun l a p => ⟨fx l a p, fy l a p⟩⟩

/-- A uniform `8/3` space factor, without any rate cutoff or speedup. -/
theorem unit_eight_thirds (hn : ∀ l, 1 ≤ n l) (exp : ∀ l, 8 * n l ≤ 3 * m l) :
    ProfileNonblocking n m inner 1 1 := by
  apply unit_rounded hn
  · intro l; have := exp l; omega
  · intro l; have := exp l; omega

end MultirateClos
