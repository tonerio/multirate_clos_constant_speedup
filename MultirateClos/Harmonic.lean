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

public import MultirateClos.Expansion
public import MultirateClos.Ranks

/-! Clip rather than remove the large requests. The geometric account pays for the
first third of *every* request, including requests above a half. Local ranks within
its top label then pay at most `1/2 + 2·(1/2 - 1/3) = 5/6` for the excess. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d N inner : ℕ} {n m : Fin k → ℕ} {q : ℚ}
  {x : Fin d → Fin N} {v : Fin d → ℚ} {w : Fin d → ℕ}

theorem port_rank (hv : ∀ e, 0 < v e) (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (w : Fin d → ℕ) (i : ℕ) {θ : ℚ} {D : ℕ} (ht : 0 ≤ θ) (hd : 1 ≤ ((D : ℚ) + 1) * θ) :
    PortRank x w v i θ D := by
  intro b
  let s := above x w v 1 b i θ
  change #s ≤ D
  by_contra! bad
  have ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨e, he⟩ := ne
  have key (g : Fin d) (hg : g ∈ s) : (x g).val = b := by
    simpa only [Nat.div_one] using
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).1).2
  have sub : s ⊆ univ.filter fun g => x g = x e := fun g hg => mem_filter.mpr
    ⟨mem_univ _, Fin.ext ((key g hg).trans (key e he).symm)⟩
  have low : (#s : ℚ) * θ < s.sum v := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty ⟨e, he⟩ fun g hg => (mem_filter.mp hg).2
  have high := (sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => (hv g).le)).trans (valid (x e))
  have size : (D : ℚ) + 1 ≤ #s := by exact_mod_cast bad
  exact (not_lt_of_ge (high.trans (hd.trans (mul_le_mul_of_nonneg_right size ht)))) low

def clipped (v : Fin d → ℚ) (e : Fin d) : ℚ := min (v e) (1 / 3)

theorem clip_round (hv : ∀ e, 0 < v e) (hq : 0 < q) (hq' : q < 1) :
    ∃ w, Rounded (clipped v) w (1 / 3) q ∧ ∀ e, 1 / 3 < v e → w e = 0 := by
  have pick (e : Fin d) : ∃ i, (clipped v e ≤ scale (1 / 3) q i ∧
      scale (1 / 3) q i * q < clipped v e) ∧ (1 / 3 < v e → i = 0) := by
    by_cases h : 1 / 3 < v e
    · refine ⟨0, ?_, fun _ => rfl⟩
      simp only [clipped, min_eq_right h.le, scale, pow_zero, mul_one]
      constructor <;> linarith
    · obtain ⟨i, hi⟩ := scale_bucket (B := 1 / 3) (by norm_num) hq hq'
        (lt_min (hv e) (by norm_num)) (min_le_right _ _)
      exact ⟨i, hi, fun he => (h he).elim⟩
  choose w hw zero using pick
  exact ⟨w, hw, zero⟩

theorem clip_excess (s : Finset (Fin d)) (hv : ∀ e, v e ≤ 1)
    (one : #(s.filter fun e => 1 / 2 < v e) ≤ 1)
    (two : #(s.filter fun e => 1 / 3 < v e) ≤ 2) : s.sum v ≤ s.sum (clipped v) + 5 / 6 := by
  have point (e : Fin d) : v e ≤ clipped v e + (if 1 / 2 < v e then 1 / 2 else 0) +
      (if 1 / 3 < v e then 1 / 6 else 0) := by
    unfold clipped
    split_ifs <;> rw [min_def] <;> split <;> linarith [hv e]
  have h := sum_le_sum (s := s) (fun e _ => point e)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  have o : (#(s.filter fun e => 1 / 2 < v e) : ℚ) ≤ 1 := by exact_mod_cast one
  have t : (#(s.filter fun e => 1 / 3 < v e) : ℚ) ≤ 2 := by exact_mod_cast two
  linarith

theorem ranked_load {r : Fin d → Choices m} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hq : 0 < q) (hq' : q < 1) (hw : Rounded (clipped v) w (1 / 3) q)
    (zero : ∀ e, 1 / 3 < v e → w e = 0) (hv : ∀ e, 0 < v e ∧ v e ≤ 1)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1) (h : Ranked n x w v r)
    (l : Fin k) (a : ℕ) (p : List ℕ) :
    (link n x r l a p).sum v ≤ 1 / q + (1 / 3) / (1 - q) + 5 / 6 := by
  have ranks (θ : ℚ) (D : ℕ) (ht : 1 / 3 ≤ θ) (hd : 1 ≤ ((D : ℚ) + 1) * θ) :
      #((link n x r l a p).filter fun e => θ < v e) ≤ D := by
    have pos : 0 ≤ θ := by linarith
    have b := h.2 l a p 0 θ D pos (port_rank (fun e => (hv e).1) valid w 0 pos hd)
    apply le_trans _ b
    apply card_le_card
    intro e he
    obtain ⟨he, gt⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he, zero e (ht.trans_lt gt)⟩, gt⟩
  apply (clip_excess _ (fun e => (hv e).2) (ranks _ 1 (by norm_num) (by norm_num))
    (ranks _ 2 le_rfl (by norm_num))).trans
  apply add_le_add_left
  have valid' (j : Fin N) : (univ.filter fun e => x e = j).sum (clipped v) ≤ 1 :=
    (sum_le_sum (fun _ _ => min_le_left _ _)).trans (valid j)
  simpa only [one_mul] using quota_load hn (fun i => (hn i).trans (hm i)) zero_lt_one
    (noncontracting hm) (by norm_num) hq hq' hw valid' h.1 l a p

/-- Joint harmonic and geometric estimate for every rational ratio. -/
theorem harmonic_profile (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner 1 (1 / q + (1 / 3) / (1 - q) + 5 / 6) := by
  intro d x y v hv valid
  obtain ⟨w, hw, zero⟩ := clip_round (fun e => (hv e).1) hq hq'
  obtain ⟨r, hx, hy⟩ := route_ranked hn hm x y w (fun e => (hv e).1)
  exact ⟨r, fun l a p => ⟨ranked_load hn hm hq hq' hw zero hv valid.1 hx l a p,
    ranked_load hn hm hq hq' hw zero hv valid.2 hy l a p⟩⟩

/-- The whole rational upper ray with endpoint `13/6 + 2/√3`. -/
theorem harmonic_ray (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) {S : ℚ}
    (hs : 13 / 6 < S) (sq : 4 / 3 ≤ (S - 13 / 6) ^ 2) : ProfileNonblocking n m inner 1 S := by
  let u := (S - 13 / 6) / 2
  have hu : 0 < u := by unfold u; linarith
  have us : 1 / 3 ≤ u ^ 2 := by unfold u; nlinarith
  let t := 1 / (1 + u)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  apply (harmonic_profile hn hm ht ht').weaken le_rfl
  have eq : 1 / t + (1 / 3) / (1 - t) + 5 / 6 = 13 / 6 + u + (1 / 3) / u := by
    unfold t
    have den : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp; ring
    rw [den]
    field_simp
    ring
  rw [eq]
  have div := (div_le_iff₀ hu).mpr (show 1 / 3 ≤ u * u by simpa [pow_two] using us)
  have val : S = 13 / 6 + 2 * u := by unfold u; ring
  linarith

/-- A small rational certificate within four ten-millionths of the envelope. -/
theorem profile_1943_div_585 (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (1943 / 585) :=
  harmonic_ray hn hm (by norm_num) (by norm_num)

end MultirateClos
