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

public import MultirateClos.Laminar
public import MultirateClos.Profile
public import Mathlib.Data.Fintype.Fin

/-! Prefix refinement on arbitrary pairs of trees. The induction hypothesis is stated
with a universally quantified integer budget, so ceilings compose without any loss. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k : ℕ} {n m : Fin k → ℕ}

theorem prefixProduct_zero (v : Fin k → ℕ) : prefixProduct v 0 = 1 := by
  simp [prefixProduct]

theorem prefixProduct_succ (v : Fin k → ℕ) (l : Fin k) :
    prefixProduct v (l.val + 1) = prefixProduct v l.val * v l := by
  have eq : (univ.filter fun i : Fin k => i.val < l.val + 1) =
      insert l (univ.filter fun i : Fin k => i.val < l.val) := by
    ext i
    simp only [mem_filter, mem_insert, mem_univ, true_and, Fin.ext_iff]
    omega
  unfold prefixProduct
  rw [eq, prod_insert (by simp), mul_comm]

theorem prefixProduct_pos (hm : ∀ l, 1 ≤ m l) (t : ℕ) : 0 < prefixProduct m t := by
  have h := prod_le_prod (s := univ.filter fun l : Fin k => l.val < t)
    (f := fun _ => 1) (g := m) (fun l _ => hm l)
  change 1 ≤ prefixProduct m t
  simpa [prefixProduct] using h

theorem prefixProduct_dvd (n : Fin k → ℕ) {s t : ℕ} (h : s ≤ t) :
    prefixProduct n s ∣ prefixProduct n t := by
  apply prod_dvd_prod_of_subset
  exact fun _ hi => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

theorem prefixProduct_const (k n t : ℕ) (ht : t ≤ k) :
    prefixProduct (fun _ : Fin k => n) t = n ^ t := by
  rw [prefixProduct, prod_const, Fin.card_filter_val_lt, min_eq_right ht]

theorem path_step (c : Choices m) (t : ℕ) :
    path c (t + 1) = if h : t < k then path c t ++ [(c ⟨t, h⟩).val] else path c t := rfl

theorem path_succ (c : Choices m) (l : Fin k) :
    path c (l.val + 1) = path c l.val ++ [(c l).val] := by simp [path_step, l.isLt]

theorem path_same {a b : Choices m} (t : ℕ) (h : ∀ l : Fin k, l.val < t → a l = b l) :
    path a t = path b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun l hl => h l (Nat.lt_succ_of_lt hl))
    by_cases ht : t < k
    · simp only [path_step, ht, ↓reduceDIte, prev, h ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · simp only [path_step, ht, ↓reduceDIte, prev]

variable {E : Type} [DecidableEq E] [Fintype E]

/-- All prefix cells are rounded up at most once, even after many refinements. -/
def Quota (H : Finset (Finset E)) (r : E → Choices m) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ s ∈ H, ∀ (p : List ℕ) (a : ℕ), #s ≤ prefixProduct m t * a →
    #(s.filter fun e => path (r e) t = p) ≤ a

theorem restricted_fair {F G : Finset (Finset E)} (hf : Nested F) (hg : Nested G)
    {b : ℕ} (hb : 0 < b) (P : E → Prop) [DecidablePred P] :
    ∃ c : E → Fin b, ∀ s ∈ F ∪ G, Fair (s.filter P) c := by
  let u := univ.filter P
  obtain ⟨c, hc⟩ := fair_coloring (hf.restrict u Function.injective_id)
    (hg.restrict u Function.injective_id) hb
  refine ⟨c, ?_⟩
  intro s hs
  have eq : s.filter P = (s ∩ u).image id := by ext; simp [u]
  rw [eq]
  apply hc
  rcases mem_union.mp hs with l | r
  · exact mem_union_left _ (mem_image_of_mem (fun s => (s ∩ u).image id) l)
  · exact mem_union_right _ (mem_image_of_mem (fun s => (s ∩ u).image id) r)

/-- The two trees can change at each level. In each cell, the integer budget of a
child prefix depends only on its *own* parent. -/
def Advances (H : Fin k → Finset (Finset E)) (r : E → Choices m) (T : ℕ) : Prop :=
  ∀ l : Fin k, l.val < T → ∀ s ∈ H l, ∀ (q : List ℕ) (a : ℕ),
    #(s.filter fun e => path (r e) l.val = q) ≤ m l * a →
    ∀ j : Fin (m l), #(s.filter fun e => path (r e) (l.val + 1) = q ++ [j.val]) ≤ a

theorem refine_layers {F G : Fin k → Finset (Finset E)} (hf : ∀ l, Nested (F l))
    (hg : ∀ l, Nested (G l)) (hm : ∀ i, 1 ≤ m i) (T : ℕ) (hT : T ≤ k) :
    ∃ r : E → Choices m, Advances (fun l => F l ∪ G l) r T := by
  induction T with
  | zero => exact ⟨fun _ l => ⟨0, hm l⟩, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ t ih =>
    let l : Fin k := ⟨t, hT⟩
    obtain ⟨r, hr⟩ := ih (by omega)
    choose c hc using fun p : List ℕ =>
      restricted_fair (hf l) (hg l) (hm l) (fun e => path (r e) t = p)
    let d (e : E) : Choices m := Function.update (r e) l (c (path (r e) t) e)
    have early (e : E) (u : ℕ) (hu : u ≤ t) : path (d e) u = path (r e) u := by
      apply path_same
      intro i hi
      exact Function.update_of_ne (show i ≠ l from fun h => by subst i; exact (not_lt_of_ge hu) hi)
        _ _
    have late (e : E) : path (d e) (t + 1) = path (r e) t ++ [(c (path (r e) t) e).val] := by
      rw [path_succ (d e) l, early e t le_rfl]
      simp only [d, Function.update_self]
    refine ⟨d, ?_⟩
    intro u hu s hs q a ha j
    by_cases h : u.val < t
    · simp_rw [fun e => early e u.val h.le] at ha
      simp_rw [fun e => early e (u.val + 1) h]
      exact hr u h s hs q a ha j
    have eq : u = l := Fin.ext (show u.val = t by omega)
    subst u
    simp_rw [fun e => early e l.val le_rfl] at ha
    change #(s.filter fun e => path (d e) (t + 1) = q ++ [j.val]) ≤ a
    simp_rw [late]
    have split : (s.filter fun e => path (r e) t ++ [(c (path (r e) t) e).val] = q ++ [j.val]) =
        ((s.filter fun e => path (r e) t = q).filter fun e => c q e = j) := by
      ext e
      simp only [mem_filter, ← List.concat_eq_append, List.concat_inj, Fin.ext_iff]
      by_cases pe : path (r e) t = q <;> simp [pe]
    rw [split]
    exact (hc q s hs).ceiling j a ha

omit [DecidableEq E] [Fintype E] in
theorem Advances.all {H : Fin k → Finset (Finset E)} {r : E → Choices m} {T : ℕ}
    (h : Advances H r T) (l : Fin k) (hl : l.val < T) (s : Finset E) (hs : s ∈ H l)
    (a : ℕ) (ha : ∀ q, #(s.filter fun e => path (r e) l.val = q) ≤ m l * a) (p : List ℕ) :
    #(s.filter fun e => path (r e) (l.val + 1) = p) ≤ a := by
  by_cases endPath : ∃ (q : List ℕ) (j : Fin (m l)), p = q ++ [j.val]
  · obtain ⟨q, j, rfl⟩ := endPath
    exact h l hl s hs q a (ha q) j
  · have impossible (e : E) : path (r e) (l.val + 1) ≠ p :=
      fun eq => endPath ⟨_, _, eq.symm.trans (path_succ (r e) l)⟩
    simp [impossible]

omit [DecidableEq E] [Fintype E] in
theorem Advances.budget {H : Fin k → Finset (Finset E)} {r : E → Choices m} {T : ℕ}
    (h : Advances H r T) {s : Finset E} {t : ℕ} (ht : t ≤ T) (hk : t ≤ k)
    (hs : ∀ l : Fin k, l.val < t → s ∈ H l) (a : ℕ) (ha : #s ≤ prefixProduct m t * a) :
    ∀ p, #(s.filter fun e => path (r e) t = p) ≤ a := by
  induction t generalizing a with
  | zero =>
    rw [prefixProduct_zero, one_mul] at ha
    exact fun _ => (card_filter_le _ _).trans ha
  | succ t ih =>
    let l : Fin k := ⟨t, hk⟩
    apply h.all l ht s (hs l (Nat.lt_succ_self t)) a
    rw [prefixProduct_succ m l, Nat.mul_assoc] at ha
    exact ih (by omega) (by omega) (fun i hi => hs i (Nat.lt_succ_of_lt hi)) _ ha

/-- A constant pair of trees gives simultaneous integer quotas at every prefix. -/
theorem refine_trees {F G : Finset (Finset E)} (hf : Nested F) (hg : Nested G)
    (hm : ∀ i, 1 ≤ m i) (T : ℕ) (hT : T ≤ k) :
    ∃ r : E → Choices m, Quota (F ∪ G) r T := by
  obtain ⟨r, h⟩ := refine_layers (fun _ => hf) (fun _ => hg) hm T hT
  exact ⟨r, fun _ ht _ hs p a ha => h.budget ht (ht.trans hT) (fun _ _ => hs) a ha p⟩

/-- Any positive shift works for exact ceilings, in particular both `1` and `2`. -/
theorem shifted_ceiling {s t M : ℕ} (h : ∀ a, s ≤ M * a → t ≤ a) (hM : 0 < M)
    (z : ℕ) (hz : 0 < z) : (t - z) * M ≤ s - z := by
  by_cases small : t ≤ z
  · simp [Nat.sub_eq_zero_of_le small]
  have strict : M * (t - 1) < s := lt_of_not_ge (fun hg => by have := h (t - 1) hg; omega)
  have pos := Nat.mul_le_mul_right (z - 1) (show 1 ≤ M from hM)
  rw [one_mul] at pos
  rw [show t - 1 = (t - z) + (z - 1) by omega, mul_add, mul_comm M (t - z)] at strict
  omega

end MultirateClos
