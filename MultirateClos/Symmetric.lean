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

public import MultirateClos.PaidRouting

/-! Recover the original symmetric model, including its separate last-color index,
from the heterogeneous model. No change to the original network predicate is needed. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {n k d : ℕ} {S : ℚ}

theorem path_constant (c : Fin k → Fin n) (t : ℕ) :
    path (m := fun _ : Fin k => n) c t = (subnetworkPath c t).map Fin.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < k <;> simp [path_step, subnetworkPath, ht, ih]

theorem link_constant (x : Fin d → Fin (n ^ (k + 1))) (r : Fin d → Fin k → Fin n)
    (l : Fin k) (j : Fin n) (p : List (Fin n)) (a : ℕ) :
    (univ.filter fun e => stageCrossbar (x e).val (r e) l = (p, a) ∧ r e l = j) =
    link (fun _ : Fin k => n) (m := fun _ => n) x r l a ((p ++ [j]).map Fin.val) := by
  ext e
  simp only [link, mem_filter, mem_univ, true_and, prefixProduct_const k n _ l.isLt,
    path_constant, List.map_inj_right (fun _ _ eq => Fin.ext eq), subnetworkPath_succ _ _ l.isLt,
    ← List.concat_eq_append, List.concat_inj, stageCrossbar, Prod.mk.injEq]
  tauto

theorem symmetric_of_profile
    (h : ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
      ProfileNonblocking (fun _ : Fin k => n) (fun _ => n) n 1 S) :
    RearrangeablyNonblocking S := by
  intro k n hk hn d x y v hv valid
  have prof := h k n hk hn
  unfold ProfileNonblocking at prof
  rw [prod_const, card_fin, ← pow_succ'] at prof
  obtain ⟨r, ok⟩ := prof d x y v hv valid
  refine ⟨r, ?_⟩
  rintro l j ⟨p, a⟩
  rw [link_constant, link_constant]
  exact ok l a _

theorem symmetric_81_div_25 : RearrangeablyNonblocking (81 / 25) := by
  apply symmetric_of_profile
  intro k n _ hn
  exact profile_81_div_25 (fun _ => le_trans (by decide : 1 ≤ 2) hn) (fun _ => le_rfl)

theorem RearrangeablyNonblocking.mono (h : RearrangeablyNonblocking S) {T : ℚ} (hst : S ≤ T) :
    RearrangeablyNonblocking T := by
  intro k n hk hn d x y v hv valid
  obtain ⟨r, ok⟩ := h k n hk hn d x y v hv valid
  exact ⟨r, fun l j a => ⟨(ok l j a).1.trans hst, (ok l j a).2.trans hst⟩⟩

end MultirateClos
