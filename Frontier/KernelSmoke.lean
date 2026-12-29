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

@[expose] public section
namespace Frontier

/-- A previously established unrounded certificate is strictly stronger than 81/25. -/
theorem baseline_strictly_below_81_div_25 :
    (10916257337 / 3369504600 : ℚ) < 81 / 25 := by norm_num

/-- A cross-platform replayable statement of the existing rational upper bound. -/
theorem existing_unrounded_symmetric_bound :
    MultirateClos.RearrangeablyNonblocking (10916257337 / 3369504600) :=
  MultirateClos.symmetric_of_profile (by
    intro k n _ hn
    exact MultirateClos.profile_table_bound
      (fun _ => le_trans (by decide : 1 ≤ 2) hn) (fun _ => le_rfl))

end Frontier
