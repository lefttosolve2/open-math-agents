import OMAReductions.R_mo_412276_R1
import Mathlib

/-!
Step `mo-412276.R1.H1`.

Collatz from a power of three, exponents `x ≤ 60`: for every such `x` the number of
iterations `j` needed to reach `1` from `3 ^ x` is exhibited explicitly and the whole
iterate `T^[j] (3 ^ x)` is evaluated by `decide` (at most 752 steps, all arithmetic in `ℕ`).
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_mo_412276_R1.H1 := by
  intro x hx
  interval_cases x
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨111, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨96, by decide⟩
  · exact ⟨33, by decide⟩
  · exact ⟨76, by decide⟩
  · exact ⟨75, by decide⟩
  · exact ⟨43, by decide⟩
  · exact ⟨135, by decide⟩
  · exact ⟨134, by decide⟩
  · exact ⟨133, by decide⟩
  · exact ⟨132, by decide⟩
  · exact ⟨144, by decide⟩
  · exact ⟨205, by decide⟩
  · exact ⟨129, by decide⟩
  · exact ⟨190, by decide⟩
  · exact ⟨140, by decide⟩
  · exact ⟨95, by decide⟩
  · exact ⟨94, by decide⟩
  · exact ⟨261, by decide⟩
  · exact ⟨428, by decide⟩
  · exact ⟨91, by decide⟩
  · exact ⟨258, by decide⟩
  · exact ⟨394, by decide⟩
  · exact ⟨331, by decide⟩
  · exact ⟨255, by decide⟩
  · exact ⟨254, by decide⟩
  · exact ⟨390, by decide⟩
  · exact ⟨389, by decide⟩
  · exact ⟨388, by decide⟩
  · exact ⟨462, by decide⟩
  · exact ⟨461, by decide⟩
  · exact ⟨460, by decide⟩
  · exact ⟨459, by decide⟩
  · exact ⟨458, by decide⟩
  · exact ⟨457, by decide⟩
  · exact ⟨456, by decide⟩
  · exact ⟨455, by decide⟩
  · exact ⟨454, by decide⟩
  · exact ⟨453, by decide⟩
  · exact ⟨501, by decide⟩
  · exact ⟨500, by decide⟩
  · exact ⟨450, by decide⟩
  · exact ⟨498, by decide⟩
  · exact ⟨497, by decide⟩
  · exact ⟨752, by decide⟩
  · exact ⟨495, by decide⟩
  · exact ⟨494, by decide⟩
  · exact ⟨493, by decide⟩
  · exact ⟨748, by decide⟩
  · exact ⟨491, by decide⟩
  · exact ⟨746, by decide⟩
  · exact ⟨489, by decide⟩
  · exact ⟨488, by decide⟩
  · exact ⟨487, by decide⟩
  · exact ⟨742, by decide⟩
  · exact ⟨741, by decide⟩
  · exact ⟨740, by decide⟩
  · exact ⟨739, by decide⟩
