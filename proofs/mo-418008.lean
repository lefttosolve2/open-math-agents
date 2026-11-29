import OMAStatements.S_mo_418008
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Proof of the symmetric recurrence for MacMahon's triple product `OMA.S_mo_418008.boxed`.

Part 1 follows directly from empty products over `Finset.range 0`.
Part 2 factors out the last slice `i = r` from each `boxed (r + 1) _ _` term, then expands the
resulting 2D products over `s + 1` and `t + 1` to expose the single corner factor
`((r : ℚ) + s + t + 2) / ((r : ℚ) + s + t + 1)`.
-/

namespace OMA.P_mo_418008

open OMA.S_mo_418008

private lemma boxed_succ_left (r s t : ℕ) :
    boxed (r + 1) s t =
      boxed r s t *
        ∏ j ∈ Finset.range s, ∏ k ∈ Finset.range t,
          ((r : ℚ) + j + k + 2) / ((r : ℚ) + j + k + 1) := by
  simp only [boxed, Finset.prod_range_succ]

end OMA.P_mo_418008

theorem OMA.solution : type_of% @OMA.S_mo_418008.main := by
  refine ⟨fun r s => by simp [OMA.S_mo_418008.boxed], fun r s t => ?_⟩
  rw [OMA.P_mo_418008.boxed_succ_left r (s + 1) (t + 1),
    OMA.P_mo_418008.boxed_succ_left r s t,
    OMA.P_mo_418008.boxed_succ_left r (s + 1) t,
    OMA.P_mo_418008.boxed_succ_left r s (t + 1)]
  simp only [Finset.prod_range_succ, Finset.prod_mul_distrib]
  have hne : ((r : ℚ) + s + t + 1) ≠ 0 := by positivity
  field_simp [hne]
