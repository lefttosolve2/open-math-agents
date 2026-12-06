import OMAStatements.S_mo_352320
import Mathlib

/-!
For `s = 0` the generators are `X` and `X + 0 = X`. For `s ≠ 0` the ideal contains
`(X + C s) - X = C s`, a unit, so it is the whole ring.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [OMA.S_mo_352320.fiber, map_zero, add_zero, Set.pair_eq_singleton]
  · have h1 : (X + C s : ℚ[X]) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have h2 : (X : ℚ[X]) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h3 := Ideal.sub_mem _ h1 h2
    rw [add_sub_cancel_left] at h3
    exact Ideal.eq_top_of_isUnit_mem _ h3 (isUnit_C.2 (Ne.isUnit hs))
