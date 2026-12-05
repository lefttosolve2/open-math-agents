import OMAStatements.S_mo_83482
import Mathlib

/-!
The first part is 0 ≠ t for t > 0. For the second take t = δ/2: then z t true = 1 and
z 0 true = 1/2, so the difference has absolute value 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨?_, ?_⟩
  · intro t ht
    show (0 : ℝ) ≠ t
    exact ht.ne
  · intro z h0 h1 δ hδ
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [h1 _ (by linarith) true, h0 true]
    norm_num
