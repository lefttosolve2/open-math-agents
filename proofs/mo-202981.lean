import OMAStatements.S_mo_202981
import Mathlib

-- Problem mo-202981: an exterior power of a primitive matrix need not be primitive.
-- Upstream: statements/mo-202981.lean (declaration OMA.S_mo_202981.main)
--
-- Counterexample from the MathOverflow answer: the 3 x 3 all-ones matrix J is primitive
-- (J itself is positive), but every 2 x 2 minor of J vanishes, so the exterior square of J is
-- the zero matrix. No power of the zero 3 x 3 compound matrix is positive off the diagonal.

namespace OMA.Mo202981

open OMA.S_mo_202981

lemma extPow_ones : extPow 2 (Matrix.of fun (_ : Fin 3) (_ : Fin 3) => (1 : ℝ)) = 0 := by
  ext s t
  simp [extPow, Matrix.det_fin_two]

theorem disproof_main : ¬ ∀ (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), 1 ≤ k → k ≤ n →
      IsPrimitive M → IsPrimitive (extPow k M) := by
  intro h
  have hJ : IsPrimitive (Matrix.of fun (_ : Fin 3) (_ : Fin 3) => (1 : ℝ)) :=
    ⟨1, fun i j => by simp⟩
  obtain ⟨m, hm⟩ := h 3 2 _ (by norm_num) (by norm_num) hJ
  rw [extPow_ones] at hm
  let s : {s : Finset (Fin 3) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let t : {s : Finset (Fin 3) // s.card = 2} := ⟨{0, 2}, by decide⟩
  have hst : s ≠ t := by
    intro e
    have := congrArg Subtype.val e
    simp [s, t] at this
    exact absurd this (by decide)
  have := hm s t
  rcases m with _ | m
  · simp [Matrix.one_apply_ne hst] at this
  · simp at this

end OMA.Mo202981

theorem OMA.solution : type_of% @OMA.S_mo_202981.main := OMA.Mo202981.disproof_main
