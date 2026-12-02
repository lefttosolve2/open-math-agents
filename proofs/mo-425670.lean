import OMAStatements.S_mo_425670
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_425670

private lemma mulVecLin_fromRows_one_inj {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Function.Injective (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin := by
  intro x y hxy
  ext i
  have hi := congr_fun hxy (Sum.inl i)
  simpa [Matrix.mulVecLin_apply, Matrix.fromRows_apply_inl] using hi

theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  constructor
  · rw [colSpace, LinearMap.finrank_range_of_inj (mulVecLin_fromRows_one_inj A),
      Module.finrank_fin_fun]
  · intro hAB
    ext i j
    have hmem : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin (Pi.single j 1) ∈
        colSpace B := by
      rw [← hAB]
      exact ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨x, hx⟩
    have hx_eq : x = Pi.single j 1 := by
      ext l
      have hl := congr_fun hx (Sum.inl l)
      simpa [Matrix.mulVecLin_apply, Matrix.fromRows_apply_inl, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hl
    subst hx_eq
    have hi := congr_fun hx (Sum.inr i)
    simpa [Matrix.mulVecLin_apply, Matrix.fromRows_apply_inr, Matrix.mulVec_single] using hi.symm
