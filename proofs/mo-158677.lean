import OMAStatements.S_mo_158677
import Mathlib

/-!
Constants are invariant. Conversely, SL₂ acts transitively on nonzero vectors, so an invariant f
takes the value c := f(1, 0) at every nonzero vector. Then X 0 * (f - C c) vanishes everywhere, hence
is zero (k is infinite), and since X 0 ≠ 0 in the domain MvPolynomial (Fin 2) k, f = C c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158677.main := by
  intro k _ _ _ _ _ f
  constructor
  · intro hinv
    refine ⟨MvPolynomial.eval ![1, 0] f, ?_⟩
    have key : ∀ (v : Fin 2 → k) (A : Matrix (Fin 2) (Fin 2) k), A.det = 1 →
        A.mulVec ![1, 0] = v → MvPolynomial.eval v f = MvPolynomial.eval ![1, 0] f := by
      intro v A hA hv
      rw [← hv]
      exact hinv A hA _
    have step1 : ∀ v : Fin 2 → k, v ≠ 0 →
        MvPolynomial.eval v f = MvPolynomial.eval ![1, 0] f := by
      intro v hv
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          funext i
          fin_cases i
          · exact h0
          · exact h1
        apply key v !![v 0, -(v 1)⁻¹; v 1, 0]
        · rw [Matrix.det_fin_two_of]
          linear_combination inv_mul_cancel₀ h1
        · funext i
          fin_cases i <;> simp
      · apply key v !![v 0, 0; v 1, (v 0)⁻¹]
        · rw [Matrix.det_fin_two_of]
          linear_combination mul_inv_cancel₀ h0
        · funext i
          fin_cases i <;> simp
    have hg : MvPolynomial.X 0 * (f - MvPolynomial.C (MvPolynomial.eval ![1, 0] f)) = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero]
      by_cases hx0 : x 0 = 0
      · rw [hx0, zero_mul]
      · rw [step1 x (fun h => hx0 (congrFun h 0)), sub_self, mul_zero]
    rcases mul_eq_zero.mp hg with h | h
    · exact absurd h (MvPolynomial.X_ne_zero 0)
    · exact sub_eq_zero.mp h
  · rintro ⟨c, rfl⟩ A _ v
    simp
