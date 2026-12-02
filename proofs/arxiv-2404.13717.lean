import OMAStatements.S_arxiv_2404_13717
import Mathlib

open OMA.S_arxiv_2404_13717

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; funext i; fin_cases i <;> simp [R]
  · intro x; funext i; fin_cases i <;> simp [R, F]
  · intro x
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
    have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
    have hd := (((((h0.pow 2).const_smul (1 / 2 : ℝ)).sub
      ((h0.pow 3).const_smul (1 / 3 : ℝ))).sub
      ((h1.pow 2).const_smul (η / 2))).add (h1.mul h3)).sub ((h2.pow 2).const_smul (1 / 2 : ℝ))
    have hH : HasFDerivAt (H η) _ x := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [H, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul])
    rw [hH.fderiv]
    simp [F]
    ring
  · intro x
    constructor
    · intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      simp [F] at e0 e1 e2 e3
      rw [e1] at e3
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by
        have : x 0 * (x 0 - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · left; exact h
        · right; linarith
      rcases hx0 with h | h
      · left; funext i; fin_cases i <;> simp [h, e0, e1, e2]
      · right; funext i; fin_cases i <;> simp [h, e0, e1, e2]
    · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [F]
  · norm_num [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
