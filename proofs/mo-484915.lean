import OMAStatements.S_mo_484915
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484915.main) := by
  intro h
  have hadj2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.adjugate.adjugate = A := by
    intro A
    rw [adjugate_fin_two, adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let s : Matrix (Fin 2) (Fin 2) ℂ ≃+* (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    { toFun := fun A => MulOpposite.op A.adjugate
      invFun := fun B => B.unop.adjugate
      left_inv := fun A => by simp [hadj2]
      right_inv := fun B => by simp [hadj2]
      map_mul' := fun A B => by simp [adjugate_mul_distrib]
      map_add' := fun A B => by
        apply MulOpposite.unop_injective
        simp only [MulOpposite.unop_op, MulOpposite.unop_add]
        rw [adjugate_fin_two, adjugate_fin_two, adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  have hs : ∀ A, MulOpposite.unop (s A) = A.adjugate := fun A => rfl
  have hz : ∃ z : ℂ, (∀ d : ℂ, z * d = d * z) ∧ z ∉ Set.range (algebraMap ℝ ℂ) := by
    refine ⟨Complex.I, fun d => mul_comm _ _, ?_⟩
    rintro ⟨r, hr⟩
    have := congrArg Complex.im hr
    simp at this
  have hinv : Function.Involutive (fun a => MulOpposite.unop (s a)) := fun a => by
    simp only [hs]; exact hadj2 a
  have hk : ∀ k : ℝ, MulOpposite.unop (s (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) k)) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) ((RingEquiv.refl ℝ) k) := by
    intro k
    rw [hs, adjugate_fin_two]
    simp only [algebraMap_eq_diagonal, RingEquiv.refl_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
  obtain ⟨t, e, -, -, heq⟩ := h ℝ ℂ (RingEquiv.refl ℝ) (fun _ => rfl) hz 2 two_pos s hinv hk
  let D0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let P := e.symm D0
  have heP : e P = D0 := e.apply_symm_apply D0
  have hE : e P.adjugate = D0 := by
    ext i j
    have := heq P i j
    rw [hs] at this
    rw [this, heP]
    fin_cases i <;> fin_cases j <;> simp [D0]
  have hadjP : P.adjugate = P := e.injective (hE.trans heP.symm)
  have h01 : P 0 1 = 0 := by
    have := congrArg (· 0 1) hadjP
    simp [adjugate_fin_two] at this
    exact neg_eq_self.1 this
  have h10 : P 1 0 = 0 := by
    have := congrArg (· 1 0) hadjP
    simp [adjugate_fin_two] at this
    exact neg_eq_self.1 this
  have h11 : P 1 1 = P 0 0 := by
    have := congrArg (· 0 0) hadjP
    simpa [adjugate_fin_two] using this
  have hPP : P * P = P := by
    have hD : D0 * D0 = D0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D0]
    show e.symm D0 * e.symm D0 = e.symm D0
    rw [← map_mul, hD]
  have hc : P 0 0 * P 0 0 = P 0 0 := by
    have := congrArg (· 0 0) hPP
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using this
  have hc' : P 0 0 = 0 ∨ P 0 0 = 1 := by
    have : P 0 0 * (P 0 0 - 1) = 0 := by rw [mul_sub, hc]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases hc' with hc0 | hc1
  · have hP0 : P = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, hc0]
    have := congrArg (· 0 0) heP
    simp [hP0, D0] at this
  · have hP1 : P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, hc1]
    have := congrArg (· 1 1) heP
    simp [hP1, D0] at this
