import OMAStatements.S_mo_285463

open Matrix TensorProduct OMA.S_mo_285463
open scoped TensorProduct

private lemma fdiag {X : Type*} [AddCommGroup X] [Module ℂ X] (B : X → X → ℂ)
    (hL : ∀ x y z, B (x + y) z = B x z + B y z) (hR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hiL : ∀ x y, B (Complex.I • x) y = -Complex.I * B x y)
    (hiR : ∀ x y, B x (Complex.I • y) = Complex.I * B x y)
    (h : ∀ x, B x x = 0) (x y : X) : B x y = 0 := by
  have h1 := h (x + y); have h2 := h (x + Complex.I • y)
  simp only [hL, hR, hiL, hiR, h, mul_zero, zero_add, add_zero] at h1 h2
  have e := (mul_eq_zero.mp (by linear_combination h2 : Complex.I * (B x y - B y x) = 0)).resolve_left Complex.I_ne_zero
  linear_combination (h1 + e) / 2

theorem OMA.solution : type_of% @OMA.S_mo_285463.main := by
  refine ⟨fun H K _ _ _ _ B h => sub_eq_zero.mp ?_, ?_⟩
  · let D := B - innerₛₗ ℂ
    have h1 (a a' : H) (b : K) : D (a ⊗ₜ[ℂ] b) (a' ⊗ₜ[ℂ] b) = 0 :=
      fdiag (fun x y => D (x ⊗ₜ[ℂ] b) (y ⊗ₜ[ℂ] b)) (by simp [add_tmul]) (by simp [add_tmul])
        (by simp [← smul_tmul', smul_eq_mul]) (by simp [← smul_tmul', smul_eq_mul])
        (fun x => by simp [D, h, mul_pow]) a a'
    ext a b a' b'
    exact fdiag (fun x y => D (a ⊗ₜ[ℂ] x) (a' ⊗ₜ[ℂ] y)) (by simp [tmul_add]) (by simp [tmul_add])
      (by simp [tmul_smul, smul_eq_mul]) (by simp [tmul_smul, smul_eq_mul]) (h1 a a') b b'
  · let A : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 1 / 2; 0, 1, -(1 / 2), 0; 0, -(1 / 2), 1, 0; 1 / 2, 0, 0, 1]
    have hq (v : Fin 4 → ℝ) : v ⬝ᵥ A *ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + (v 0 * v 3 - v 1 * v 2) := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    refine ⟨A, .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.conjTranspose_apply])
      fun v hv => ?_, fun h => by have e : (1 / 2 : ℝ) = 0 := congrFun₂ h 0 3; norm_num at e,
      fun x y => by rw [hq]; simp [coords, Fin.sum_univ_two]; ring⟩
    have H := (dotProduct_star_self_pos_iff (v := v)).mpr hv
    simp [dotProduct, Fin.sum_univ_four] at H
    rw [show star v = v from rfl, hq]
    nlinarith [sq_nonneg (v 0 + v 3), sq_nonneg (v 1 - v 2)]
