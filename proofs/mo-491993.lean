import OMAStatements.S_mo_491993

open OMA.S_mo_491993
open scoped Matrix Matrix.Norms.L2Operator

private abbrev CounterexampleAlgebra := Matrix (Fin 2) (Fin 2) ℂ

set_option maxHeartbeats 600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491993.main) := by
  intro h
  let U : CounterexampleAlgebra := !![1, 0; 0, -1]
  have hUstar : star U = U := by
    apply Matrix.ext
    intro i j
    rw [Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> norm_num [U]
  have hU₂ : U * U = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [U]
  have hunit : U ∈ unitary CounterexampleAlgebra := by
    rw [Unitary.mem_iff]
    exact ⟨by rw [hUstar, hU₂], by rw [hUstar, hU₂]⟩
  let s : CounterexampleAlgebra → CounterexampleAlgebra := fun a => U * star a * U
  have hinv (a : CounterexampleAlgebra) : s (s a) = a := by
    simp only [s, star_mul, hUstar, star_star]
    rw [← mul_assoc U U, hU₂, one_mul, mul_assoc a U U, hU₂, mul_one]
  have hsmul (z : ℂ) (a : CounterexampleAlgebra) : s (z • a) = star z • s a := by
    simp [s, star_smul]
  have hgood : IsBanachInvolution s := by
    refine ⟨by dsimp [s]; fun_prop, hinv, ?_, hsmul, ?_⟩
    · intro a b
      simp [s, mul_add, add_mul]
    · intro a b
      simp only [s, star_mul]
      simp only [mul_assoc]
      rw [← mul_assoc U U, hU₂, one_mul]
  have hsone : s 1 = 1 := by simp [s, hU₂]
  have normU (a : CounterexampleAlgebra) : ‖U * a‖ = ‖a‖ := CStarRing.norm_mem_unitary_mul a hunit
  have hS : HasSandwiches s := by
    intro a
    by_cases ha : a = 0
    · subst a
      exact ⟨1, 1, by simp [s]⟩
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let r : ℂ := (‖a‖⁻¹ : ℝ)
    have hr : star r = r := by simp [r]
    have hnr : ‖r‖ = ‖a‖⁻¹ := by simp [r]
    refine ⟨r • (U * a), 1, ?_, norm_one, ?_, ?_⟩
    · rw [norm_smul, hnr, normU, inv_mul_cancel₀ hna.ne']
    · rw [hsone, one_mul, mul_one, hsmul, hr, mul_smul_comm, smul_mul_assoc]
      congr 1
      simp only [s, star_mul, hUstar]
      simp only [mul_assoc]
      try rw [← mul_assoc U U, hU₂, one_mul]
    · rw [mul_one, hsmul, hr, smul_mul_assoc, norm_smul, hnr]
      have he : s (U * a) * a = U * (star a * a) := by
        simp only [s, star_mul, hUstar]
        simp only [mul_assoc]
        rw [← mul_assoc U U, hU₂, one_mul]
      rw [he, normU, CStarRing.norm_star_mul_self, ← mul_assoc, inv_mul_cancel₀ hna.ne', one_mul]
  let a : CounterexampleAlgebra := !![1, 0; 1, 0]
  have hn : a ≠ 0 := by
    intro e
    have e' := congrFun (congrFun e (0 : Fin 2)) (0 : Fin 2)
    norm_num [a, Matrix.zero_apply] at e'
  have hz : s a * a = 0 := by
    have he : star a * U * a = 0 := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> norm_num [a, U]
    rw [show s a * a = U * (star a * U * a) by dsimp [s]; noncomm_ring, he, mul_zero]
  have e := h CounterexampleAlgebra s hgood hS a
  rw [hz, norm_zero] at e
  exact (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hn)).ne' e.symm
