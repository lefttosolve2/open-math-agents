import OMAStatements.S_mo_335458

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_335458_proof

open Matrix OMA.S_mo_335458

noncomputable def ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma ω_mul_conj : ω * (starRingEnd ℂ) ω = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
    nlinarith
  · simp only [ω, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

lemma conj_mul_ω : (starRingEnd ℂ) ω * ω = 1 := by
  rw [mul_comm, ω_mul_conj]

noncomputable def d : Fin 2 → ℂ := ![ω, (starRingEnd ℂ) ω]

lemma d_injective : Function.Injective d := by
  intro i j hij
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> try rfl
  · exfalso
    have him := congr_arg Complex.im hij
    simp [d, ω] at him
    linarith
  · exfalso
    have him := congr_arg Complex.im hij
    simp [d, ω] at him
    linarith

noncomputable def g : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨diagonal d, by
    refine ⟨?_, ?_⟩
    · show diagonal d ∈ unitaryGroup (Fin 2) ℂ
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [d, Matrix.mul_apply, Fin.sum_univ_two, conj_mul_ω, ω_mul_conj]
    · simp [d, Matrix.det_diagonal, Fin.prod_univ_two, ω_mul_conj]⟩

def suEquiv : su 2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![(X.1 0 0).im, (X.1 0 1).re, (X.1 0 1).im]
  map_add' X Y := by
    ext i
    fin_cases i <;> simp
  map_smul' c X := by
    ext i
    fin_cases i <;> simp
  invFun v :=
    ⟨!![⟨0, v 0⟩, ⟨v 1, v 2⟩; ⟨-v 1, v 2⟩, ⟨0, -v 0⟩], by
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp
      · apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv X := by
    obtain ⟨h1, h2⟩ := X.2
    have h00 : star (X.1 0 0) = -X.1 0 0 := by
      have := congr_fun (congr_fun h1 0) 0
      simpa using this
    have h00re : (X.1 0 0).re = 0 := by
      have := congr_arg Complex.re h00
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      linarith
    have h10 : star (X.1 0 1) = -X.1 1 0 := by
      have := congr_fun (congr_fun h1 1) 0
      simpa using this
    have h11 : X.1 1 1 = -X.1 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h2
      exact eq_neg_of_add_eq_zero_right h2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext
    · simp [h00re]
    · simp
    · simp
    · simp
    · have := congr_arg Complex.re h10
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      simp
      linarith
    · have := congr_arg Complex.im h10
      simp only [Complex.star_def, Complex.conj_im, Complex.neg_im] at this
      simp
      linarith
    · simp [h11, h00re]
    · simp [h11]
  right_inv v := by
    ext i
    fin_cases i <;> simp

lemma adChar_g_eq_zero : adChar g = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let b : Module.Basis (Fin 3) ℝ (su 2) := (Pi.basisFun ℝ (Fin 3)).map suEquiv.symm
  rw [adChar, LinearMap.trace_eq_matrix_trace ℝ b (Ad g)]
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Module.Basis.map_repr,
    Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  have h0 : suEquiv (Ad g (suEquiv.symm (Pi.single 0 1))) 0 = 1 := by
    simp [suEquiv, Ad, g, d, ω, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    nlinarith
  have h1 : suEquiv (Ad g (suEquiv.symm (Pi.single 1 1))) 1 = -(1 / 2 : ℝ) := by
    simp [suEquiv, Ad, g, d, ω, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    nlinarith
  have h2 : suEquiv (Ad g (suEquiv.symm (Pi.single 2 1))) 2 = -(1 / 2 : ℝ) := by
    simp [suEquiv, Ad, g, d, ω, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    nlinarith
  rw [h0, h1, h2]
  norm_num

end OMA.S_mo_335458_proof

theorem OMA.solution : type_of% @OMA.S_mo_335458.main :=
  ⟨2, le_rfl, OMA.S_mo_335458_proof.g,
    ⟨OMA.S_mo_335458_proof.d, rfl, OMA.S_mo_335458_proof.d_injective⟩,
    OMA.S_mo_335458_proof.adChar_g_eq_zero⟩
