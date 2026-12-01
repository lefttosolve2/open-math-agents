import OMAStatements.S_arxiv_2101_01961
import Mathlib

namespace OMA.PNonmem

noncomputable def phi : MvPolynomial Bool ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (fun b => if b then 0 else Polynomial.X)

lemma phi_x1 : phi (MvPolynomial.X false) = Polynomial.X := by
  simp [phi]

lemma phi_x2 : phi (MvPolynomial.X true) = 0 := by
  simp [phi]

end OMA.PNonmem

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01961.main := by
  rintro ⟨r, ⟨v1, v2, v3⟩, h⟩
  simp only [OMA.S_arxiv_2101_01961.z, OMA.S_arxiv_2101_01961.gamma,
    OMA.S_arxiv_2101_01961.x₁, OMA.S_arxiv_2101_01961.x₂, Prod.smul_mk,
    Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at h
  obtain ⟨h1, h2, -⟩ := h
  have e1 := congrArg OMA.PNonmem.phi h1
  simp only [map_add, map_mul, map_pow, OMA.PNonmem.phi_x1, OMA.PNonmem.phi_x2] at e1
  have hr : OMA.PNonmem.phi r = Polynomial.X ^ 14 := by
    have : Polynomial.X ^ 14 * Polynomial.X ^ 2 = OMA.PNonmem.phi r * Polynomial.X ^ 2 := by
      rw [← pow_add]
      linear_combination e1
    exact (mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) this).symm
  have h2' : (MvPolynomial.X true : MvPolynomial Bool ℚ) *
      (5 * MvPolynomial.X false ^ 15 + r * MvPolynomial.X false
        - MvPolynomial.X true ^ 11 * v2) = 0 := by
    linear_combination h2
  have hx2 : (MvPolynomial.X true : MvPolynomial Bool ℚ) ≠ 0 := MvPolynomial.X_ne_zero _
  have h3 := (mul_eq_zero.mp h2').resolve_left hx2
  have e3 := congrArg OMA.PNonmem.phi h3
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, OMA.PNonmem.phi_x1,
    OMA.PNonmem.phi_x2, hr, map_zero] at e3
  have e4 : (6 : Polynomial ℚ) * Polynomial.X ^ 15 = 0 := by
    linear_combination e3
  have h6 : (6 : Polynomial ℚ) * Polynomial.X ^ 15 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ Polynomial.X_ne_zero)
  exact h6 e4
