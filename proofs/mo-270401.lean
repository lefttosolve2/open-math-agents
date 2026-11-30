import OMAStatements.S_mo_270401
import Mathlib

namespace OMA.P_mo_270401

lemma not_unit_map (r : MvPolynomial (Fin 2) ℚ) (hr : Irreducible r) :
    ¬ IsUnit (MvPolynomial.map (algebraMap ℚ ℝ) r) := by
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  obtain ⟨c, hc, hrc⟩ := hu
  apply hr.not_isUnit
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine ⟨MvPolynomial.coeff 0 r, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg (MvPolynomial.coeff 0) hrc
    rw [MvPolynomial.coeff_map, h0] at h1
    simp at h1
    exact hc.ne_zero h1.symm
  · ext m
    have h1 := congrArg (MvPolynomial.coeff m) hrc
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C] at h1
    rw [MvPolynomial.coeff_C]
    by_cases hm : 0 = m
    · subst hm
      simp
    · rw [if_neg hm] at h1 ⊢
      have h2 : (algebraMap ℚ ℝ) (MvPolynomial.coeff m r) = (algebraMap ℚ ℝ) 0 := by
        rw [h1, map_zero]
      exact (algebraMap ℚ ℝ).injective h2

end OMA.P_mo_270401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h 1 1 rfl
  have hnu := OMA.P_mo_270401.not_unit_map r hr
  have hne : Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    exact hnu htop
  have hnt : Nontrivial (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have htop : Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}
      = ⊤ := by
    rw [Ideal.span_singleton_eq_top]
    simp
  have hsub : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  have h01 : e 0 = e 1 := Subsingleton.elim _ _
  exact zero_ne_one (e.injective h01)
