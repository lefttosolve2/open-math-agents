import OMAStatements.S_mo_165165
import Mathlib

open MvPolynomial in
theorem OMA.W240.quad (h : MvPolynomial (Fin 2) ℝ) (hh : h.IsHomogeneous 2) :
    h = C (coeff (Finsupp.single 0 2) h) * X 0 ^ 2 +
      C (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) h) * (X 0 * X 1) +
      C (coeff (Finsupp.single 1 2) h) * X 1 ^ 2 := by
  ext m
  have e1 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  have e2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul, one_mul]
  have e3 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  rw [e1, e2, e3]
  simp only [coeff_add, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases a : Finsupp.single 0 2 = m
  · subst a
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  by_cases b : Finsupp.single 0 1 + Finsupp.single 1 1 = m
  · subst b
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  by_cases c : Finsupp.single 1 2 = m
  · subst c
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  rw [if_neg a, if_neg b, if_neg c]
  simp only [add_zero]
  apply hh.coeff_eq_zero
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  intro hd
  simp only [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply, Finsupp.add_apply] at a b c
  simp at a b c
  omega

theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro hall
  obtain ⟨h, q, hhom, hharm, heval, hsum⟩ := hall 2 1 (by norm_num) ![0, 1]
    (by intro i; fin_cases i <;> norm_num)
  have hq := OMA.W240.quad (h 1) (by simpa using hhom 1)
  have h0 : h 0 = MvPolynomial.C (MvPolynomial.coeff 0 (h 0)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by simpa using (hhom 0).totalDegree_le)
  set a := MvPolynomial.coeff (Finsupp.single 0 2) (h 1)
  set b := MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (h 1)
  set c := MvPolynomial.coeff (Finsupp.single 1 2) (h 1)
  have ha := heval 1
  have hl := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) (hharm 1)
  have h00 := heval 0
  rw [hq] at ha hl
  rw [h0] at h00
  simp at ha hl h00
  have hs := congrArg (MvPolynomial.eval ![0, 1]) hsum
  rw [Fin.sum_univ_two, hq, h0] at hs
  simp at hs
  have h2 : (MvPolynomial.constantCoeff (2 : MvPolynomial (Fin 2) ℝ)) = 2 := map_ofNat _ 2
  rw [h2] at hl
  have hnn : 0 ≤ (MvPolynomial.eval ![0, 1]) (List.map (fun p => p ^ 2) q).sum := by
    rw [map_list_sum, List.map_map]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp, map_pow]
    positivity
  linarith
