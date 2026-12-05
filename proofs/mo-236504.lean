import OMAStatements.S_mo_236504
import Mathlib

lemma OMA.aux236504 (P : MvPolynomial (Fin 2) ℝ)
    (h : ∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) : P = 0 := by
  have key : ∀ y0 ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, MvPolynomial.eval ![t, y0] P = 0 := by
    intro y0 hy0 t
    have hev : ∀ t : ℝ, Polynomial.eval t
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℝ), Polynomial.C y0] P)
          = MvPolynomial.eval ![t, y0] P := by
      intro t
      have h1 := MvPolynomial.comp_aeval_apply
        (f := ![(Polynomial.X : Polynomial ℝ), Polynomial.C y0]) (Polynomial.aeval t) P
      have hfun : (fun i => (Polynomial.aeval t)
          ((![(Polynomial.X : Polynomial ℝ), Polynomial.C y0] : Fin 2 → Polynomial ℝ) i))
            = ![t, y0] := by
        funext i
        fin_cases i <;> simp
      rw [hfun] at h1
      exact h1
    have hq0 : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℝ), Polynomial.C y0] P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective
        (f := fun k : ℕ => Real.arccos y0 + k * (2 * Real.pi)) ?_).mono ?_
      · intro a b hab
        have h2 : (a : ℝ) * (2 * Real.pi) = b * (2 * Real.pi) := by
          simp only at hab
          linarith
        have h3 : (2 * Real.pi) ≠ 0 := by positivity
        exact_mod_cast mul_right_cancel₀ h3 h2
      · rintro _ ⟨k, rfl⟩
        show Polynomial.IsRoot _ _
        rw [Polynomial.IsRoot, hev]
        have hc : Real.cos (Real.arccos y0 + k * (2 * Real.pi)) = y0 := by
          rw [Real.cos_add_nat_mul_two_pi, Real.cos_arccos hy0.1 hy0.2]
        have h4 := h (Real.arccos y0 + k * (2 * Real.pi))
        rwa [hc] at h4
    rw [← hev, hq0, Polynomial.eval_zero]
  apply MvPolynomial.funext_set
    (fun i : Fin 2 => if i = 0 then (Set.univ : Set ℝ) else Set.Icc (-1 : ℝ) 1)
  · intro i
    split_ifs
    · exact Set.infinite_univ
    · exact Set.Icc_infinite (by norm_num)
  · intro x hx
    have h1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa using hx 1 (Set.mem_univ _)
    have hx' : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hx', key _ h1, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  refine ⟨OMA.aux236504, ?_⟩
  rintro ⟨P, hP⟩
  have hP0 : P = 0 := OMA.aux236504 P fun x => (hP x (Real.cos x)).mpr rfl
  have h1 := (hP 0 0).mp (by rw [hP0, map_zero])
  rw [Real.cos_zero] at h1
  exact zero_ne_one h1
