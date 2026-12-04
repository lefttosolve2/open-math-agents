import OMAStatements.S_mo_273981

-- Problem: Is this scheme reduced?
-- Upstream: formal-conjectures statements/mo-273981.lean:0 (declaration OMA.S_mo_273981.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation at r = N = 1: the relations are a^2 - 1 and b^2, so b is a nonzero nilpotent.

namespace OMA.Refute273981

open OMA.S_mo_273981

/-- The polynomial ring in the two coefficients of the generic 1 x 1 matrix of degree at most 1. -/
abbrev R := MvPolynomial (CoeffIdx 1 1) ℂ

/-- Constant coefficient. -/
noncomputable def a : R := MvPolynomial.X (0, 0, 0)

/-- Linear coefficient. -/
noncomputable def b : R := MvPolynomial.X (0, 0, 1)

lemma entry_eq (i j : Fin 1) :
    involutionEq 1 1 i j =
      Polynomial.C (a * a - 1) - Polynomial.C (b * b) * Polynomial.X ^ 2 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hM : genericMatrix 1 1 0 0 = Polynomial.C a + Polynomial.C b * Polynomial.X := by
    simp [genericMatrix, Fin.sum_univ_two, a, b, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [involutionEq, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply_eq, hM,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  ring

lemma coeff_entry (i j : Fin 1) (d : ℕ) :
    (involutionEq 1 1 i j).coeff d =
      (if d = 0 then a * a - 1 else 0) - (if d = 2 then b * b else 0) := by
  rw [entry_eq, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]

lemma b_sq_mem : b ^ 2 ∈ involutionIdeal 1 1 := by
  have h : (involutionEq 1 1 0 0).coeff 2 ∈ involutionIdeal 1 1 :=
    Ideal.subset_span ⟨0, 0, 2, rfl⟩
  rw [coeff_entry] at h
  have h2 := (involutionIdeal 1 1).neg_mem h
  simpa [pow_two] using h2

/-- Evaluation in the dual numbers: a goes to 1 and b goes to the square-zero element. -/
noncomputable def ev : R →+* TrivSqZeroExt ℂ ℂ :=
  (MvPolynomial.aeval (R := ℂ)
    (fun x : CoeffIdx 1 1 => if x.2.2 = 0 then (1 : TrivSqZeroExt ℂ ℂ)
      else TrivSqZeroExt.inr 1)).toRingHom

lemma ev_a : ev a = 1 := by
  simp [ev, a]

lemma ev_b : ev b = TrivSqZeroExt.inr 1 := by
  simp [ev, b]

lemma ideal_le_ker : involutionIdeal 1 1 ≤ RingHom.ker ev := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, j, d, rfl⟩
  show ev ((involutionEq 1 1 i j).coeff d) = 0
  rw [coeff_entry]
  split_ifs <;> simp [ev_a, ev_b]

lemma b_not_mem : b ∉ involutionIdeal 1 1 := by
  intro h
  have h0 : ev b = 0 := RingHom.mem_ker.mp (ideal_le_ker h)
  rw [ev_b] at h0
  have h1 := congrArg (TrivSqZeroExt.snd : TrivSqZeroExt ℂ ℂ → ℂ) h0
  simp at h1

end OMA.Refute273981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  have := h 1 1
  have hn : IsNilpotent
      (Ideal.Quotient.mk (OMA.S_mo_273981.involutionIdeal 1 1) OMA.Refute273981.b) := by
    refine ⟨2, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr OMA.Refute273981.b_sq_mem
  exact OMA.Refute273981.b_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hn.eq_zero)
