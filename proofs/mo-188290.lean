import OMAStatements.S_mo_188290
import Mathlib

/-!
Disproof of mo-188290 (as formalized). The input of `solve` is the triple of minimal
polynomials, which does not determine the numbers: `α₁ = 1 + √2` and `α₂ = 1 - √2` have the same
minimal polynomial `X² - 2X - 1`. Take `β = 1 + √2`, `γ = 0` and `m = 3`. Then both triples give
the same input, hence the same output, but `n = 1` must be listed for `α₁ = 1·β + 0·γ` and not
for `α₂`, since `1 - √2 = r (1 + √2)` with `r` rational would make `√2` rational.
Credit: @yhay81
-/

open OMA.S_mo_188290 Polynomial

private noncomputable def P : ℚ[X] := X ^ 2 - C 2 * X - 1

private theorem P_natDegree : P.natDegree = 2 := by
  unfold P; compute_degree!

private theorem P_monic : P.Monic := by
  unfold P; monicity!

private theorem sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem P_irr : Irreducible P := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [P_natDegree]; decide
  · intro q hq
    simp only [P, IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hq
    have h : ((q : ℝ) - 1) ^ 2 = 2 := by
      have : ((q - 1) ^ 2 : ℚ) = 2 := by linear_combination hq
      exact_mod_cast this
    apply irrational_sqrt_two
    refine ⟨|q - 1|, ?_⟩
    rw [← h, Real.sqrt_sq_eq_abs]; push_cast; rfl

private theorem P_root (s : ℂ) (hs : s ^ 2 = 2) (a : ℂ) (ha : a = 1 + s ∨ a = 1 - s) :
    aeval a P = 0 := by
  simp only [P, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one]
  simp only [eq_ratCast, Rat.cast_ofNat]
  rcases ha with rfl | rfl <;> linear_combination hs

private theorem bound (a : ℂ) (ha : a = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∨
    a = 1 - ((Real.sqrt 2 : ℝ) : ℂ)) : HasDegreeBound 3 a ∧ minpoly ℚ a = P := by
  have hroot := P_root _ sqrt2_sq a ha
  have hmin : minpoly ℚ a = P := (minpoly.eq_of_irreducible_of_monic P_irr hroot P_monic).symm
  refine ⟨⟨⟨P, P_monic, by rw [← aeval_def]; exact hroot⟩, ?_⟩, hmin⟩
  rw [hmin, P_natDegree]; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  rintro ⟨solve, -, hsolve⟩
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  obtain ⟨h1, m1⟩ := bound (1 + s) (Or.inl rfl)
  obtain ⟨h2, m2⟩ := bound (1 - s) (Or.inr rfl)
  have h0 : HasDegreeBound 3 (0 : ℂ) := ⟨isIntegral_zero, by simp⟩
  have heq : inputOf 3 h1 h1 h0 = inputOf 3 h2 h1 h0 := by
    apply Subtype.ext
    simp only [inputOf, m1, m2]
  have hA := (hsolve 3 (1 + s) (1 + s) 0 h1 h1 h0 1).2 ⟨one_pos, 1, 0, by simp⟩
  rw [heq, hsolve 3 (1 - s) (1 + s) 0 h2 h1 h0 1] at hA
  obtain ⟨-, r, t, hr⟩ := hA
  simp only [pow_one, mul_zero, add_zero] at hr
  -- 1 - √2 = r (1 + √2)
  have hre := congrArg Complex.re hr
  simp [s] at hre
  apply irrational_sqrt_two
  by_cases hr1 : (r : ℝ) = -1
  · rw [hr1] at hre; linarith
  · refine ⟨(1 - r) / (1 + r), ?_⟩
    have : (1 + (r : ℝ)) ≠ 0 := by intro h; apply hr1; linarith
    push_cast
    field_simp
    linarith
