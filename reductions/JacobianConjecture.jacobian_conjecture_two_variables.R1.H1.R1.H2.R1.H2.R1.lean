import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H2.R1 of step JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H2
-- Credit: @para1lel

/-! The normalized quadratic Keller maps of the plane are shears in linear
coordinates. Inverting these maps separates the mixed-degree and high-degree
cases of the normalized plane Jacobian conjecture. -/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R1

open MvPolynomial

private noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private theorem exponent_apply_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]

private theorem exponent_apply_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

private theorem exponent_eq {i j r s : ℕ} : exponent i j = exponent r s ↔ i = r ∧ j = s := by
  constructor
  · intro h
    exact ⟨by simpa only [exponent_apply_zero] using congrArg (fun m => m 0) h,
      by simpa only [exponent_apply_one] using congrArg (fun m => m 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem monomial_exponent {k : Type} [Field k] (i j : ℕ) (a : k) :
    monomial (exponent i j) a = C a * X 0 ^ i * X 1 ^ j := by
  simp only [exponent, monomial_add_single, X_pow_eq_monomial, C_mul_monomial, mul_one]

private theorem quadratic_expansion {k : Type} [Field k] (p : MvPolynomial (Fin 2) k)
    (h : p.totalDegree ≤ 2) :
    p = C (coeff (exponent 0 0) p) + C (coeff (exponent 1 0) p) * X 0 +
      C (coeff (exponent 0 1) p) * X 1 + C (coeff (exponent 2 0) p) * X 0 ^ 2 +
      C (coeff (exponent 1 1) p) * X 0 * X 1 + C (coeff (exponent 0 2) p) * X 1 ^ 2 := by
  classical
  have e00 := monomial_exponent 0 0 (coeff (exponent 0 0) p)
  have e10 := monomial_exponent 1 0 (coeff (exponent 1 0) p)
  have e01 := monomial_exponent 0 1 (coeff (exponent 0 1) p)
  have e20 := monomial_exponent 2 0 (coeff (exponent 2 0) p)
  have e11 := monomial_exponent 1 1 (coeff (exponent 1 1) p)
  have e02 := monomial_exponent 0 2 (coeff (exponent 0 2) p)
  simp only [pow_zero, pow_one, mul_one] at e00 e10 e01 e20 e11 e02
  rw [← e00, ← e10, ← e01, ← e20, ← e11, ← e02]
  ext m
  have hm : exponent (m 0) (m 1) = m := by
    ext v
    fin_cases v
    · exact exponent_apply_zero _ _
    · exact exponent_apply_one _ _
  rw [← hm]
  generalize m 0 = i
  generalize m 1 = j
  simp only [coeff_add, coeff_monomial, exponent_eq]
  by_cases hij : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> simp_all
  · have hz : coeff (exponent i j) p = 0 := by
      by_contra hn
      have hb := le_totalDegree (mem_support_iff.mpr hn)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
        exponent_apply_zero, exponent_apply_one] at hb
      omega
    have h00 : ¬ (0 = i ∧ 0 = j) := by omega
    have h10 : ¬ (1 = i ∧ 0 = j) := by omega
    have h01 : ¬ (0 = i ∧ 1 = j) := by omega
    have h20 : ¬ (2 = i ∧ 0 = j) := by omega
    have h11 : ¬ (1 = i ∧ 1 = j) := by omega
    have h02 : ¬ (0 = i ∧ 2 = j) := by omega
    simp [hz, h00, h10, h01, h20, h11, h02]

private theorem shear_inverse {k : Type} [Field k] (F : RegularFunction k (Fin 2) (Fin 2))
    (a b u v : k) (h : u * a + v * b = 0)
    (hF : ∀ i, F i = X i + C (![a, b] i) * (C u * X 0 + C v * X 1) ^ 2) :
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2) := by
  let L : MvPolynomial (Fin 2) k := C u * X 0 + C v * X 1
  let G : RegularFunction k (Fin 2) (Fin 2) := fun i => X i - C (![a, b] i) * L ^ 2
  have hF' (i : Fin 2) : F i = X i + C (![a, b] i) * L ^ 2 := hF i
  have hG (i : Fin 2) : G i = X i - C (![a, b] i) * L ^ 2 := rfl
  have hz : C u * C a + C v * C b = (0 : MvPolynomial (Fin 2) k) := by
    simpa only [map_add, map_mul, map_zero] using
      congrArg (C : k →+* MvPolynomial (Fin 2) k) h
  have hLF : bind₁ F L = L := by
    conv_lhs => unfold L; simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right]
    rw [hF' 0, hF' 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination L ^ 2 * hz
  have hLG : bind₁ G L = L := by
    conv_lhs => unfold L; simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right]
    rw [hG 0, hG 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -L ^ 2 * hz
  refine ⟨G, ?_, ?_⟩
  · funext i
    change bind₁ G (F i) = X i
    rw [hF' i, map_add, map_mul, map_pow, bind₁_C_right, bind₁_X_right, hLG, hG i]
    ring
  · funext i
    change bind₁ F (G i) = X i
    rw [hG i, map_sub, map_mul, map_pow, bind₁_C_right, bind₁_X_right, hLF, hF' i]
    ring

private theorem quadratic_inverse {k : Type} [Field k] [CharZero k]
    (F : RegularFunction k (Fin 2) (Fin 2))
    (h0 : ∀ i, constantCoeff (F i) = 0) (hdet : F.Jacobian.det = 1)
    (hlin : ∀ i j, constantCoeff (F.Jacobian i j) = if i = j then 1 else 0)
    (hdegree : ∀ i, (F i).totalDegree ≤ 2) :
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2) := by
  have hconst (i : Fin 2) : coeff (exponent 0 0) (F i) = 0 := by
    simpa [exponent, constantCoeff_eq] using h0 i
  have hcoeff (i j : Fin 2) : coeff (Finsupp.single i 1) (F j) = if i = j then 1 else 0 := by
    simpa [RegularFunction.Jacobian, constantCoeff_eq, coeff_pderiv] using hlin i j
  let a := coeff (exponent 2 0) (F 0)
  let b := coeff (exponent 1 1) (F 0)
  let c := coeff (exponent 0 2) (F 0)
  let d := coeff (exponent 2 0) (F 1)
  let e := coeff (exponent 1 1) (F 1)
  let f := coeff (exponent 0 2) (F 1)
  have hF0 : F 0 = X 0 + C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 := by
    have hexp := quadratic_expansion (F 0) (hdegree 0)
    rw [hconst 0] at hexp
    simpa [exponent, hcoeff, (show (1 : Fin 2) ≠ 0 by decide), a, b, c] using hexp
  have hF1 : F 1 = X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2 := by
    have hexp := quadratic_expansion (F 1) (hdegree 1)
    rw [hconst 1] at hexp
    simpa [exponent, hcoeff, Fin.zero_ne_one, d, e, f] using hexp
  have jeval (x y : k) :
      (1 + 2 * a * x + b * y) * (1 + e * x + 2 * f * y) -
        (2 * d * x + e * y) * (b * x + 2 * c * y) = 1 := by
    rw [Matrix.det_fin_two] at hdet
    change pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 0 (F 1) * pderiv 1 (F 0) = 1 at hdet
    have heval := congrArg (eval ![x, y]) hdet
    rw [hF0, hF1] at heval
    simp [pderiv_X_of_ne Fin.zero_ne_one, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at heval
    linear_combination heval
  have he : e = -(2 * a) := by
    linear_combination (jeval 1 0 - jeval (-1) 0) / 2
  have hb : b = -(2 * f) := by
    linear_combination (jeval 0 1 - jeval 0 (-1)) / 2
  let g := -f
  have hbg : b = 2 * g := by dsimp [g]; linear_combination hb
  have hfg : f = -g := by simp [g]
  have hx : a ^ 2 + g * d = 0 := by
    have h := jeval 1 0
    rw [he, hbg, hfg] at h
    linear_combination -h / 4
  have hy : a * c - g ^ 2 = 0 := by
    have h := jeval 0 1
    rw [he, hbg, hfg] at h
    linear_combination h / 4
  have hxy : a * g + c * d = 0 := by
    have h := jeval 1 1
    rw [he, hbg, hfg] at h
    linear_combination -h / 4 - hx + hy
  by_cases hd : d = 0
  · have ha : a = 0 := by
      rw [hd, mul_zero, add_zero, pow_eq_zero_iff two_ne_zero] at hx
      exact hx
    have hg : g = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero, pow_eq_zero_iff two_ne_zero] at hy
      exact hy
    refine shear_inverse F c 0 0 1 (by simp) ?_
    intro i
    fin_cases i
    · simp [hF0, hbg, ha, hg]
    · simp [hF1, he, hfg, hd, ha, hg]
  · let t := a / d
    have ht : d * t = a := by rw [mul_comm]; exact div_mul_cancel₀ a hd
    have hg : g = -(d * t ^ 2) := by
      apply mul_left_cancel₀ hd
      rw [← ht] at hx
      linear_combination hx
    have hc : c = d * t ^ 3 := by
      apply mul_left_cancel₀ hd
      rw [← ht, hg] at hxy
      linear_combination hxy
    refine shear_inverse F a d 1 (-t) ?_ ?_
    · rw [← ht]; ring
    · intro i
      fin_cases i
      · change F 0 = X 0 + C a * (C 1 * X 0 + C (-t) * X 1) ^ 2
        rw [hF0, hbg, hg, hc, ← ht]
        simp only [map_one, one_mul, map_neg, map_mul, map_pow, map_ofNat]
        ring
      · change F 1 = X 1 + C d * (C 1 * X 0 + C (-t) * X 1) ^ 2
        rw [hF1, he, hfg, hg, ← ht]
        simp only [map_one, one_mul, map_neg, map_mul, map_pow, map_ofNat]
        ring

/-- The remaining mixed-degree Keller maps with at least one quadratic-or-linear coordinate. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i, constantCoeff (F i) = 0) → F.Jacobian.det = 1 →
    (∀ i j, constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    (∃ i, (F i).totalDegree ≤ 2) → (∃ i, 3 ≤ (F i).totalDegree) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

/-- The remaining Keller maps with both coordinate degrees at least three. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i, constantCoeff (F i) = 0) → F.Jacobian.det = 1 →
    (∀ i j, constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    (∀ i, 3 ≤ (F i).totalDegree) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1.H2 := by
  intro mixed high k _ _ F h0 hdet hlin
  by_cases hlow : ∀ i, (F i).totalDegree ≤ 2
  · exact quadratic_inverse F h0 hdet hlin hlow
  · have hlarge : ∃ i, 3 ≤ (F i).totalDegree := by
      push Not at hlow
      exact hlow
    by_cases hsmall : ∃ i, (F i).totalDegree ≤ 2
    · exact mixed F h0 hdet hlin hsmall hlarge
    · push Not at hsmall
      exact high F h0 hdet hlin hsmall

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R1
