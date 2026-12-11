import OMAStatements.S_mo_423365

/-!
The Hankel determinant of the moments is the inverse square of the product of the
orthonormal leading coefficients. This gives the usual determinant quotient for
recurrence coefficients. For the weight in the question the odd moments vanish
and the even moments are explicit Gamma values, leaving a parity asymptotic for
matrices whose entries no longer involve orthogonal polynomials.
-/

namespace OMA.R_mo_423365_R1

open Filter Matrix MeasureTheory
open scoped BigOperators
open OMA.S_mo_423365 (IsNormalizedFamily correction recurrenceCoefficient weight)

private theorem gram_det (ρ : ℝ) (p : ℕ → Polynomial ℝ)
    (hp : IsNormalizedFamily ρ p) (m : ℕ → ℝ)
    (hm : ∀ i j : ℕ, Integrable (fun x : ℝ => (x ^ i * x ^ j) * weight ρ x) ∧
      (∫ x : ℝ, (x ^ i * x ^ j) * weight ρ x) = m (i + j)) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => m (i.val + j.val))).det =
      (∏ i : Fin n, (p i.val).leadingCoeff ^ 2)⁻¹ := by
  classical
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p i.val).coeff j.val
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => m (i.val + j.val)
  have hexpand (i : Fin n) (x : ℝ) : (p i.val).eval x = ∑ k : Fin n, C i k * x ^ k.val := by
    change (p i.val).eval x = ∑ k : Fin n, (p i.val).coeff k.val * x ^ k.val
    rw [Polynomial.eval_eq_sum_range' ((hp.1 i.val).1 ▸ i.isLt),
      Fin.sum_univ_eq_sum_range (fun k => (p i.val).coeff k * x ^ k)]
  have hmul : C * (M * Cᵀ) = 1 := by
    ext i j
    have hfun : (fun x : ℝ => (p i.val).eval x * (p j.val).eval x * weight ρ x) =
        fun x : ℝ => ∑ k : Fin n, ∑ l : Fin n,
          (C i k * C j l) * ((x ^ k.val * x ^ l.val) * weight ρ x) := by
      funext x
      rw [hexpand i, hexpand j]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hint (k l : Fin n) : Integrable (fun x : ℝ =>
        (C i k * C j l) * ((x ^ k.val * x ^ l.val) * weight ρ x)) :=
      (hm k.val l.val).1.const_mul _
    have hij : (∫ x : ℝ, (p i.val).eval x * (p j.val).eval x * weight ρ x) =
        (C * (M * Cᵀ)) i j := by
      rw [hfun, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hint k l)]
      simp only [mul_apply, transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ (fun l _ => hint k l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, (hm k.val l.val).2]
      change C i k * C j l * m (k.val + l.val) = C i k * (m (k.val + l.val) * C j l)
      ring
    rw [← hij, hp.2, Matrix.one_apply]
    simp only [Fin.val_inj]
  have htri : C.IsLowerTriangular := by
    intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [(hp.1 i.val).1] using hij)
  have hC : C.det = ∏ i : Fin n, (p i.val).leadingCoeff := by
    rw [Matrix.det_of_isLowerTriangular C htri]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (p i.val).coeff i.val = (p i.val).leadingCoeff
    simpa only [(hp.1 i.val).1] using (Polynomial.coeff_natDegree (p := p i.val))
  have hp_prod : 0 < ∏ i : Fin n, (p i.val).leadingCoeff ^ 2 :=
    Finset.prod_pos fun i _ => pow_pos (hp.1 i.val).2 2
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hC] at hd
  change M.det = _
  rw [← one_div]
  apply (eq_div_iff hp_prod.ne').2
  simpa only [pow_two, Finset.prod_mul_distrib, mul_assoc, mul_left_comm, mul_comm] using hd

private theorem coefficient_from_gram (ρ : ℝ) (p : ℕ → Polynomial ℝ)
    (hp : IsNormalizedFamily ρ p) (m : ℕ → ℝ)
    (hm : ∀ i j : ℕ, Integrable (fun x : ℝ => (x ^ i * x ^ j) * weight ρ x) ∧
      (∫ x : ℝ, (x ^ i * x ^ j) * weight ρ x) = m (i + j)) (n : ℕ) :
    let D := fun k : ℕ => (Matrix.of (fun i j : Fin k => m (i.val + j.val))).det
    recurrenceCoefficient p (n + 1) = Real.sqrt (D n * D (n + 2) / D (n + 1) ^ 2) := by
  let D := fun k : ℕ => (Matrix.of (fun i j : Fin k => m (i.val + j.val))).det
  change recurrenceCoefficient p (n + 1) = Real.sqrt (D n * D (n + 2) / D (n + 1) ^ 2)
  have hD (k : ℕ) : D k = (∏ i : Fin k, (p i.val).leadingCoeff ^ 2)⁻¹ :=
    gram_det ρ p hp m hm k
  have hDpos (k : ℕ) : 0 < D k := by
    rw [hD]
    exact inv_pos.mpr (Finset.prod_pos fun i _ => pow_pos (hp.1 i.val).2 2)
  have hstep (k : ℕ) : D (k + 1) = D k / (p k).leadingCoeff ^ 2 := by
    rw [hD (k + 1), hD k, Fin.prod_univ_castSucc, _root_.mul_inv_rev]
    simp [div_eq_mul_inv, mul_comm]
  have hback : D n = D (n + 1) * (p n).leadingCoeff ^ 2 := by
    rw [hstep, div_mul_cancel₀ _ (pow_ne_zero _ (hp.1 n).2.ne')]
  have hforward : D (n + 2) = D (n + 1) / (p (n + 1)).leadingCoeff ^ 2 := hstep (n + 1)
  have hratio : D n * D (n + 2) / D (n + 1) ^ 2 =
      ((p n).leadingCoeff / (p (n + 1)).leadingCoeff) ^ 2 := by
    rw [hback, hforward]
    field_simp [(hDpos (n + 1)).ne', (hp.1 (n + 1)).2.ne']
  rw [hratio, Real.sqrt_sq (div_nonneg (hp.1 n).2.le (hp.1 (n + 1)).2.le)]
  simp [recurrenceCoefficient]

/-- Evaluation and absolute integrability of the monomial moments. -/
def H1 : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∀ i j : ℕ,
    Integrable (fun x : ℝ => (x ^ i * x ^ j) * weight ρ x) ∧
    (∫ x : ℝ, (x ^ i * x ^ j) * weight ρ x) =
      if Even (i + j) then Real.Gamma (ρ + ((i + j : ℕ) : ℝ) + 1) /
        (2 : ℝ) ^ (ρ + ((i + j : ℕ) : ℝ)) else 0

/-- Parity limits for the quotient of explicit Gamma moment determinants. -/
def H2 : Prop :=
  ∀ ρ : ℝ, -1 < ρ →
    let D := fun n : ℕ => (Matrix.of (fun i j : Fin n =>
      if Even (i.val + j.val) then Real.Gamma (ρ + ((i.val + j.val : ℕ) : ℝ) + 1) /
        (2 : ℝ) ^ (ρ + ((i.val + j.val : ℕ) : ℝ)) else 0)).det
    let a := fun k : ℕ => Real.sqrt (D (k - 1) * D (k + 1) / D k ^ 2) - Real.pi / 4 * (k : ℝ)
    ∃ cEven cOdd : ℝ,
      Tendsto (fun n : ℕ => a (2 * n)) atTop (nhds cEven) ∧
      Tendsto (fun n : ℕ => a (2 * n + 1)) atTop (nhds cOdd)

theorem main : H1 → H2 → type_of% @OMA.S_mo_423365.main := by
  intro h₁ h₂ ρ hρ p hp
  let m := fun k : ℕ => if Even k then Real.Gamma (ρ + (k : ℝ) + 1) /
    (2 : ℝ) ^ (ρ + (k : ℝ)) else 0
  let D := fun k : ℕ => (Matrix.of (fun i j : Fin k => m (i.val + j.val))).det
  let a := fun k : ℕ => Real.sqrt (D (k - 1) * D (k + 1) / D k ^ 2) - Real.pi / 4 * (k : ℝ)
  have ha (k : ℕ) (hk : 0 < k) : a k = correction p k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change Real.sqrt (D n * D (n + 2) / D (n + 1) ^ 2) - Real.pi / 4 * (↑(n + 1) : ℝ) = _
    rw [← coefficient_from_gram ρ p hp m (h₁ ρ hρ) n]
    rfl
  obtain ⟨cEven, cOdd, hEven, hOdd⟩ := h₂ ρ hρ
  have hEven' : Tendsto (fun n : ℕ => a (2 * n)) atTop (nhds cEven) := hEven
  have hOdd' : Tendsto (fun n : ℕ => a (2 * n + 1)) atTop (nhds cOdd) := hOdd
  refine ⟨cEven, cOdd, hEven'.congr' ?_, hOdd'.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn using ha _ (by omega)
  · exact Eventually.of_forall fun n => ha _ (by omega)

end OMA.R_mo_423365_R1
