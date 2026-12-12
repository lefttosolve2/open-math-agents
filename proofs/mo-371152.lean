import OMAStatements.S_mo_371152

namespace OMA.S_mo_371152

open MeasureTheory Set

theorem heat_zero : ¬ IntegrableOn
    (fun t : ℝ => Real.exp (-(0 : ℝ) ^ 2 * t) / Real.sqrt t) (Ioi 0) := by
  intro h
  apply not_integrableOn_Ioi_rpow (-(1 / 2) : ℝ)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  simp [one_div]

theorem heat_eval {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a ^ 2 * t) / Real.sqrt t) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Real.exp (-a ^ 2 * t) / Real.sqrt t) =
      Real.sqrt Real.pi * a⁻¹ := by
  have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(a ^ 2 * t)) =
        Real.exp (-a ^ 2 * t) / Real.sqrt t := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow, neg_mul, div_eq_mul_inv, mul_comm]
  have hInt : IntegrableOn
      (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(a ^ 2 * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (b := a ^ 2) (s := (1 / 2 : ℝ) - 1)
        (by norm_num) zero_lt_one (sq_pos_of_pos ha)
  refine ⟨hInt.congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
      (sq_pos_of_pos ha),
    ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq ha.le, Real.Gamma_one_half_eq, one_div, mul_comm]

open Matrix
open scoped Matrix.Norms.L2Operator

theorem bounded_series {I J : Type*} [DecidableEq I] [DecidableEq J]
    (K : J → I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ (s : Finset I) (t : Finset J),
      ‖(Matrix.of fun j : ↥t => fun i : ↥s => K j i)‖ ≤ M)
    (s : Finset I) (u : I → ℝ) :
    Summable (fun j : J => (∑ i ∈ s, K j i * u i) ^ 2) ∧
      (∑' j : J, (∑ i ∈ s, K j i * u i) ^ 2) ≤ M ^ 2 * ∑ i ∈ s, (u i)^2 := by
  have hb (t : Finset J) :
      (∑ j ∈ t, (∑ i ∈ s, K j i * u i)^2) ≤ M^2 * ∑ i ∈ s, (u i)^2 := by
    let A : Matrix ↥t ↥s ℝ := Matrix.of fun j i => K j i
    let x : EuclideanSpace ℝ ↥s := (EuclideanSpace.equiv ↥s ℝ).symm (fun i => u i)
    let y : EuclideanSpace ℝ ↥t := (EuclideanSpace.equiv ↥t ℝ).symm (A *ᵥ x)
    have hn : ‖y‖ ≤ M * ‖x‖ :=
      (A.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right (h s t) (norm_nonneg _))
    have hn2 := (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hM (norm_nonneg x))).2 hn
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hn2
    have hx (i : ↥s) : x i = u i := rfl
    have hy (j : ↥t) : y j = ∑ i ∈ s, K j i * u i := by
      change (∑ i : ↥s, K j i * u i) = _
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach s (fun i => K j i * u i)
    simpa only [hx, hy, ← Finset.attach_eq_univ,
      Finset.sum_attach s (fun i => (u i)^2),
      Finset.sum_attach t (fun j => (∑ i ∈ s, K j i * u i)^2)] using hn2
  have hsum := summable_of_sum_le (fun j : J => sq_nonneg (∑ i ∈ s, K j i * u i)) hb
  exact ⟨hsum, hsum.tsum_le_of_sum_le hb⟩

variable {I J : Type*}

private theorem shifted [Fintype I] [DecidableEq I] (a : I → ℝ)
    (α : ℝ) (hα : 0 < α) (ha : ∀ i, α ≤ a i) :
    ‖Matrix.diagonal (fun i => (‖a‖ + α) - a i)‖ ≤ ‖a‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hb := (le_abs_self (a i)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha i, norm_nonneg a]

/-- Bound the solution of a rectangular Sylvester equation. Shifting both
diagonal matrices avoids compactness and also covers empty index sets. -/
private theorem sylvester [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → ℝ) (b : J → ℝ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ i, α ≤ a i) (hb : ∀ j, β ≤ b j)
    (X R : Matrix J I ℝ) (h : ∀ j i, (a i + b j) * X j i = R j i) :
    ‖X‖ ≤ ‖R‖ / (α + β) := by
  let L := Matrix.diagonal (fun i => (‖a‖ + α) - a i)
  let U := Matrix.diagonal (fun j => (‖b‖ + β) - b j)
  have hL : ‖X * L‖ ≤ ‖X‖ * ‖a‖ :=
    (Matrix.l2_opNorm_mul X L).trans
      (mul_le_mul_of_nonneg_left (shifted a α hα ha) (norm_nonneg _))
  have hU : ‖U * X‖ ≤ ‖b‖ * ‖X‖ :=
    (Matrix.l2_opNorm_mul U X).trans
      (mul_le_mul_of_nonneg_right (shifted b β hβ hb) (norm_nonneg _))
  have he : (‖a‖ + α + (‖b‖ + β)) • X = X * L + U * X + R := by
    ext j i
    simp only [L, U, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, ← h j i]
    ring
  have ht := norm_add_le (X * L + U * X) R
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at ht
  apply (le_div_iff₀ (add_pos hα hβ)).mpr
  linarith [norm_add_le (X * L) (U * X)]

private theorem comm_formula (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (j : J) (i : I) :
    comm a b D j i = harmonic a b D j i +
      raw a b D j i / (a i * b j * (a i + b j)) := by
  by_cases hi : a i = 0
  · simp [comm, harmonic, hi]
  by_cases hj : b j = 0
  · simp [comm, harmonic, hj]
  have hp := lt_of_le_of_ne (ha i) (Ne.symm hi)
  have hq := lt_of_le_of_ne (hb j) (Ne.symm hj)
  have hne := (add_pos hp hq).ne'
  simp only [comm, harmonic, raw, if_neg hi, if_neg hj]
  field_simp
  ring

private theorem section_bound [DecidableEq I] [DecidableEq J]
    (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ) (α β M : ℝ)
    (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ i, a i = 0 ∨ α ≤ a i) (hb : ∀ j, b j = 0 ∨ β ≤ b j)
    (s : Finset I) (t : Finset J)
    (h : ‖(Matrix.of fun j : ↥t => fun i : ↥s => relative a b D j i)‖ ≤ M) :
    ‖(Matrix.of fun j : ↥t => fun i : ↥s => weighted a b D j i)‖ ≤ M / (α + β) := by
  let L (i : ↥s) := if a i = 0 then α else a i
  let U (j : ↥t) := if b j = 0 then β else b j
  have hl (i : ↥s) : α ≤ L i := by
    dsimp [L]
    split_ifs with h0
    · exact le_rfl
    · exact (ha i).resolve_left h0
  have hu (j : ↥t) : β ≤ U j := by
    dsimp [U]
    split_ifs with h0
    · exact le_rfl
    · exact (hb j).resolve_left h0
  refine (sylvester L U α β hα hβ hl hu _
    (Matrix.of fun j : ↥t => fun i : ↥s => relative a b D j i) ?_).trans
      (div_le_div_of_nonneg_right h (add_pos hα hβ).le)
  intro j i
  by_cases hi : a i = 0
  · simp [relative, weighted, comm, harmonic, hi]
  by_cases hj : b j = 0
  · simp [relative, weighted, hj]
  simp only [L, U, Matrix.of_apply, relative, weighted, comm, harmonic, raw, if_neg hi, if_neg hj]
  field_simp
  ring

end OMA.S_mo_371152

open OMA.S_mo_371152

theorem OMA.solution : type_of% @OMA.S_mo_371152.main := by
  refine ⟨heat_zero, fun _ ha => heat_eval ha, comm_formula, ?_⟩
  intro ι κ decι decκ a b D α β M hα hβ hM ha hb h s u
  exact bounded_series (weighted a b D) (M / (α + β))
    (div_nonneg hM (add_pos hα hβ).le)
    (fun S T => section_bound a b D α β M hα hβ ha hb S T (h S T)) s u
