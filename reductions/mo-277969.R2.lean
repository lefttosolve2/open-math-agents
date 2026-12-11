import OMAStatements.S_mo_277969

-- Reduction mo-277969.R2 of the factorial series irrationality problem
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_277969_R2

open MeasureTheory Set

private theorem weighted_geometric_integral :
    HasSum
      (fun n : ℕ => ∫ x : ℝ in Ioi 0, (n + 1 : ℝ) * (x * Real.exp (-x)) ^ n * Real.exp (-x))
      (∫ x : ℝ in Ioi 0, Real.exp (-x) / (1 - x * Real.exp (-x)) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hx : ∀ᵐ x : ℝ ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hb (x : ℝ) (hx : 0 < x) : x * Real.exp (-x) ≤ 1 / 2 := by
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp 1 using 1 <;> norm_num
    have h₁ : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
    have h : 2 * x ≤ Real.exp x := by
      calc
        2 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
          mul_le_mul h₂ h₁ hx.le (Real.exp_nonneg 1)
        _ = Real.exp x := by rw [← Real.exp_add]; congr 1 <;> ring
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith
  change HasSum (fun n : ℕ => ∫ x, (n + 1 : ℝ) * (x * Real.exp (-x)) ^ n * Real.exp (-x) ∂μ)
    (∫ x, Real.exp (-x) / (1 - x * Real.exp (-x)) ^ 2 ∂μ)
  let bound (n : ℕ) (x : ℝ) : ℝ := (n + 1 : ℝ) * (1 / 2 : ℝ) ^ n * Real.exp (-x)
  have hseries : HasSum (fun n : ℕ => (n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) 4 := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num [Nat.choose_one_right] at h ⊢
    exact h
  apply hasSum_integral_of_dominated_convergence bound
  · intro n
    exact (by fun_prop : Continuous (fun x : ℝ =>
      (n + 1 : ℝ) * (x * Real.exp (-x)) ^ n * Real.exp (-x))).aestronglyMeasurable
  · intro n
    filter_upwards [hx] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb x hx) n) (by positivity))
      (Real.exp_nonneg _)
  · exact ae_of_all _ fun x => (hseries.mul_right (Real.exp (-x))).summable
  · have hsum (x : ℝ) : (∑' n, bound n x) = 4 * Real.exp (-x) :=
      (hseries.mul_right (Real.exp (-x))).tsum_eq
    simpa only [hsum] using (integrableOn_exp_neg_Ioi 0).const_mul 4
  · filter_upwards [hx] with x hx
    have hlt : ‖x * Real.exp (-x)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hb x hx).trans_lt (by norm_num)
    simpa [Nat.choose_one_right, div_eq_mul_inv, mul_comm] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1 hlt).mul_right (Real.exp (-x))

/-- The scaled exponential moments on the positive ray. -/
def H1 : Prop :=
  ∀ n : ℕ, (∫ x : ℝ in Ioi 0, x ^ n * Real.exp (-((n + 1 : ℝ) * x))) =
    (n.factorial : ℝ) / (n + 1 : ℝ) ^ (n + 1)

/-- Irrationality of the integral with an explicit exponential integrand. -/
def H2 : Prop :=
  Irrational (∫ x : ℝ in Ioi 0, Real.exp (-x) / (1 - x * Real.exp (-x)) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_277969.main := by
  intro hmoment hirr
  have hterm (n : ℕ) :
      (∫ x : ℝ in Ioi 0, (n + 1 : ℝ) * (x * Real.exp (-x)) ^ n * Real.exp (-x)) =
      OMA.S_mo_277969.term n := by
    calc
      _ = ∫ x : ℝ in Ioi 0, (n + 1 : ℝ) * (x ^ n * Real.exp (-((n + 1 : ℝ) * x))) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc (n + 1 : ℝ), mul_assoc (x ^ n), ← Real.exp_add]
          have he : (n : ℝ) * -x + -x = -((n + 1 : ℝ) * x) := by ring
          rw [he]
      _ = (n + 1 : ℝ) * ((n.factorial : ℝ) / (n + 1 : ℝ) ^ (n + 1)) := by
        rw [integral_const_mul, hmoment n]
      _ = _ := by rw [OMA.S_mo_277969.term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_div_assoc]
  have hsum : HasSum OMA.S_mo_277969.term
      (∫ x : ℝ in Ioi 0, Real.exp (-x) / (1 - x * Real.exp (-x)) ^ 2) := by
    simpa only [hterm] using weighted_geometric_integral
  exact ⟨hsum.summable, hsum.tsum_eq.symm ▸ hirr⟩

end OMA.R_mo_277969_R2
