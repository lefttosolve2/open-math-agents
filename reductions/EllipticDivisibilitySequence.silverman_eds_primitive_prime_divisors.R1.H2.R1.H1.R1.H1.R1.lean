import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1

-- Reduction EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1.R1.H1.R1 of step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1.R1.H1
-- Credit: @saphitv

namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1

open Filter Real

/-- The full logarithmic height of the abscissas grows quadratically. -/
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) (x y : ℚ),
  E.Δ ≠ 0 → E.toAffine.Equation x y →
  (∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) →
  let X (n : ℕ) := (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2
  ∃ c : ℝ, 0 < c ∧ Tendsto
    (fun n : ℕ => Height.logHeight₁ (X n) / (n : ℝ)^2)
    atTop (nhds c)

/-- The real local contribution to the abscissa height is subquadratic. -/
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) (x y : ℚ),
  E.Δ ≠ 0 → E.toAffine.Equation x y →
  (∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) →
  let X (n : ℕ) := (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2
  Tendsto (fun n : ℕ => log (max 1 |(X n : ℝ)|) / (n : ℝ)^2) atTop (nhds 0)

lemma height_difference (q : ℚ) :
    Height.logHeight₁ q - log (max 1 |(q : ℝ)|) = log q.den := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hlocal : (0 : ℝ) < max 1 |(q : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hprod : max 1 |(q : ℝ)| * q.den = max (q.den : ℝ) |(q.num : ℝ)| := by
    rw [max_mul_of_nonneg _ _ hd.le, one_mul, Rat.cast_def, abs_div, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, max_comm,
    ← hprod, Real.log_mul hlocal.ne' hd.ne']
  ring

theorem main : H1 → H2 → OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1.H1 := by
  intro hfull hlocal E x y hdisc heq hn
  obtain ⟨c, hc, h⟩ := hfull E x y hdisc heq hn
  have hs := h.sub (hlocal E x y hdisc heq hn)
  refine ⟨c, hc, ?_⟩
  simpa only [Pi.sub_apply, ← sub_div, height_difference, sub_zero] using hs

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1
