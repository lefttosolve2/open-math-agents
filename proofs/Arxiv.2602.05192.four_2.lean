import FormalConjectures.Arxiv.«2602.05192».FirstProof4

/-! The quadratic convolution inequality from its explicit real roots. -/
-- Previous simplifications: @coleas33, @MMexicann, @mnewlin; original proof credit retained below.

-- Problem: First Proof, Theorem 4 — four 2
-- Upstream: formal-conjectures FormalConjectures/Arxiv/2602.05192/FirstProof4.lean:167 (declaration Arxiv.«2602.05192».four_2)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial ENNReal Arxiv.«2602.05192»

theorem invPhi (a b : ℝ) : 1 / Φ ((X - C a) * (X - C b)) = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  simp only [Φ, roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C]
  by_cases hab : a = b
  · simp [hab]
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [if_pos (by simp [hab]), one_div, ← inv_div (2 : ℝ), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal.eq_def]
  congr
  simp [Finset.sum_erase, hab]
  field_simp
  ring

theorem quad_eq (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp; ring

theorem conv2 (s p t q : ℝ) :
    finiteAdditiveConvolution 2 (X ^ 2 - C s * X + C p : ℝ[X]) (X ^ 2 - C t * X + C q) =
      X ^ 2 - C (s + t) * X + C (p + q + 2⁻¹ * s * t) := by
  simp [finiteAdditiveConvolution, Finset.sum_range_succ, Finset.Nat.antidiagonal_succ, coeff_X,
    coeff_C, Nat.factorial, smul_eq_C_mul]
  ring

theorem OMA.solution : type_of% @Arxiv.«2602.05192».four_2 := by
  intro p q hpd hpr hqd hqr hpm hqm
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm (by rw [hpr, natDegree_eq_of_degree_eq_some hpd])
  have hq := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm (by rw [hqr, natDegree_eq_of_degree_eq_some hqd])
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hpr
  obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.mp hqr
  simp [hab, hcd] at hp hq
  rw [← hp, ← hq, invPhi, invPhi, quad_eq, quad_eq, conv2]
  set S := a + b + (c + d)
  set D := (a - b) ^ 2 + (c - d) ^ 2
  have hD : 0 ≤ D := by positivity
  rw [show X ^ 2 - C S * X + C (a * b + c * d + 2⁻¹ * (a + b) * (c + d)) =
      (X - C ((S + √D) / 2)) * (X - C ((S - √D) / 2)) by
    rw [quad_eq]; congr 4 <;> nlinarith [Real.sq_sqrt hD], invPhi,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  nlinarith [Real.sq_sqrt hD]
