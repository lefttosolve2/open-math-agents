import OMAStatements.S_arxiv_2305_01814
import Mathlib

/-!
The Poisson bracket with H is linear in its second argument, and on a monomial
x^(a+1) ξ^(2b+1) it gives 2(a+1) x^a ξ^(2b+2) - s k (2b+1) x^(a+k) ξ^(2b).
Induction on j (for all i) then telescopes: the middle terms cancel and the
remainder coefficient picks up one reduction factor per step.
-/

open MvPolynomial in
open OMA.S_arxiv_2305_01814 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk hj
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j₀, rfl⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by omega⟩
  have hx1 : pderiv false x = 1 := pderiv_X_self _
  have hx0 : pderiv true x = 0 := pderiv_X_of_ne (by decide)
  have hξ1 : pderiv true ξ = 1 := pderiv_X_self _
  have hξ0 : pderiv false ξ = 0 := pderiv_X_of_ne (by decide)
  have hsm : ∀ (c : ℝ) (u : P), poisson (ξ ^ 2 + C s * x ^ (k' + 1)) (C c * u)
      = C c * poisson (ξ ^ 2 + C s * x ^ (k' + 1)) u := by
    intro c u
    simp only [poisson, pderiv_C_mul]
    ring
  have hadd : ∀ u v : P, poisson (ξ ^ 2 + C s * x ^ (k' + 1)) (u + v)
      = poisson (ξ ^ 2 + C s * x ^ (k' + 1)) u + poisson (ξ ^ 2 + C s * x ^ (k' + 1)) v := by
    intro u v
    simp only [poisson, map_add]
    ring
  have hzero : poisson (ξ ^ 2 + C s * x ^ (k' + 1)) 0 = 0 := by
    simp only [poisson, map_zero, mul_zero, sub_zero]
  have hstep : ∀ a b : ℕ, poisson (ξ ^ 2 + C s * x ^ (k' + 1)) (x ^ (a + 1) * ξ ^ (2 * b + 1)) =
      C (2 * ((a : ℝ) + 1)) * (x ^ a * ξ ^ (2 * b + 2)) -
        C s * C (2 * (b : ℝ) + 1) * C ((k' + 1 : ℕ) : ℝ) * (x ^ (a + (k' + 1)) * ξ ^ (2 * b)) := by
    intro a b
    have hC2 : (C 2 : P) = 2 := map_ofNat C 2
    simp [poisson, Derivation.leibniz, Derivation.leibniz_pow, hx1, hx0, hξ1, hξ0, hC2]
    ring
  have hC1 : ∀ a : ℕ, C ((2 * ((a : ℝ) + 1))⁻¹) * C (2 * ((a : ℝ) + 1)) = (1 : P) := by
    intro a
    rw [← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have hf : ∀ a b : ℕ, (C (reductionFactor s (k' + 1) a b) : P) =
      C s * C (2 * (b : ℝ) + 1) * C ((k' + 1 : ℕ) : ℝ) * C ((2 * ((a : ℝ) + 1))⁻¹) := by
    intro a b
    rw [← C_mul, ← C_mul, ← C_mul]
    exact congrArg C (div_eq_mul_inv _ _)
  have key : ∀ m a : ℕ,
      poisson (ξ ^ 2 + C s * x ^ (k' + 1)) (reductionPolynomial s (k' + 1) (m + 1) a) =
        x ^ a * ξ ^ (2 * (m + 1)) -
          C (∏ p ∈ Finset.range (m + 1),
              reductionFactor s (k' + 1) (a + p * (k' + 1)) (m - p)) *
            x ^ (a + (k' + 1) * (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro a
      have hR : reductionPolynomial s (k' + 1) (0 + 1) a =
          C ((2 * ((a : ℝ) + 1))⁻¹) * (x ^ (a + 1) * ξ ^ (2 * 0 + 1)) +
            C (reductionFactor s (k' + 1) a 0) * 0 := rfl
      rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero,
        Nat.sub_zero]
      rw [hR, hadd, hsm, hsm, hzero, hstep]
      simp only [hf]
      linear_combination (x ^ a * ξ ^ 2) * hC1 a
    | succ m ih =>
      intro a
      have hR : reductionPolynomial s (k' + 1) (m + 1 + 1) a =
          C ((2 * ((a : ℝ) + 1))⁻¹) * (x ^ (a + 1) * ξ ^ (2 * (m + 1) + 1)) +
            C (reductionFactor s (k' + 1) a (m + 1)) *
              reductionPolynomial s (k' + 1) (m + 1) (a + (k' + 1)) := rfl
      have hprod : ∏ p ∈ Finset.range (m + 1),
            reductionFactor s (k' + 1) (a + (p + 1) * (k' + 1)) (m + 1 - (p + 1)) =
          ∏ p ∈ Finset.range (m + 1),
            reductionFactor s (k' + 1) (a + (k' + 1) + p * (k' + 1)) (m - p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [show a + (p + 1) * (k' + 1) = a + (k' + 1) + p * (k' + 1) by ring,
          Nat.add_sub_add_right]
      rw [Finset.prod_range_succ', hprod, zero_mul, add_zero, Nat.sub_zero, C_mul]
      simp only [hR, hadd, hsm, hstep, ih]
      simp only [hf]
      linear_combination (x ^ a * ξ ^ (2 * (m + 1) + 2)) * hC1 a
  simp only [Nat.add_sub_cancel]
  exact key j₀ i
