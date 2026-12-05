import OMAStatements.S_arxiv_2305_01814
import Mathlib

namespace OMA.PPoisson

open MvPolynomial OMA.S_arxiv_2305_01814

lemma pd_true_x : pderiv true x = 0 := by
  show pderiv true (X false : P) = 0
  exact pderiv_X_of_ne (by decide)

lemma pd_false_xi : pderiv false ξ = 0 := by
  show pderiv false (X true : P) = 0
  exact pderiv_X_of_ne (by decide)

lemma pd_true_xi : pderiv true ξ = 1 := by
  show pderiv true (X true : P) = 1
  exact pderiv_X_self _

lemma pd_false_x : pderiv false x = 1 := by
  show pderiv false (X false : P) = 1
  exact pderiv_X_self _

lemma H_true (s : ℝ) (k : ℕ) : pderiv true (ξ ^ 2 + C s * x ^ k) = 2 * ξ := by
  simp only [map_add, pderiv_C_mul, pderiv_pow, pd_true_x, pd_true_xi]
  norm_num

lemma H_false (s : ℝ) (k : ℕ) :
    pderiv false (ξ ^ 2 + C s * x ^ k) = C (s * k) * x ^ (k - 1) := by
  simp only [map_add, pderiv_C_mul, pderiv_pow, pd_false_x, pd_false_xi, map_mul, map_natCast]
  ring

lemma poisson_add (H u v : P) : poisson H (u + v) = poisson H u + poisson H v := by
  unfold poisson
  simp only [map_add]
  ring

lemma poisson_C_mul (H : P) (c : ℝ) (u : P) : poisson H (C c * u) = C c * poisson H u := by
  unfold poisson
  simp only [pderiv_C_mul]
  ring

lemma mono (s c : ℝ) (k i j : ℕ) (hk : 1 ≤ k) :
    poisson (ξ ^ 2 + C s * x ^ k) (C c * (x ^ (i + 1) * ξ ^ (2 * j + 1))) =
      C (2 * c * ((i : ℝ) + 1)) * (x ^ i * ξ ^ (2 * j + 2)) -
        C (s * k * c * (2 * (j : ℝ) + 1)) * (x ^ (i + k) * ξ ^ (2 * j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold poisson
  rw [H_true, H_false]
  simp only [pderiv_mul, pderiv_pow, pd_true_x, pd_true_xi, pd_false_x,
    pd_false_xi, Nat.add_sub_cancel, pderiv_C, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [map_mul, map_add, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

lemma mono' (s : ℝ) (k i j : ℕ) (hk : 1 ≤ k) :
    poisson (ξ ^ 2 + C s * x ^ k)
        (C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1))) =
      x ^ i * ξ ^ (2 * (j + 1)) -
        C (reductionFactor s k i j) * (x ^ (i + k) * ξ ^ (2 * j)) := by
  rw [mono s _ k i j hk]
  have h1 : 2 * (2 * ((i : ℝ) + 1))⁻¹ * ((i : ℝ) + 1) = 1 := by
    field_simp
  have h2 : s * k * (2 * ((i : ℝ) + 1))⁻¹ * (2 * (j : ℝ) + 1) = reductionFactor s k i j := by
    unfold reductionFactor
    field_simp
  rw [h1, h2, map_one, one_mul]
  ring

lemma key (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ∀ i : ℕ,
    poisson (ξ ^ 2 + C s * x ^ k) (reductionPolynomial s k (n + 1) i) =
      x ^ i * ξ ^ (2 * (n + 1)) -
        C (∏ p ∈ Finset.range (n + 1), reductionFactor s k (i + p * k) (n + 1 - 1 - p)) *
          x ^ (i + k * (n + 1)) := by
  induction n with
  | zero =>
    intro i
    have hz : C (reductionFactor s k i 0) * (0 : P) = 0 := mul_zero _
    rw [reductionPolynomial, reductionPolynomial, hz, add_zero, mono' s k i 0 hk]
    simp only [Finset.prod_range_one, zero_mul, add_zero, Nat.sub_self, mul_zero, pow_zero,
      mul_one, zero_add]
  | succ n ih =>
    intro i
    rw [reductionPolynomial, poisson_add, mono' s k i (n + 1) hk, poisson_C_mul, ih (i + k),
      Finset.prod_range_succ' (fun p => reductionFactor s k (i + p * k) (n + 1 + 1 - 1 - p)) (n + 1)]
    have hprod : ∏ p ∈ Finset.range (n + 1),
        reductionFactor s k (i + (p + 1) * k) (n + 1 + 1 - 1 - (p + 1)) =
        ∏ p ∈ Finset.range (n + 1), reductionFactor s k (i + k + p * k) (n + 1 - 1 - p) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [show i + (p + 1) * k = i + k + p * k by ring,
        show n + 1 + 1 - 1 - (p + 1) = n + 1 - 1 - p by omega]
    rw [hprod]
    simp only [zero_mul, add_zero, Nat.sub_zero, Nat.add_sub_cancel, map_mul]
    ring

end OMA.PPoisson

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact OMA.PPoisson.key s k (by omega) n i
