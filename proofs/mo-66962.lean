import OMAStatements.S_mo_66962
import Mathlib

-- Vieta: the coefficient of X^m in ∏ (X - a_k) is (-1)^(n-m) σ_{n-m}(a). Comparing the
-- coefficient of X^(n-1-k) on both sides gives (n - k) σ_k(a) = n σ_k(b) for 0 ≤ k ≤ n - 1
-- (k = 0 is automatic), and higher coefficients vanish on both sides.

namespace OMA.Proof_mo_66962

open Polynomial

theorem coeff_prod {N : ℕ} (c : Fin N → ℂ) (m : ℕ) (hm : m ≤ N) :
    (∏ k : Fin N, (X - C (c k))).coeff m =
      (-1) ^ (N - m) * ∑ s ∈ Finset.powersetCard (N - m) (Finset.univ : Finset (Fin N)),
        ∏ i ∈ s, c i := by
  have h := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin N)) (fun i => -c i) (k := m)
    (by simpa using hm)
  simp only [map_neg, ← sub_eq_add_neg, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_powersetCard] at ht
  simp only [neg_eq_neg_one_mul (c _), Finset.prod_mul_distrib, Finset.prod_const, ht.2]

theorem coeff_high {N : ℕ} (c : Fin N → ℂ) (m : ℕ) (hm : N < m) :
    (∏ k : Fin N, (X - C (c k))).coeff m = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (c i))]
  simpa using hm

theorem main_proof : ∀ n : ℕ, 4 ≤ n → ∀ (a : Fin n → ℂ) (b : Fin (n - 1) → ℂ),
    (Polynomial.derivative (∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))) =
        Polynomial.C (n : ℂ) * ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (b k))) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (n - 1))), ∏ i ∈ s, b i =
          ((n : ℂ) - (k : ℂ)) / (n : ℂ) *
            ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, a i := by
  intro n hn a b
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · intro heq k hk1 hkn
    have h := congrArg (fun p => Polynomial.coeff p (n - 1 - k)) heq
    simp only [coeff_derivative, coeff_C_mul] at h
    rw [coeff_prod a (n - 1 - k + 1) (by omega), coeff_prod b (n - 1 - k) (by omega)] at h
    have e1 : n - (n - 1 - k + 1) = k := by omega
    have e2 : n - 1 - (n - 1 - k) = k := by omega
    rw [e1, e2] at h
    have hc : ((n - 1 - k : ℕ) : ℂ) + 1 = (n : ℂ) - k := by
      have h3 : n - 1 - k + 1 + k = n := by omega
      have h4 := congrArg (Nat.cast (R := ℂ)) h3
      push_cast at h4
      linear_combination h4
    rw [hc] at h
    have hs : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_mul_eq_mul_div, eq_div_iff hn0]
    apply mul_left_cancel₀ hs
    linear_combination -h
  · intro hyp
    ext j
    simp only [coeff_derivative, coeff_C_mul]
    by_cases hj : j ≤ n - 1
    · rw [coeff_prod a (j + 1) (by omega), coeff_prod b j hj]
      have e1 : n - (j + 1) = n - 1 - j := by omega
      rw [e1]
      have hc : ((j : ℕ) : ℂ) + 1 = (n : ℂ) - ((n - 1 - j : ℕ) : ℂ) := by
        have h3 : j + 1 + (n - 1 - j) = n := by omega
        have h4 := congrArg (Nat.cast (R := ℂ)) h3
        push_cast at h4
        linear_combination h4
      rw [hc]
      by_cases hk : n - 1 - j = 0
      · rw [hk]; simp
      · rw [hyp (n - 1 - j) (by omega) (by omega)]
        field_simp
    · rw [coeff_high a (j + 1) (by omega), coeff_high b j (by omega)]
      simp

end OMA.Proof_mo_66962

open OMA.Proof_mo_66962 in
theorem OMA.solution : type_of% @OMA.S_mo_66962.main := main_proof
