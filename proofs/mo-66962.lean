import OMAStatements.S_mo_66962
import Mathlib

open Polynomial in
theorem OMA.S66962_coeff (n : ℕ) (a : Fin n → ℂ) (j : ℕ) (hj : j ≤ n) :
    (∏ k : Fin n, (X - C (a k))).coeff j =
      (-1) ^ (n - j) * ∑ s ∈ Finset.powersetCard (n - j) (Finset.univ : Finset (Fin n)), ∏ i ∈ s, a i := by
  have h1 : (∏ k : Fin n, (X - C (a k))) = ∏ k : Fin n, (X + C (-a k)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [C_neg, sub_eq_add_neg]
  rw [h1, Finset.prod_X_add_C_coeff _ _ (by simpa using hj)]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2]

open Polynomial in
theorem OMA.S66962_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ) (hj : n < j) :
    (∏ k : Fin n, (X - C (a k))).coeff j = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  simpa [natDegree_X_sub_C] using hj

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_66962.main := by
  intro n hn a
  have hn1 : n = (n - 1) + 1 := by omega
  generalize hm : n - 1 = m at hn1
  subst hn1
  intro b
  have key : ∀ j ≤ m,
      ((derivative (∏ k : Fin (m+1), (X - C (a k)))).coeff j =
        (C ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (X - C (b k))).coeff j ↔
      ∑ s ∈ Finset.powersetCard (m - j) (Finset.univ : Finset (Fin m)), ∏ i ∈ s, b i =
          (((m + 1 : ℕ) : ℂ) - ((m - j : ℕ) : ℂ)) / ((m + 1 : ℕ) : ℂ) *
            ∑ s ∈ Finset.powersetCard (m - j) (Finset.univ : Finset (Fin (m+1))), ∏ i ∈ s, a i) := by
    intro j hj
    rw [coeff_derivative, coeff_C_mul, OMA.S66962_coeff _ _ _ (by omega),
      OMA.S66962_coeff _ _ _ hj]
    have e1 : m + 1 - (j + 1) = m - j := by omega
    rw [e1]
    have hc : (((m - j : ℕ) : ℂ)) = (m : ℂ) - j := by push_cast [Nat.cast_sub hj]; ring
    rw [hc]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hs : ((-1 : ℂ) ^ (m - j)) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast at hne ⊢
    rw [show ((m : ℂ) + 1 - ((m : ℂ) - j)) = (j : ℂ) + 1 by ring]
    generalize (∑ s ∈ Finset.powersetCard (m - j) (Finset.univ : Finset (Fin m)), ∏ i ∈ s, b i) = B
    generalize (∑ s ∈ Finset.powersetCard (m - j) (Finset.univ : Finset (Fin (m+1))), ∏ i ∈ s, a i) = A
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    constructor
    · intro h
      have := mul_left_cancel₀ hs (by linear_combination h :
        (-1 : ℂ) ^ (m - j) * (((j : ℂ) + 1) * A) = (-1 : ℂ) ^ (m - j) * (((m : ℂ) + 1) * B))
      linear_combination (-1 : ℂ) * this
    · intro h
      linear_combination (-1 : ℂ) * (-1 : ℂ) ^ (m - j) * h
  constructor
  · intro h k hk1 hk2
    have := (key (m - k) (by omega)).mp (by rw [h])
    have e : m - (m - k) = k := by omega
    rw [e] at this
    exact this
  · intro h
    ext j
    by_cases hj : j ≤ m
    · apply (key j hj).mpr
      by_cases h0 : m - j = 0
      · rw [h0]; simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, Nat.cast_zero, sub_zero]
        rw [div_self (by exact_mod_cast Nat.succ_ne_zero m), one_mul]
      · exact h (m - j) (by omega) (by omega)
    · rw [coeff_derivative, coeff_C_mul, OMA.S66962_high _ _ _ (by omega),
        OMA.S66962_high _ _ _ (by omega)]
      simp
