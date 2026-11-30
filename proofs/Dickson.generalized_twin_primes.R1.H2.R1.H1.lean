import OMAReductions.R_Dickson_generalized_twin_primes_R1_H2_R1
import Mathlib

/-!
For the pair of shifts {0, 2m} the product over shifts is n * (n + 2m) and the number of residues
modulo p is 1 or 2 according to whether p divides 2m. Restricting the sum to odd n only drops
nonnegative terms, and a bound at arbitrarily large N is a frequent bound.
-/

open Filter Finset Real in
open scoped Topology BigOperators ArithmeticFunction.Moebius in
theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨r, hr0, hr4, l, k, hl, hmain⟩ := h m hm
  refine ⟨r, hr0, hr4, l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only at hmain ⊢
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hle⟩ := hmain M
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  have e1 : ∀ n : ℕ, ∏ a ∈ ({0, 2 * m} : Finset ℕ), (n + a) = n * (n + 2 * m) := fun n => by
    rw [Finset.prod_pair (by omega)]
    simp
  have e2 : ∀ p : Nat.Primes,
      ((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) =
        if (p : ℕ) ∣ 2 * m then (1 : ℝ) else 2 := by
    intro p
    rw [Finset.image_insert, Finset.image_singleton]
    simp only [Nat.zero_mod]
    split_ifs with hd
    · rw [Nat.mod_eq_zero_of_dvd hd]
      simp
    · rw [Finset.card_pair (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0.symm))]
      norm_num
  simp only [e1, e2]
  refine le_trans hle ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n _ _
  apply mul_nonneg
  · apply add_nonneg
    · split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      · exact le_rfl
    · split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      · exact le_rfl
  · positivity
