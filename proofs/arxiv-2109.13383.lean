import OMAStatements.S_arxiv_2109_13383
import Mathlib

-- Problem: arxiv-2109.13383
-- Upstream: https://arxiv.org/abs/2109.13383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_arxiv_2109_13383
open OMA.S_arxiv_2109_13383

theorem syl_ge : ∀ m, 2 ≤ syl m
  | 0 => by decide
  | k+1 => by
    have h := syl_ge k
    have h1 : 1 ≤ syl k - 1 := by omega
    have h2 : 2 * 1 ≤ syl k * (syl k - 1) := Nat.mul_le_mul h h1
    show 2 ≤ syl k * (syl k - 1) + 1
    omega

theorem syl_succ_sub (k : ℕ) : syl (k+1) - 1 = syl k * (syl k - 1) := by
  show syl k * (syl k - 1) + 1 - 1 = _
  rw [Nat.add_sub_cancel]

theorem syl_prod : ∀ m, syl m - 1 = ∏ j ∈ Finset.range m, syl j
  | 0 => by decide
  | k+1 => by
    rw [Finset.prod_range_succ, ← syl_prod k, syl_succ_sub, Nat.mul_comm]

theorem dvd_pred (m j : ℕ) (hj : j < m) : syl j ∣ syl m - 1 := by
  rw [syl_prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)

theorem syl_sum : ∀ m, (∑ j ∈ Finset.range m, (syl m - 1) / syl j) + 1 = syl m - 1
  | 0 => by decide
  | k+1 => by
    rw [Finset.sum_range_succ, syl_succ_sub]
    have hk := syl_sum k
    have e : ∀ j ∈ Finset.range k, syl k * (syl k - 1) / syl j = syl k * ((syl k - 1) / syl j) := by
      intro j hj
      exact Nat.mul_div_assoc _ (dvd_pred k j (Finset.mem_range.1 hj))
    have h := syl_ge k
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
      Nat.mul_div_cancel_left _ (by omega : 0 < syl k)]
    generalize (∑ j ∈ Finset.range k, (syl k - 1) / syl j) = S at hk ⊢
    generalize syl k = s at hk h ⊢
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    have hS : S = u := by omega
    subst hS
    rw [show S + 2 - 1 = S + 1 by omega]
    ring

theorem syl_big : ∀ k, 2 ^ (2 ^ k) ≤ syl (k+1) - 1
  | 0 => by decide
  | k+1 => by
    have ih := syl_big k
    rw [syl_succ_sub, show 2 ^ (2 ^ (k+1)) = (2 ^ (2 ^ k)) ^ 2 by rw [← pow_mul, ← pow_succ], sq]
    exact Nat.mul_le_mul (ih.trans (Nat.sub_le _ _)) ih

end OMA.Aux_arxiv_2109_13383

open OMA.S_arxiv_2109_13383 OMA.Aux_arxiv_2109_13383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    show syl j ∣ (syl (n-1) - 1) * (3 * syl (n-1) - 4) ^ 2
    exact Dvd.dvd.mul_right (dvd_pred (n-1) j hj) _
  · show (∑ j ∈ Finset.range (n - 1), (syl (n-1) - 1) * (3 * syl (n-1) - 4) ^ 2 / syl j)
        + (syl (n-1) - 1) * (3 * syl (n-1) - 4) + (syl (n-1) - 1) * (3 * syl (n-1) - 5)
        + (3 * syl (n-1) ^ 2 + 7 - 9 * syl (n-1)) = (syl (n-1) - 1) * (3 * syl (n-1) - 4) ^ 2
    have e : ∀ j ∈ Finset.range (n-1), (syl (n-1) - 1) * (3 * syl (n-1) - 4) ^ 2 / syl j
        = (3 * syl (n-1) - 4) ^ 2 * ((syl (n-1) - 1) / syl j) := by
      intro j hj
      rw [Nat.mul_comm]
      exact Nat.mul_div_assoc _ (dvd_pred _ _ (Finset.mem_range.1 hj))
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hk := syl_sum (n-1)
    have h := syl_ge (n-1)
    generalize (∑ j ∈ Finset.range (n-1), (syl (n-1) - 1) / syl j) = S at hk ⊢
    generalize syl (n-1) = s at hk h ⊢
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    have hS : S = u := by omega
    subst hS
    rw [show S + 2 - 1 = S + 1 by omega, show 3 * (S + 2) - 4 = 3 * S + 2 by omega,
      show 3 * (S + 2) - 5 = 3 * S + 1 by omega,
      show 3 * (S + 2) ^ 2 + 7 - 9 * (S + 2) = 3 * S ^ 2 + 3 * S + 1 from
        Nat.sub_eq_of_eq_add (by ring)]
    ring
  · intro h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    show 2 ^ (2 ^ (k + 2 - 1)) < 3 * syl (k + 2 - 1) ^ 2 + 7 - 9 * syl (k + 2 - 1)
    rw [show k + 2 - 1 = k + 1 by omega,
      show 2 ^ (2 ^ (k+1)) = (2 ^ (2 ^ k)) ^ 2 by rw [← pow_mul, ← pow_succ]]
    have hb := syl_big k
    have h2k : 2 ≤ 2 ^ (2 ^ k) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    generalize 2 ^ (2 ^ k) = P at hb h2k ⊢
    generalize syl (k+1) = s at hb ⊢
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
    rw [show 3 * (u + 3) ^ 2 + 7 - 9 * (u + 3) = 3 * u ^ 2 + 9 * u + 7 from
      Nat.sub_eq_of_eq_add (by ring)]
    have : P ≤ u + 2 := by omega
    nlinarith
