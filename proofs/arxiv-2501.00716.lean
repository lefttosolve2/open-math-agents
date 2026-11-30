import OMAStatements.S_arxiv_2501_00716
import Mathlib

-- Theorem Polynomiality of arXiv:2501.00716. Since t²(t-1) p' = t³ p' - t² p', the coefficients obey
-- c'_{k+2} = k c_k - (k+1) c_{k+1} and c'_0 = c'_1 = 0. Induction on n ≥ 1 (from ξ̂_1 = t³ - t²) gives
-- the vanishing above 2n+1 and at most n, the top coefficients (2n-1)!!, -(2n+1)!!/3, the lowest
-- (-1)^n n!, and then the recursion for a_n.

namespace OMA.Proof_arxiv_2501_00716

open Polynomial OMA.S_arxiv_2501_00716

lemma step_eq (p : ℤ[X]) : X ^ 2 * (X - 1) * derivative p =
    X ^ 3 * derivative p - X ^ 2 * derivative p := by ring

lemma coeff_succ (n k : ℕ) : (hxi (n + 1)).coeff (k + 2) =
    (k : ℤ) * (hxi n).coeff k - (k + 1) * (hxi n).coeff (k + 1) := by
  rcases k with _ | k
  · rw [hxi, step_eq, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by omega),
      if_pos (by omega), coeff_derivative]
    simp
  · rw [hxi, step_eq, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega),
      if_pos (by omega), coeff_derivative, coeff_derivative, show k + 1 + 2 - 3 = k by omega,
      show k + 1 + 2 - 2 = k + 1 by omega]
    push_cast; ring

lemma coeff_succ_lt (n k : ℕ) (hk : k < 2) : (hxi (n + 1)).coeff k = 0 := by
  rw [hxi, step_eq, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by omega),
    if_neg (by omega)]
  simp

lemma coeff_succ' (n k : ℕ) : (hxi (n + 1)).coeff k =
    if 2 ≤ k then ((k - 2 : ℕ) : ℤ) * (hxi n).coeff (k - 2) - (k - 1 : ℕ) * (hxi n).coeff (k - 1)
    else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [coeff_succ, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    push_cast; ring
  · exact coeff_succ_lt n k (by omega)

/-- The invariant for `n ≥ 1`. -/
def Inv (n : ℕ) : Prop :=
  (∀ k, 2 * n + 1 < k → (hxi n).coeff k = 0) ∧
  (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) ∧
  3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) ∧
  (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
  (∀ k ≤ n, (hxi n).coeff k = 0)

lemma hxi_one : hxi 1 = X ^ 3 - X ^ 2 := by
  simp only [hxi, derivative_sub, derivative_X, derivative_one, sub_zero]; ring

lemma inv_one : Inv 1 := by
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  all_goals simp only [hxi_one, coeff_sub, coeff_X_pow]
  · rw [if_neg (by omega), if_neg (by omega)]; simp
  · simp
  · simp
  · simp
  · rw [if_neg (by omega), if_neg (by omega)]; simp

lemma inv_succ (n : ℕ) (hn : 1 ≤ n) (h : Inv n) : Inv (n + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [coeff_succ', if_pos (by omega), h1 _ (by omega), h1 _ (by omega)]; simp
  · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, coeff_succ, h2, h1 _ (by omega),
      show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * n - 1 + 2 = 2 * n + 1 by omega]
    push_cast; ring
  · rw [show 2 * (n + 1) = 2 * n + 2 by ring, coeff_succ, show 2 * n + 1 + 2 = (2 * n + 1) + 2 by ring,
      Nat.doubleFactorial_add_two, show 2 * n + 1 = (2 * n - 1) + 2 by omega,
      Nat.doubleFactorial_add_two, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at *
    push_cast at h3 h2 ⊢
    linear_combination (2 * n : ℤ) * h3 - 3 * (2 * n + 1 : ℤ) * h2
  · rw [show n + 1 + 1 = n + 2 by ring, coeff_succ, h5 n le_rfl, h4, Nat.factorial_succ]
    push_cast; ring
  · rw [coeff_succ']
    split_ifs
    · rw [h5 _ (by omega), h5 _ (by omega)]; simp
    · rfl

lemma inv_all : ∀ n, 1 ≤ n → Inv n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact inv_one
  | succ n hn ih => exact inv_succ n hn ih

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    (hxi n).natDegree = 2 * n + 1 ∧
    (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) ∧
    3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) ∧
    (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
    (∀ k ≤ n, (hxi n).coeff k = 0) ∧
    (2 ≤ n → (hxi n).coeff (n + 2) =
      -((n + 1) * (hxi (n - 1)).coeff (n + 1) + (-1) ^ n * (n.factorial : ℤ))) := by
  intro n hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_all n hn
  refine ⟨?_, h2, h3, h4, h5, fun h2n => ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact h1 k (by exact_mod_cast hk)
    · rw [h2]; exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, -, -, g4, g5⟩ := inv_all m (by omega)
    rw [show m + 1 + 2 = (m + 1) + 2 by ring, coeff_succ, show m + 1 - 1 = m by omega,
      show m + 1 + 1 = m + 2 by ring, g4, Nat.factorial_succ]
    push_cast; ring

end OMA.Proof_arxiv_2501_00716

open OMA.Proof_arxiv_2501_00716 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := main_proof
