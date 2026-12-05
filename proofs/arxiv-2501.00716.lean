import OMAStatements.S_arxiv_2501_00716
import Mathlib

open Polynomial OMA.S_arxiv_2501_00716

namespace OMA

lemma hxi_succ' (n : ℕ) :
    hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
  rw [hxi]; ring

lemma hxi_coeff_add_three (n k : ℕ) :
    (hxi (n + 1)).coeff (k + 3) =
      ((k : ℤ) + 1) * (hxi n).coeff (k + 1) - ((k : ℤ) + 2) * (hxi n).coeff (k + 2) := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul, show k + 3 = (k + 1) + 2 from rfl, coeff_X_pow_mul,
    coeff_derivative, coeff_derivative]
  push_cast
  ring

lemma hxi_coeff_two (n : ℕ) : (hxi (n + 1)).coeff 2 = -(hxi n).coeff 1 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative]
  simp

lemma hxi_coeff_zero (n : ℕ) : (hxi (n + 1)).coeff 0 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  simp

lemma hxi_coeff_one (n : ℕ) : (hxi (n + 1)).coeff 1 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  simp

lemma hxi_one : hxi (0 + 1) = X ^ 3 - X ^ 2 := by
  have h0 : hxi 0 = X - 1 := by rw [hxi]
  rw [hxi_succ', h0]
  simp

lemma key (m : ℕ) :
    (∀ k, 2 * m + 3 < k → (hxi (m + 1)).coeff k = 0) ∧
    (hxi (m + 1)).coeff (2 * m + 3) = ((2 * m + 1).doubleFactorial : ℤ) ∧
    3 * (hxi (m + 1)).coeff (2 * m + 2) = -((2 * m + 3).doubleFactorial : ℤ) ∧
    (hxi (m + 1)).coeff (m + 2) = (-1) ^ (m + 1) * ((m + 1).factorial : ℤ) ∧
    (∀ k ≤ m + 1, (hxi (m + 1)).coeff k = 0) := by
  induction m with
  | zero =>
    have e : hxi (0 + 1) = X ^ 3 - X ^ 2 := hxi_one
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [e, coeff_sub, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [e]; simp [coeff_X_pow]
    · rw [e]; simp [coeff_X_pow, Nat.doubleFactorial]
    · rw [e]; simp [coeff_X_pow]
    · intro k hk
      rw [e, coeff_sub, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg (by omega), sub_zero]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hd1 : ((2 * m + 3).doubleFactorial : ℤ) = (2 * m + 3) * ((2 * m + 1).doubleFactorial : ℤ) := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 from rfl, Nat.doubleFactorial_add_two]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [hxi_coeff_add_three, h1 _ (by omega), h1 _ (by omega)]; simp
    · have hrec := hxi_coeff_add_three (m + 1) (2 * m + 2)
      rw [show 2 * (m + 1) + 3 = 2 * m + 2 + 3 by ring, hrec, h1 (2 * m + 2 + 2) (by omega),
        show 2 * m + 2 + 1 = 2 * m + 3 from rfl, h2,
        show 2 * (m + 1) + 1 = 2 * m + 3 by ring, hd1]
      push_cast; ring
    · have hrec := hxi_coeff_add_three (m + 1) (2 * m + 1)
      have hd3 : ((2 * (m + 1) + 3).doubleFactorial : ℤ)
          = (2 * m + 5) * ((2 * m + 3).doubleFactorial : ℤ) := by
        rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, Nat.doubleFactorial_add_two]
        push_cast; ring
      rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by ring, hrec, hd3,
        show 2 * m + 1 + 2 = 2 * m + 3 from rfl, h2, show 2 * m + 1 + 1 = 2 * m + 2 from rfl]
      push_cast
      linear_combination (2 * (m : ℤ) + 2) * h3 + 3 * hd1
    · have hrec := hxi_coeff_add_three (m + 1) m
      rw [show m + 1 + 2 = m + 3 from rfl, hrec, h5 (m + 1) le_rfl, h4,
        Nat.factorial_succ (m + 1)]
      push_cast; ring
    · intro k hk
      rcases k with _ | _ | _ | j
      · exact hxi_coeff_zero _
      · exact hxi_coeff_one _
      · exact (hxi_coeff_two (m + 1)).trans (by rw [h5 1 (by omega)]; simp)
      · have hrec := hxi_coeff_add_three (m + 1) j
        have h0 : (hxi (m + 1 + 1)).coeff (j + 3) = 0 := by
          rw [hrec, h5 (j + 1) (by omega), h5 (j + 2) (by omega)]; simp
        exact h0

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := OMA.key m
  have e1 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
  have e3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact h1 k (by omega)
    · apply le_natDegree_of_ne_zero
      rw [e1, h2]
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · rw [e1, e3]; exact h2
  · rw [e1, e2]; exact h3
  · exact h4
  · exact h5
  · intro h2n
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hrec := OMA.hxi_coeff_add_three (j + 1) (j + 1)
    have h4' : (hxi (j + 1)).coeff (j + 1 + 1) = (-1) ^ (j + 1) * ((j + 1).factorial : ℤ) :=
      (OMA.key j).2.2.2.1
    have a1 : j + 1 + 1 - 1 = j + 1 := by omega
    have a2 : j + 1 + 1 + 2 = j + 1 + 3 := by omega
    have a3 : j + 1 + 1 + 1 = j + 1 + 2 := by omega
    rw [a1, a2, a3, hrec, h4', Nat.factorial_succ (j + 1)]
    push_cast; ring
