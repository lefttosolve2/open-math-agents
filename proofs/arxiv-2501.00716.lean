import OMAStatements.S_arxiv_2501_00716

namespace OMA.X_arxiv_2501_00716

open Polynomial OMA.S_arxiv_2501_00716

lemma step_eq (n : ℕ) :
    hxi (n + 1) = X ^ 3 * (hxi n).derivative - X ^ 2 * (hxi n).derivative := by
  rw [hxi]
  ring

lemma coeff_step (n k : ℕ) :
    (hxi (n + 1)).coeff (k + 3) =
      (hxi n).coeff (k + 1) * ((k + 1 : ℕ) : ℤ) -
        (hxi n).coeff (k + 2) * ((k + 2 : ℕ) : ℤ) := by
  rw [step_eq, coeff_sub, coeff_X_pow_mul,
    show k + 3 = (k + 1) + 2 by omega, coeff_X_pow_mul, coeff_derivative, coeff_derivative]
  push_cast
  rfl

lemma coeff_low (n k : ℕ) (hk : k < 2) : (hxi (n + 1)).coeff k = 0 := by
  rw [step_eq, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
    if_neg (by omega : ¬ 3 ≤ k), if_neg (by omega : ¬ 2 ≤ k), sub_zero]

lemma coeff_two (n : ℕ) : (hxi (n + 1)).coeff 2 = -(hxi n).coeff 1 := by
  rw [step_eq, coeff_sub, coeff_X_pow_mul', if_neg (by decide : ¬ 3 ≤ 2)]
  change 0 - (X ^ 2 * (hxi n).derivative).coeff (0 + 2) = _
  rw [coeff_X_pow_mul, coeff_derivative]
  simp

lemma double_next (k : ℕ) :
    ((k + 2).doubleFactorial : ℤ) = (k.doubleFactorial : ℤ) * ((k + 2 : ℕ) : ℤ) := by
  rw [Nat.doubleFactorial_add_two, Nat.cast_mul, mul_comm]

lemma initial : hxi 1 = X ^ 3 - X ^ 2 := by
  rw [show 1 = 0 + 1 by rfl, step_eq]
  simp [hxi]

lemma top_two_base :
    (hxi 1).natDegree = 3 ∧ (hxi 1).coeff 3 = 1 ∧ (hxi 1).coeff 2 = -1 := by
  rw [initial]
  refine ⟨?_, by norm_num [coeff_X_pow], by norm_num [coeff_X_pow]⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [sub_eq_add_neg]
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  · norm_num [coeff_X_pow]

lemma next_top {n : ℕ} (hn : 1 ≤ n)
    (hdeg : (hxi n).natDegree = 2 * n + 1)
    (htop : (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ)) :
    (hxi (n + 1)).coeff (2 * (n + 1) + 1) = ((2 * (n + 1) - 1).doubleFactorial : ℤ) := by
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, coeff_step, htop,
    coeff_eq_zero_of_natDegree_lt (by omega : (hxi n).natDegree < 2 * n + 2),
    zero_mul, sub_zero, show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, double_next,
    show 2 * n + 1 = (2 * n - 1) + 2 by omega]

lemma next_degree {n : ℕ} (hdeg : (hxi n).natDegree = 2 * n + 1)
    (htop : (hxi (n + 1)).coeff (2 * (n + 1) + 1) = ((2 * (n + 1) - 1).doubleFactorial : ℤ)) :
    (hxi (n + 1)).natDegree = 2 * (n + 1) + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [coeff_step, coeff_eq_zero_of_natDegree_lt (by omega : (hxi n).natDegree < j + 1),
      coeff_eq_zero_of_natDegree_lt (by omega : (hxi n).natDegree < j + 2)]
    ring
  · rw [htop]
    positivity

lemma next_second {n : ℕ} (hn : 1 ≤ n)
    (htop : (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ))
    (hsecond : 3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ)) :
    3 * (hxi (n + 1)).coeff (2 * (n + 1)) = -((2 * (n + 1) + 1).doubleFactorial : ℤ) := by
  have hc := coeff_step n (2 * n - 1)
  rw [show 2 * n - 1 + 3 = 2 * (n + 1) by omega,
    show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n - 1 + 2 = 2 * n + 1 by omega, htop] at hc
  have hd : ((2 * n - 1).doubleFactorial : ℤ) * ((2 * n + 1 : ℕ) : ℤ) =
      ((2 * n + 1).doubleFactorial : ℤ) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, double_next]
  rw [hd] at hc
  calc
    3 * (hxi (n + 1)).coeff (2 * (n + 1)) =
        (3 * (hxi n).coeff (2 * n)) * ((2 * n : ℕ) : ℤ) -
          3 * ((2 * n + 1).doubleFactorial : ℤ) := by rw [hc]; ring
    _ = -((2 * (n + 1) + 1).doubleFactorial : ℤ) := by
      rw [hsecond, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, double_next]
      push_cast
      ring

lemma next_vanish {n : ℕ} (hn : 1 ≤ n) (hv : ∀ k ≤ n, (hxi n).coeff k = 0) :
    ∀ k ≤ n + 1, (hxi (n + 1)).coeff k = 0 := by
  intro k hk
  by_cases hk' : k < 2
  · exact coeff_low n k hk'
  · by_cases h2 : k = 2
    · subst k
      rw [coeff_two, hv 1 hn, neg_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [coeff_step, hv (j + 1) (by omega), hv (j + 2) (by omega)]
      ring

lemma next_bottom {n : ℕ} (hn : 1 ≤ n) (hv : ∀ k ≤ n, (hxi n).coeff k = 0)
    (hb : (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ)) :
    (hxi (n + 1)).coeff (n + 1 + 1) = (-1) ^ (n + 1) * ((n + 1).factorial : ℤ) := by
  have hc := coeff_step n (n - 1)
  rw [show n - 1 + 3 = n + 1 + 1 by omega, show n - 1 + 1 = n by omega,
    show n - 1 + 2 = n + 1 by omega, hv n le_rfl, zero_mul, zero_sub, hb] at hc
  rw [hc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

end OMA.X_arxiv_2501_00716

open OMA.S_arxiv_2501_00716 OMA.X_arxiv_2501_00716 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    by_cases hn : 1 ≤ n
    · obtain ⟨hdeg, htop, hsecond, hb, hv, _⟩ := ih hn
      have htopNext := next_top hn hdeg htop
      have hbNext := next_bottom hn hv hb
      refine ⟨next_degree hdeg htopNext, htopNext, next_second hn htop hsecond,
        hbNext, next_vanish hn hv, fun _ => ?_⟩
      change (hxi (n + 1)).coeff (n + 3) =
        -(((n : ℤ) + 2) * (hxi (n + 1 - 1)).coeff (n + 2) +
          (-1) ^ (n + 1) * ((n + 1).factorial : ℤ))
      have hc := coeff_step n (n - 1)
      rw [show n - 1 + 3 = n + 1 + 1 by omega,
        show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
        hv n le_rfl, zero_mul, zero_sub] at hc
      rw [coeff_step, ← hbNext, hc, Nat.add_sub_cancel]
      push_cast
      ring
    · have hn0 : n = 0 := by omega
      subst n
      obtain ⟨hdeg, htop, hnext⟩ := top_two_base
      refine ⟨hdeg, ?_, ?_, ?_, ?_, by omega⟩
      · simpa [Nat.doubleFactorial] using htop
      · norm_num [show 2 * (0 + 1) = 2 by decide, hnext, Nat.doubleFactorial]
      · simpa using hnext
      · intro k hk
        exact coeff_low 0 k (by omega)
