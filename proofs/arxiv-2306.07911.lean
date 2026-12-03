import OMAStatements.S_arxiv_2306_07911

namespace OMA.Aux2306_07911
open Nat

theorem fact_two_mul (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  rcases n with _ | n
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

theorem key (n : ℕ) : (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  have hcb := succ_mul_catalan_eq_centralBinom n
  have hch : n.centralBinom * n ! * n ! = (2 * n)! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rwa [show 2 * n - n = n by omega] at this
  rw [fact_two_mul] at hch
  have hpos : 0 < n ! := Nat.factorial_pos n
  have h2 : n ! * n.centralBinom = 2 ^ n * (2 * n - 1)‼ := by
    have : (n ! * n.centralBinom) * n ! = (2 ^ n * (2 * n - 1)‼) * n ! := by
      linear_combination hch
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [Nat.factorial_succ]
  calc (n + 1) * n ! * catalan n = n ! * ((n + 1) * catalan n) := by ring
    _ = _ := by rw [hcb, h2]; ring

end OMA.Aux2306_07911

open OMA.S_arxiv_2306_07911 OMA.Aux2306_07911 Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  unfold attachmentCount
  split_ifs with hk
  · subst hk
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.zero_sub, catalan_zero, one_mul,
      Nat.add_sub_cancel]
    rw [Nat.div_one, key n, show 2 * (n + 1) - 3 = 2 * n - 1 by omega]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hD : (2 * (k' + 1))! * catalan (2 * (k' + 1) - 1) = (4 * k' + 1)‼ * 2 ^ (2 * k' + 1) := by
      have := key (2 * k' + 1)
      rw [show 2 * k' + 1 + 1 = 2 * (k' + 1) by ring, show 2 * (2 * k' + 1) - 1 = 4 * k' + 1 by omega] at this
      rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega, this]
    have hP : ∀ m : ℕ, (∏ i ∈ Finset.range m, 2 * (4 * (k' + 1) - 1 + 2 * i)) *
        ((4 * k' + 1)‼ * 2 ^ (2 * k' + 1)) = (4 * k' + 2 * m + 1)‼ * 2 ^ (2 * k' + m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, show 4 * k' + 2 * (m + 1) + 1 = (4 * k' + 2 * m + 1) + 2 by ring,
          Nat.doubleFactorial_add_two, show 4 * (k' + 1) - 1 + 2 * m = 4 * k' + 2 * m + 3 by omega]
        calc (∏ i ∈ Finset.range m, 2 * (4 * (k' + 1) - 1 + 2 * i)) * (2 * (4 * k' + 2 * m + 3)) *
              ((4 * k' + 1)‼ * 2 ^ (2 * k' + 1))
            = ((∏ i ∈ Finset.range m, 2 * (4 * (k' + 1) - 1 + 2 * i)) *
              ((4 * k' + 1)‼ * 2 ^ (2 * k' + 1))) * (2 * (4 * k' + 2 * m + 3)) := by ring
          _ = _ := by rw [ih]; ring
    rw [hD, show 4 * (k' + 1) + 2 * m - 3 = 4 * k' + 2 * m + 1 by omega,
      show 2 * (k' + 1) + m - 1 = 2 * k' + m + 1 by omega, ← hP m]
    rw [Nat.mul_div_cancel _ (by positivity)]
