import OMAStatements.S_arxiv_2306_07911
import Mathlib

open Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  have hA : ∀ j : ℕ, (j + 1)! * centralBinom (j + 1) = (2 * j + 1)‼ * 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp [Nat.centralBinom]
    | succ j ih =>
      have h1 : (j + 1 + 1) * centralBinom (j + 1 + 1) =
          2 * (2 * (j + 1) + 1) * centralBinom (j + 1) := Nat.succ_mul_centralBinom_succ (j + 1)
      have h2 : (2 * (j + 1) + 1)‼ = (2 * j + 1 + 2) * (2 * j + 1)‼ := by
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]
        exact Nat.doubleFactorial_add_two _
      rw [Nat.factorial_succ (j + 1), h2, pow_succ]
      calc (j + 1 + 1) * (j + 1)! * centralBinom (j + 1 + 1)
          = (j + 1)! * ((j + 1 + 1) * centralBinom (j + 1 + 1)) := by ring
        _ = (j + 1)! * (2 * (2 * (j + 1) + 1) * centralBinom (j + 1)) := by rw [h1]
        _ = 2 * (2 * (j + 1) + 1) * ((j + 1)! * centralBinom (j + 1)) := by ring
        _ = 2 * (2 * (j + 1) + 1) * ((2 * j + 1)‼ * 2 ^ (j + 1)) := by rw [ih]
        _ = (2 * j + 1 + 2) * (2 * j + 1)‼ * (2 ^ (j + 1) * 2) := by ring
  have hB : ∀ n : ℕ, 1 ≤ n → n ! * catalan (n - 1) = (2 * n - 3)‼ * 2 ^ (n - 1) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rcases j with _ | j
    · simp
    · have h := hA j
      have h3 : (j + 1 + 1) * catalan (j + 1) = centralBinom (j + 1) :=
        succ_mul_catalan_eq_centralBinom (j + 1)
      rw [show 2 * (j + 1 + 1) - 3 = 2 * j + 1 by omega, show j + 1 + 1 - 1 = j + 1 by omega,
        ← h, ← h3, Nat.factorial_succ (j + 1)]
      ring
  intro k m hkm
  unfold OMA.S_arxiv_2306_07911.attachmentCount
  rcases k with _ | k
  · have hm : 1 ≤ m := by omega
    have e1 : 4 * 0 + 2 * m - 3 = 2 * m - 3 := by omega
    have e2 : 2 * 0 + m - 1 = m - 1 := by omega
    have e3 : (2 * 0)! * catalan (2 * 0 - 1) = 1 := by simp
    rw [if_pos rfl, e1, e2, e3, Nat.div_one]
    exact hB m hm
  · have hd : (2 * (k + 1))! * catalan (2 * (k + 1) - 1) = (4 * k + 1)‼ * 2 ^ (2 * k + 1) := by
      rw [hB (2 * (k + 1)) (by omega), show 2 * (2 * (k + 1)) - 3 = 4 * k + 1 by omega,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hC : ∀ m : ℕ, (∏ i ∈ Finset.range m, 2 * (4 * (k + 1) - 1 + 2 * i)) *
        ((4 * k + 1)‼ * 2 ^ (2 * k + 1)) = (4 * k + 2 * m + 1)‼ * 2 ^ (2 * k + m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h2 : (4 * k + 2 * (m + 1) + 1)‼ =
            (4 * k + 2 * m + 1 + 2) * (4 * k + 2 * m + 1)‼ := by
          rw [show 4 * k + 2 * (m + 1) + 1 = 4 * k + 2 * m + 1 + 2 by ring]
          exact Nat.doubleFactorial_add_two _
        rw [Finset.prod_range_succ, h2, show 2 * k + (m + 1) + 1 = 2 * k + m + 1 + 1 by ring,
          pow_succ, show 4 * (k + 1) - 1 + 2 * m = 4 * k + 2 * m + 1 + 2 by omega]
        generalize (∏ i ∈ Finset.range m, 2 * (4 * (k + 1) - 1 + 2 * i)) = P at ih ⊢
        calc P * (2 * (4 * k + 2 * m + 1 + 2)) * ((4 * k + 1)‼ * 2 ^ (2 * k + 1))
            = (P * ((4 * k + 1)‼ * 2 ^ (2 * k + 1))) * (2 * (4 * k + 2 * m + 1 + 2)) := by ring
          _ = ((4 * k + 2 * m + 1)‼ * 2 ^ (2 * k + m + 1)) * (2 * (4 * k + 2 * m + 1 + 2)) := by
            rw [ih]
          _ = (4 * k + 2 * m + 1 + 2) * (4 * k + 2 * m + 1)‼ * (2 ^ (2 * k + m + 1) * 2) := by
            ring
    have e1 : 4 * (k + 1) + 2 * m - 3 = 4 * k + 2 * m + 1 := by omega
    have e2 : 2 * (k + 1) + m - 1 = 2 * k + m + 1 := by omega
    rw [if_neg (Nat.succ_ne_zero k), hd, e1, e2, ← hC m]
    exact (Nat.mul_div_cancel _ (by positivity)).symm
