import OMAStatements.S_arxiv_2306_07911
import Mathlib

/-!
Key identity: `(j + 1)! * catalan j = j! * centralBinom j = (2j - 1)‼ * 2 ^ j`, by induction using
`(n + 1) * centralBinom (n + 1) = 2 (2n + 1) centralBinom n`. For `k = 0` this is the claim.
For `k = n + 1`, the denominator equals `(4n + 1)‼ * 2 ^ (2n + 1)`, the numerator double factorial
splits as `(4n + 1)‼` times the product of the odd factors, and the quotient is `2 ^ m` times that
product, which is the product of the doubled factors.
-/

open Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  have M : ∀ j : ℕ, j ! * centralBinom j = (2 * j - 1)‼ * 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      calc (j + 1)! * centralBinom (j + 1) = j ! * ((j + 1) * centralBinom (j + 1)) := by
            rw [Nat.factorial_succ]; ring
        _ = j ! * (2 * (2 * j + 1) * centralBinom j) := by rw [Nat.succ_mul_centralBinom_succ]
        _ = 2 * (2 * j + 1) * (j ! * centralBinom j) := by ring
        _ = (2 * (j + 1) - 1)‼ * 2 ^ (j + 1) := by
            rw [ih, h1, Nat.doubleFactorial_add_one]; ring
  have L : ∀ j : ℕ, (j + 1)! * catalan j = j ! * centralBinom j := by
    intro j
    rw [← succ_mul_catalan_eq_centralBinom, Nat.factorial_succ]; ring
  intro k m hkm
  unfold OMA.S_arxiv_2306_07911.attachmentCount
  split_ifs with hk
  · subst hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e1 : 4 * 0 + 2 * (j + 1) - 3 = 2 * j - 1 := by omega
    have e2 : 2 * 0 + (j + 1) - 1 = j := by omega
    have e3 : j + 1 - 1 = j := by omega
    have d : (2 * 0)! * catalan (2 * 0 - 1) = 1 := by simp
    rw [e1, e2, e3, d, Nat.div_one, L, M]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have P : ∀ m : ℕ, (4 * (n + 1) + 2 * m - 3)‼ =
        (4 * n + 1)‼ * ∏ i ∈ Finset.range m, (4 * (n + 1) - 1 + 2 * i) := by
      intro m
      induction m with
      | zero => rw [Finset.prod_range_zero, mul_one, show 4 * (n + 1) + 2 * 0 - 3 = 4 * n + 1 by omega]
      | succ m ih =>
        rw [show 4 * (n + 1) + 2 * (m + 1) - 3 = (4 * (n + 1) + 2 * m - 3) + 2 by omega,
          Nat.doubleFactorial_add_two, ih, Finset.prod_range_succ,
          show 4 * (n + 1) + 2 * m - 3 + 2 = 4 * (n + 1) - 1 + 2 * m by omega]
        ring
    have den : (2 * (n + 1))! * catalan (2 * (n + 1) - 1) = (4 * n + 1)‼ * 2 ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.add_sub_cancel, L, M,
        show 2 * (2 * n + 1) - 1 = 4 * n + 1 by omega]
    have hpos : 0 < (4 * n + 1)‼ * 2 ^ (2 * n + 1) := by positivity
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, den, P,
      show 2 * (n + 1) + m - 1 = (2 * n + 1) + m by omega, pow_add]
    rw [show (4 * n + 1)‼ * (∏ i ∈ Finset.range m, (4 * (n + 1) - 1 + 2 * i)) *
        (2 ^ (2 * n + 1) * 2 ^ m) = ((4 * n + 1)‼ * 2 ^ (2 * n + 1)) *
        (2 ^ m * ∏ i ∈ Finset.range m, (4 * (n + 1) - 1 + 2 * i)) by ring,
      Nat.mul_div_cancel_left _ hpos]
