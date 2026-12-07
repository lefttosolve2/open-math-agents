import OMAStatements.S_oeis_a289683

-- Problem: A289683: Mixing moments of the busy period of mean steady-state 1/2 in an M/M/1 waiting process.
-- Upstream: formal-conjectures statements/oeis-a289683.lean:0 (declaration OMA.S_oeis_a289683.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Proof idea: with u(N,k) = binomial(N+k,2k) catalan(k) one has b(N+1) = c(N) = Sum_k u(N,k)/2^k, and
-- the terms satisfy (N+1)u(N,k) + (N-2)u(N-2,k) = (2N-1)(u(N-1,k) + 2u(N-1,k-1)) (a linear combination
-- of three binomial ratio identities and the Catalan recurrence). Summing gives
-- (M+3)c(M+2) - 2(2M+3)c(M+1) + M c(M) = 0, which is the conjecture after multiplying by (m+2)(m+1)!.

namespace P1A289683

open OMA.S_oeis_a289683

/-- u N k = binomial(N + k, 2k) * catalan k; it is 0 for k > N. -/
def u (N k : ℕ) : ℚ := ((N + k).choose (2 * k) : ℚ) * (catalan k : ℚ)

def v (N k : ℕ) : ℚ := u N k * (1 / 2) ^ k

def c (N : ℕ) : ℚ := ∑ k ∈ Finset.range (N + 1), v N k

theorem cat_q (k : ℕ) :
    ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ) := by
  have e1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have e2 := succ_mul_catalan_eq_centralBinom k
  have e3 := Nat.succ_mul_centralBinom_succ k
  qify at e1 e2 e3
  apply mul_left_cancel₀ (show ((k : ℚ) + 1) ≠ 0 by positivity)
  linear_combination ((k : ℚ) + 1) * e1 + e3 - 2 * (2 * (k : ℚ) + 1) * e2

theorem u_zero (N : ℕ) : u N 0 = 1 := by
  simp [u, catalan_zero]

theorem u_eq_zero (N k : ℕ) (h : N < k) : u N k = 0 := by
  unfold u
  rw [Nat.choose_eq_zero_of_lt (show N + k < 2 * k by omega)]
  simp

theorem u_diag (N : ℕ) : u N N = (catalan N : ℚ) := by
  unfold u
  rw [show N + N = 2 * N by omega, Nat.choose_self]
  simp

/-- The pointwise identity behind the recurrence. -/
theorem pw (M j : ℕ) :
    ((M : ℚ) + 3) * u (M + 2) (j + 1) + (M : ℚ) * u M (j + 1)
      = (2 * (M : ℚ) + 3) * (u (M + 1) (j + 1) + 2 * u (M + 1) j) := by
  rcases (show j ≤ M ∨ j = M + 1 ∨ M + 2 ≤ j by omega) with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, M = j + d := ⟨M - j, by omega⟩
    have h1 := Nat.choose_mul_succ_eq (2 * j + d + 2) (2 * j + 2)
    have h2 := Nat.choose_mul_succ_eq (2 * j + d + 1) (2 * j + 2)
    have h3 := Nat.choose_succ_right_eq (2 * j + d + 2) (2 * j + 1)
    have h4 := Nat.add_one_mul_choose_eq (2 * j + d + 1) (2 * j)
    rw [show 2 * j + d + 2 + 1 - (2 * j + 2) = d + 1 by omega] at h1
    rw [show 2 * j + d + 1 + 1 - (2 * j + 2) = d by omega] at h2
    rw [show 2 * j + d + 2 - (2 * j + 1) = d + 1 by omega] at h3
    qify at h1 h2 h3 h4
    have hc := cat_q j
    unfold u
    rw [show j + d + 2 + (j + 1) = 2 * j + d + 3 by omega,
      show j + d + (j + 1) = 2 * j + d + 1 by omega,
      show j + d + 1 + (j + 1) = 2 * j + d + 2 by omega,
      show j + d + 1 + j = 2 * j + d + 1 by omega,
      show 2 * (j + 1) = 2 * j + 2 by omega]
    push_cast
    apply mul_left_cancel₀ (show ((d : ℚ) + 1) * (2 * (j : ℚ) + d + 2) ≠ 0 by positivity)
    linear_combination (-((j : ℚ) + d + 3) * (2 * (j : ℚ) + d + 2) * (catalan (j + 1) : ℚ)) * h1
      + ((j : ℚ) + d) * ((d : ℚ) + 1) * (catalan (j + 1) : ℚ) * h2
      + 2 * (2 * ((j : ℚ) + d) + 3) * (2 * (j : ℚ) + 1) * (catalan j : ℚ) * h3
      - 2 * (2 * ((j : ℚ) + d) + 3) * ((d : ℚ) + 1) * (catalan j : ℚ) * h4
      + 2 * (2 * ((j : ℚ) + d) + 3) * ((j : ℚ) + 1)
        * ((2 * j + d + 2).choose (2 * j + 2) : ℚ) * hc
  · subst h
    rw [u_eq_zero M (M + 1 + 1) (by omega), u_eq_zero (M + 1) (M + 1 + 1) (by omega),
      show M + 1 + 1 = M + 2 by omega, u_diag, u_diag]
    have hc := cat_q (M + 1)
    rw [show M + 1 + 1 = M + 2 by omega] at hc
    push_cast at hc
    linear_combination hc
  · rw [u_eq_zero (M + 2) (j + 1) (by omega), u_eq_zero M (j + 1) (by omega),
      u_eq_zero (M + 1) (j + 1) (by omega), u_eq_zero (M + 1) j (by omega)]
    ring

theorem shift (N L : ℕ) (h : N ≤ L) :
    c N = (∑ j ∈ Finset.range L, v N (j + 1)) + 1 := by
  have pad : c N = ∑ k ∈ Finset.range (L + 1), v N k := by
    induction L, h using Nat.le_induction with
    | base => rfl
    | succ l h ih => rw [Finset.sum_range_succ, ← ih, v, u_eq_zero _ _ (by omega)]; ring
  simpa [v, u_zero] using pad.trans (Finset.sum_range_succ' (v N) L)

theorem crec (M : ℕ) :
    ((M : ℚ) + 3) * c (M + 2) - 2 * (2 * (M : ℚ) + 3) * c (M + 1) + (M : ℚ) * c M = 0 := by
  have step (j : ℕ) :
      ((M : ℚ) + 3) * v (M + 2) (j + 1) + M * v M (j + 1) =
      (2 * (M : ℚ) + 3) * v (M + 1) (j + 1) + (2 * (M : ℚ) + 3) * v (M + 1) j := by
    simp only [v, pow_succ]
    linear_combination (1 / 2 : ℚ) ^ j * (1 / 2) * pw M j
  have e := Finset.sum_congr (s₁ := Finset.range (M + 2)) rfl (fun j _ => step j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e
  have mid := shift (M + 1) (M + 2) (by omega)
  rw [shift (M + 2) _ (le_refl _), shift M (M + 2) (by omega)]
  change (∑ j ∈ Finset.range (M + 2), v (M + 1) j) = _ at mid
  unfold c
  linear_combination e - (2 * (M : ℚ) + 3) * mid

theorem bc (N : ℕ) : b (N + 1) = c N := by
  simp only [b, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, c, v, u]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm_of_eq_add (show N + k = (N - k) + 2 * k by omega)]

end P1A289683

open OMA.S_oeis_a289683 P1A289683 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289683.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  cases m with
  | zero => norm_num [a, b, Nat.factorial, Finset.sum_range_succ, catalan_zero, catalan_one, Nat.choose]
  | succ m =>
    change a (m + 3) + 2 * (-2 * ((m + 3 : ℕ) : ℚ) + 3) * a (m + 2) +
      (((m + 3 : ℕ) : ℚ) - 1) * (((m + 3 : ℕ) : ℚ) - 3) * a (m + 1) = 0
    simp only [a, bc (m + 2), bc (m + 1), bc m, Nat.factorial_succ (m + 2),
      Nat.factorial_succ (m + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linear_combination ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) * crec m
