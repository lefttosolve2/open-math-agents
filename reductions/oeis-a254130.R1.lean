import OMAStatements.S_oeis_a254130

-- Reduction oeis-a254130.R1 of A254130: Numbers whose factorials are exclusionary: numbers n such that n and n! have no digits in common.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: 16 is exclusionary (16! = 20922789888000), and every n ≥ 10 having a decimal
-- digit 0 is not (10 ∣ n!, so n! ends in 0). What remains concerns zero-free n only:
-- a finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a254130_R1

/-- Finite range: a zero-free `n` with `16 < n < 10^6` shares a decimal digit with `n!`. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 < n → n < 10 ^ 6 → 0 ∉ Nat.digits 10 n →
    ∃ d, d ∈ Nat.digits 10 n ∧ d ∈ Nat.digits 10 n.factorial

/-- Tail: a zero-free `n ≥ 10^6` shares a decimal digit with `n!`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 6 ≤ n → 0 ∉ Nat.digits 10 n →
    ∃ d, d ∈ Nat.digits 10 n ∧ d ∈ Nat.digits 10 n.factorial

/-- For `n ≥ 5`, the last decimal digit of `n!` is `0`. -/
theorem zero_mem_digits_factorial {n : ℕ} (hn : 5 ≤ n) : 0 ∈ Nat.digits 10 n.factorial := by
  have h10 : 10 ∣ n.factorial :=
    (show (10 : ℕ) ∣ Nat.factorial 5 by decide).trans (Nat.factorial_dvd_factorial hn)
  rw [Nat.digits_def' (by norm_num) (Nat.factorial_pos n)]
  simp [Nat.eq_zero_of_dvd_of_lt, Nat.mod_eq_zero_of_dvd h10]

theorem sixteen_mem : OMA.S_oeis_a254130.ExclusionaryFactorial 16 := by
  intro d hd
  have h16 : Nat.factorial 16 = 20922789888000 := by decide
  rw [h16]
  norm_num at hd ⊢
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254130.main := by
  intro h1 h2
  refine ⟨sixteen_mem, ?_⟩
  intro n hn
  by_contra hle
  have hlt : 16 < n := not_le.mp hle
  -- a common digit contradicts exclusionarity
  have key : ∀ d, d ∈ Nat.digits 10 n → d ∈ Nat.digits 10 n.factorial → False :=
    fun d h h' => hn d h h'
  by_cases h0 : 0 ∈ Nat.digits 10 n
  · exact key 0 h0 (zero_mem_digits_factorial (by omega))
  · obtain ⟨d, hd, hd'⟩ :=
      if hsmall : n < 10 ^ 6 then h1 n hlt hsmall h0 else h2 n (not_lt.mp hsmall) h0
    exact key d hd hd'

end OMA.R_oeis_a254130_R1
