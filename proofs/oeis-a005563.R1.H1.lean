import OMAReductions.R_oeis_a005563_R1
import Mathlib

/-! For k ≤ 7 the value k! + 1 is at most 5041, so n ≤ 71 and a finite check remains. -/

theorem A005563Small : ∀ n k : ℕ, k ≤ 7 → n ^ 2 = k.factorial + 1 →
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7 := by
  intro n k hk h
  have hn : n ≤ 71 := by
    by_contra hc
    have h72 : 72 ≤ n := by omega
    have h1 : 72 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h72 2
    have h2 : k.factorial ≤ Nat.factorial 7 := Nat.factorial_le hk
    have h3 : Nat.factorial 7 = 5040 := by decide
    omega
  interval_cases k <;> simp only [Nat.factorial] at h <;> interval_cases n <;> omega

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := A005563Small
