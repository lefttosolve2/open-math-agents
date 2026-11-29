import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1
-- Credit: @ChristFollower873461
-- H1 := ∀ q e a : ℕ, ∀ S : Finset ℕ,     q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →     5 ≤ a →     (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →     (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →     (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =       2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →     (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧     (q ≠ 3 → Odd a →       3 ∈ S ∧ ¬ 3 ∣ a ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧       (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧     (q ≠ 3 → ∀ m : ℕ, Odd m → a = 2 * m →       ∀ d : ℕ, d.Prime → d ≠ 5 → d ∣ m → d % 8 ≠ 5 ∧ d % 8 ≠ 7)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1.H1 := by
  exact?

