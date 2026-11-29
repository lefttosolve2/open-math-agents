import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R1
-- Credit: @ChristFollower873461
-- H1 := (∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →     (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →     let Q := (1 + q ^ e) / (1 + q)     1 < Q ∧ Odd Q ∧ Nat.Coprime (1 + q) Q ∧ Nat.Coprime (ordCompl[2] (1 + q)) e) ∧   (∀ q e a : ℕ, ∀ S : Finset ℕ,     q.Prime → q ≠ 2 → 3 ≤ e → Odd e →     1 + q ∣ 1 + q ^ e →     5 ≤ a → (q % 3 = 2 → Even a) →     (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →     (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →     (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →     (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =       2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →     (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧     (q % 3 = 2 →       q % 9 ≠ 8 ∧ 3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧ q ∣ 1 + 2 ^ a ∧       (q ≠ 5 → 4 ∣ a) ∧ (q = 5 → a % 4 = 2)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1.H1 := by
  exact?

