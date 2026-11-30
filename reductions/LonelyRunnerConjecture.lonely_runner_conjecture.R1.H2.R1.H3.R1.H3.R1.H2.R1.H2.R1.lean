import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @cristianuibar

/-
# Eight lonely runners: case split of p = 137, a1 in 3..6

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427):
each hypothesis is the same lonely-time statement for sorted residue tuples `a` on a single value
of `a 1` in `{3, 4, 5, 6}` at `p = 137`. The four ranges partition the step, so `main` is a case split.
A single-file proof of the whole step exceeds the 12 GB lean-slot memory cap when all packed lift
certificates for a1 = 3..6 are kernel-checked together; each hypothesis is a strictly smaller finite
enumeration.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 137 ∧ a 1 = 3) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 137 ∧ a 1 = 4) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 137 ∧ a 1 = 5) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H4 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 137 ∧ a 1 = 6) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩
  rcases Nat.eq_or_lt_of_le hlo with ha | ha
  · exact h1 _ a ⟨rfl, ha.symm⟩ h0 hmono h6 y hy he1 he2 h8
  rcases Nat.lt_or_ge (a 1) 5 with hb | hb
  · have ha1 : a 1 = 4 := by omega
    exact h2 _ a ⟨rfl, ha1⟩ h0 hmono h6 y hy he1 he2 h8
  rcases Nat.lt_or_ge (a 1) 6 with hc | hc
  · have ha1 : a 1 = 5 := by omega
    exact h3 _ a ⟨rfl, ha1⟩ h0 hmono h6 y hy he1 he2 h8
  have ha1 : a 1 = 6 := by omega
  exact h4 _ a ⟨rfl, ha1⟩ h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
