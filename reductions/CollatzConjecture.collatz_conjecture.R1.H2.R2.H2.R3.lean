import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R3
-- Credit: @HrBDev

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3

/-- Remove repetitions by passing from a word to its set of odd states. -/
def H1 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    bs ≠ [] → (∀ d ∈ bs, 1 ≤ d) → 0 < D → D ∣ C →
    ∃ S : Finset ℤ, S.Nonempty ∧
    (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) ∧
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y)

/-- The ratio to 3^card grows at most as a sixth root, with the minimum explicit. -/
def H2 : Prop :=
  ∀ S : Finset ℤ, S.Nonempty →
    (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) →
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y) →
    ∃ e : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ e * ∏ x ∈ S, x ∧
      (3 : ℤ) ^ S.card < 2 ^ e ∧
      (∀ a : ℤ, 0 < a → (∀ y ∈ S, 2 * a + 1 ≤ y) →
        a * ((2 : ℤ) ^ e) ^ 6 ≤ (a + S.card) * ((3 : ℤ) ^ S.card) ^ 6)

/-- Exclude finite predecessor sets in the resulting power interval. -/
def H3 : Prop :=
  ∀ S : Finset ℤ, 5 ≤ S.card →
    (∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1) →
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y) →
    ∀ e : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ e * ∏ x ∈ S, x →
      (3 : ℤ) ^ S.card < 2 ^ e →
      (∀ a : ℤ, 0 < a → (∀ y ∈ S, 2 * a + 1 ≤ y) →
        a * ((2 : ℤ) ^ e) ^ 6 ≤ (a + S.card) * ((3 : ℤ) ^ S.card) ^ 6) → False

private lemma at_least_five (k e : ℕ) (hl : (3 : ℤ) ^ k < 2 ^ e)
    (hu : 2 * ((2 : ℤ) ^ e) ^ 6 ≤ (2 + k) * ((3 : ℤ) ^ k) ^ 6) : 5 ≤ k := by
  by_contra! hk
  have he : e < 8 := by
    by_contra! h
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2 ^ 8)
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) h) 6
    interval_cases k <;> norm_num at hu ht <;> omega
  revert hl hu
  interval_cases k <;> interval_cases e <;> decide

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro h₁ h₂ h₃ bs
  dsimp only
  intro hn hp hd hdiv
  obtain ⟨S, hS, odd, pred⟩ := h₁ bs hn hp hd hdiv
  obtain ⟨e, he, hl, hu⟩ := h₂ S hS odd pred
  have good : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1 := by
    intro y hy
    obtain ⟨x, _, k, _, h⟩ := pred y hy
    have := odd y hy
    have h3 : y ≠ 3 := by
      rintro rfl
      omega
    omega
  have hm := at_least_five _ _ hl (hu 2 (by decide) (fun y hy => (good y hy).1))
  exact h₃ S hm good pred e he hl hu

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3
