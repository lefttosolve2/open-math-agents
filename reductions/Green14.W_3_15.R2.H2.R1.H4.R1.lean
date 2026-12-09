import OMAReductions.R_Green14_W_3_15_R2_H2_R1

-- Reduction Green14.W_3_15.R2.H2.R1.H4.R1 of step Green14.W_3_15.R2.H2.R1.H4
-- Credit: @DreamingOfClouds

/-!
Split the slice H4 of Green14.W_3_15.R2.H2.R1 (the first red point of the central interval
102..116 lies in 108..116) further by the position i of that first red point: i = 116 (split once
more by the colour of 123, the first branching cell of a tawSolver-weighted search), i in 114..115,
and i in 108..113. Every slice keeps the hypotheses of the parent.

Exact unit-propagation search trees with tawSolver clause weights (Ahmed, Kullmann and Snevily,
arXiv:1102.5433) have 379,413 leaves for i = 116 and 925,278 for i = 115; Knuth estimates give
about 2.5e6 for i = 112 and 5.7e6 for i = 108. H1 and H2 each fit one kernel-checked certificate.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1

/-- The first red point in the central interval 102..116 is 116, and 123 is red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = true →
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval 102..116 is 116, and 123 is blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = false →
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is 114 or 115. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 114 ≤ i → i ≤ 115 → c i = true →
    (∀ j, 102 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 108 and 113. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 108 ≤ i → i ≤ 113 → c i = true →
    (∀ j, 102 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 c i hlo hhi hci hbefore noRed noBlue windows
  rcases (show i = 116 ∨ (114 ≤ i ∧ i ≤ 115) ∨ (108 ≤ i ∧ i ≤ 113) by omega) with h | h | h
  · subst h
    cases h123 : c 123
    · exact h2 c hci h123 hbefore noRed noBlue windows
    · exact h1 c hci h123 hbefore noRed noBlue windows
  · exact h3 c i h.1 h.2 hci hbefore noRed noBlue windows
  · exact h4 c i h.1 h.2 hci hbefore noRed noBlue windows

end OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1
