import OMAStatements.S_arxiv_2209_13571
import Mathlib

/-!
For q at least five and x < y we have 4 * q^x < q^y. Hence in q^a + q^b = q^c + q^d the larger
exponents on both sides must agree, and then the smaller ones agree by injectivity of q^(-).
A single power q^a cannot be a sum of three powers with largest exponent d: the sum lies strictly
between q^d and 4 * q^d, so a can be neither at most d nor larger than d.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  have hpos : ∀ x : ℕ, 0 < q ^ x := fun x => pow_pos (by omega) x
  have hmono : ∀ x y : ℕ, x ≤ y → q ^ x ≤ q ^ y := fun x y h => Nat.pow_le_pow_right (by omega) h
  have hlt : ∀ x y : ℕ, x < y → 4 * q ^ x < q ^ y := by
    intro x y h
    have h1 : q ^ (x + 1) ≤ q ^ y := hmono _ _ h
    have h2 := hpos x
    rw [pow_succ] at h1
    nlinarith
  have key : ∀ a b c d : ℕ, a ≤ b → c ≤ d → q ^ a + q ^ b = q ^ c + q ^ d → a = c ∧ b = d := by
    intro a b c d hab hcd h
    rcases lt_trichotomy b d with h1 | h1 | h1
    · have := hlt b d h1
      have := hmono a b hab
      have := hpos c
      have := hpos b
      linarith
    · subst h1
      have h2 : q ^ a = q ^ c := by linarith
      exact ⟨Nat.pow_right_injective (by omega) h2, rfl⟩
    · have := hlt d b h1
      have := hmono c d hcd
      have := hpos a
      have := hpos d
      linarith
  have part2 : ∀ a b c d : ℕ, b ≤ d → c ≤ d → q ^ a ≠ q ^ b + q ^ c + q ^ d := by
    intro a b c d hbd hcd h
    have := hmono b d hbd
    have := hmono c d hcd
    have := hpos b
    have := hpos c
    rcases le_or_gt a d with h1 | h1
    · have := hmono a d h1
      linarith
    · have := hlt d a h1
      linarith
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
    · exact Or.inl (key a b c d h1 h2 h)
    · obtain ⟨e1, e2⟩ := key a b d c h1 h2 (by rw [h, add_comm])
      exact Or.inr ⟨e1, e2⟩
    · obtain ⟨e1, e2⟩ := key b a c d h1 h2 (by rw [← h, add_comm])
      exact Or.inr ⟨e2, e1⟩
    · obtain ⟨e1, e2⟩ := key b a d c h1 h2 (by rw [add_comm, h, add_comm])
      exact Or.inl ⟨e2, e1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
  · rcases le_total b d with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
      rcases le_total b c with h3 | h3
    all_goals first
      | exact part2 a b c d h1 h2
      | exact fun h => part2 a b d c (by omega) (by omega) (by rw [h]; ring)
      | exact fun h => part2 a c d b (by omega) (by omega) (by rw [h]; ring)
