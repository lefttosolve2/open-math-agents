import OMAStatements.S_mo_81674
import Mathlib

open OMA.S_mo_81674

theorem Y81674_det (n : ℕ) : ∀ (k : ℕ) (r : Finset (Square n)), r.card = k →
    ∀ p : Line,
      Forces true r p ∨ Forces false r p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hr p
    by_cases h : Forces true r p
    · exact Or.inl h
    · right
      apply Forces.reply
      intro s hs hcut next hleg
      have hlt : (r.erase s).card < k := by
        rw [Finset.card_erase_of_mem hs, ← hr]
        exact Nat.sub_lt (Finset.card_pos.2 ⟨s, hs⟩) Nat.one_pos
      rcases ih _ hlt (r.erase s) rfl next with h1 | h1
      · exact h1
      · exact absurd (Forces.move hs hcut hleg h1) h

theorem OMA.solution : type_of% @OMA.S_mo_81674.main := by
  intro n
  dsimp only
  by_cases h : ∃ first : Line, Legal first (Finset.univ : Finset (Square n)) ∧
      Forces false (Finset.univ : Finset (Square n)) first
  · exact Or.inl h
  · right
    intro first hleg
    rcases Y81674_det n _ Finset.univ rfl first with h1 | h1
    · exact h1
    · exact absurd ⟨first, hleg, h1⟩ h
