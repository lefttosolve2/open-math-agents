import OMAStatements.S_mo_457939
import Mathlib

lemma crossing_aux (f : ℕ → ℤ) (step : ∀ n, f (n+1) ≤ f n + 1) :
    ∀ d a, f a < 0 → 0 < f (a + d) → ∃ k, a ≤ k ∧ k ≤ a + d ∧ f k = 0 := by
  intro d
  induction d with
  | zero =>
      intro a ha hb
      simp at hb
      omega
  | succ d ih =>
      intro a ha hb
      have hs : f (a + 1) ≤ f a + 1 := by
        simpa [Nat.add_comm] using step a
      rcases lt_trichotomy (f (a + 1)) 0 with hlt | heq | hgt
      · have hb' : 0 < f (a + 1 + d) := by
          grind
        obtain ⟨k, hka, hkd, hk⟩ := ih (a + 1) hlt hb'
        refine ⟨k, ?_, ?_, hk⟩ <;> omega
      · exact ⟨a + 1, by omega, by omega, heq⟩
      · omega

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hiN, hi⟩ := neg N
  obtain ⟨j, hj, hjpos⟩ := pos (i + 1)
  have hji : i ≤ j := by omega
  have hend : 0 < f (i + (j - i)) := by
    grind
  obtain ⟨k, hik, hkj, hk⟩ := crossing_aux f step (j - i) i hi hend
  exact ⟨k, le_trans hiN hik, hk⟩
