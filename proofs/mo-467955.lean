import OMAStatements.S_mo_467955
import Mathlib

/-!
# Proof of MO 467955: Greedy `O(log n)` set-cover bound

At each step on uncovered `Y ≠ ∅`, picking `F ∈ 𝓕` with `|Y| ≤ 100 * |F ∩ Y|` shrinks the
uncovered set via `100 * |Y \ F| ≤ 99 * |Y|`. After `70` steps, `2 * 99^70 ≤ 100^70` forces the
uncovered size to at least halve (`2 * |Y'| ≤ |Y|`), so strong induction on `|Y|` yields a cover
of size at most `70 * (Nat.log 2 |X| + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨70, ?_⟩
  intro X _ _ 𝓕 hcov
  have hstep : ∀ Y : Finset X, Y.Nonempty →
      ∃ F ∈ 𝓕, 100 * (Y \ F).card ≤ 99 * Y.card := by
    intro Y _
    obtain ⟨F, hF, hle⟩ := hcov Y
    refine ⟨F, hF, ?_⟩
    have hsum : (Y \ F).card + (Y ∩ F).card = Y.card := Finset.card_sdiff_add_card_inter Y F
    have hinter : Y ∩ F = F ∩ Y := Finset.inter_comm Y F
    rw [hinter] at hsum
    omega
  have hiter : ∀ k : ℕ, ∀ Y : Finset X,
      ∃ T ⊆ 𝓕, ∃ Y' ⊆ Y, T.card ≤ k ∧
        (∀ x ∈ Y, x ∈ Y' ∨ ∃ F ∈ T, x ∈ F) ∧
        100 ^ k * Y'.card ≤ 99 ^ k * Y.card := by
    intro k
    induction k with
    | zero =>
      intro Y
      refine ⟨∅, Finset.empty_subset _, Y, Finset.Subset.rfl, by simp, fun x hx => Or.inl hx, by simp⟩
    | succ k ih =>
      intro Y
      obtain ⟨T, hTsub, Y', hY'sub, hTcard, hYcov, hYbound⟩ := ih Y
      by_cases hY' : Y'.Nonempty
      · obtain ⟨F, hF, hFstep⟩ := hstep Y' hY'
        refine ⟨insert F T, Finset.insert_subset hF hTsub, Y' \ F,
          Finset.sdiff_subset.trans hY'sub, ?_, ?_, ?_⟩
        · exact (Finset.card_insert_le F T).trans (Nat.succ_le_succ hTcard)
        · intro x hx
          rcases hYcov x hx with hxY' | ⟨G, hG, hxG⟩
          · by_cases hxF : x ∈ F
            · exact Or.inr ⟨F, Finset.mem_insert_self F T, hxF⟩
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxY', hxF⟩)
          · exact Or.inr ⟨G, Finset.mem_insert_of_mem hG, hxG⟩
        · calc
            100 ^ (k + 1) * (Y' \ F).card
                = 100 ^ k * (100 * (Y' \ F).card) := by ring
            _ ≤ 100 ^ k * (99 * Y'.card) := Nat.mul_le_mul_left _ hFstep
            _ = 99 * (100 ^ k * Y'.card) := by ring
            _ ≤ 99 * (99 ^ k * Y.card) := Nat.mul_le_mul_left 99 hYbound
            _ = 99 ^ (k + 1) * Y.card := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hY'
        subst hY'
        refine ⟨T, hTsub, ∅, Finset.empty_subset _, hTcard.trans (Nat.le_succ k), hYcov, by simp⟩
  have hmain_Y : ∀ m : ℕ, ∀ Y : Finset X, Y.card = m →
      ∃ T ⊆ 𝓕, (∀ x ∈ Y, ∃ F ∈ T, x ∈ F) ∧ T.card ≤ 70 * (Nat.log 2 Y.card + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Y hm
      by_cases hY : Y.Nonempty
      · obtain ⟨T₁, hT₁sub, Y', hY'sub, hT₁card, hYcov, hYbound⟩ := hiter 70 Y
        have h99 : 2 * 99 ^ 70 ≤ 100 ^ 70 := by norm_num
        have hhalf : 2 * Y'.card ≤ Y.card := by
          have h1 : 100 ^ 70 * (2 * Y'.card) ≤ 100 ^ 70 * Y.card := by
            calc
              100 ^ 70 * (2 * Y'.card) = 2 * (100 ^ 70 * Y'.card) := by ring
              _ ≤ 2 * (99 ^ 70 * Y.card) := Nat.mul_le_mul_left 2 hYbound
              _ = (2 * 99 ^ 70) * Y.card := by ring
              _ ≤ 100 ^ 70 * Y.card := Nat.mul_le_mul_right _ h99
          exact Nat.le_of_mul_le_mul_left h1 (by positivity)
        by_cases hY' : Y'.Nonempty
        · have hY'lt : Y'.card < m := by
            have hpos : 0 < Y.card := Finset.card_pos.mpr hY
            omega
          obtain ⟨T₂, hT₂sub, hT₂cov, hT₂card⟩ := ih Y'.card hY'lt Y' rfl
          have hlog : Nat.log 2 Y'.card + 1 ≤ Nat.log 2 Y.card := by
            apply Nat.le_log_of_pow_le (by norm_num)
            have hp : 2 ^ Nat.log 2 Y'.card ≤ Y'.card :=
              Nat.pow_log_le_self 2 (Finset.card_pos.mpr hY').ne'
            calc
              2 ^ (Nat.log 2 Y'.card + 1) = 2 * 2 ^ Nat.log 2 Y'.card := by ring
              _ ≤ 2 * Y'.card := Nat.mul_le_mul_left 2 hp
              _ ≤ Y.card := hhalf
          refine ⟨T₁ ∪ T₂, Finset.union_subset hT₁sub hT₂sub, ?_, ?_⟩
          · intro x hx
            rcases hYcov x hx with hxY' | ⟨F, hF, hxF⟩
            · obtain ⟨F, hF, hxF⟩ := hT₂cov x hxY'
              exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
            · exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
          · calc
              (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
              _ ≤ 70 + 70 * (Nat.log 2 Y'.card + 1) := Nat.add_le_add hT₁card hT₂card
              _ ≤ 70 + 70 * Nat.log 2 Y.card :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 70 hlog) 70
              _ = 70 * (Nat.log 2 Y.card + 1) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hY'
          subst hY'
          refine ⟨T₁, hT₁sub, ?_, ?_⟩
          · intro x hx
            rcases hYcov x hx with hbot | ⟨F, hF, hxF⟩
            · simp at hbot
            · exact ⟨F, hF, hxF⟩
          · exact hT₁card.trans (Nat.le_mul_of_pos_right 70 (Nat.succ_pos _))
      · rw [Finset.not_nonempty_iff_eq_empty] at hY
        subst hY
        exact ⟨∅, Finset.empty_subset _, fun x hx => by simp at hx, by simp⟩
  obtain ⟨T, hTsub, hTcov, hTcard⟩ := hmain_Y (Finset.univ : Finset X).card Finset.univ rfl
  refine ⟨T, hTsub, fun x => hTcov x (Finset.mem_univ x), ?_⟩
  simpa [Finset.card_univ] using hTcard
