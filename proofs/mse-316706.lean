import OMAStatements.S_mse_316706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_316706.main := by
  intro A hA
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sInf_empty] at hA
    exact lt_irrefl 0 hA
  have hbdd : BddBelow A := by
    by_contra h
    rw [Real.sInf_of_not_bddBelow h] at hA
    exact lt_irrefl 0 hA
  have hle : ∀ x ∈ A, sInf A ≤ x := fun x hx => csInf_le hbdd hx
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact hne.image _
  · rintro y ⟨x, hx, rfl⟩
    exact one_div_le_one_div_of_le hA (hle x hx)
  · intro w hw
    rcases le_or_gt w 0 with hw0 | hw0
    · obtain ⟨x, hx⟩ := hne
      have hx0 : 0 < x := lt_of_lt_of_le hA (hle x hx)
      exact ⟨1 / x, ⟨x, hx, rfl⟩, lt_of_le_of_lt hw0 (by positivity)⟩
    · have h1 : sInf A < 1 / w := by
        rw [lt_div_iff₀ hw0]
        rw [lt_div_iff₀ hA] at hw
        linarith
      obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hne h1
      have hx0 : 0 < x := lt_of_lt_of_le hA (hle x hx)
      refine ⟨1 / x, ⟨x, hx, rfl⟩, ?_⟩
      rw [lt_div_iff₀ hx0]
      rw [lt_div_iff₀ hw0] at hxlt
      linarith
