import OMAStatements.S_mo_282979
import Mathlib

/-!
The combination is linear in the coefficients. If a nonnegative combination is nonzero exactly
on `S`, divide the coefficients by a positive lower bound of its values on `S` (the minimum over
`S`, or `1` when `S` is empty). Conversely a combination that is at least `1` on `S` and zero
elsewhere is nonnegative and nonzero exactly on `S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282979.main := by
  intro m n A S
  have hscale : ∀ (c : Fin m → ℝ) (t : ℝ) (j : Fin n),
      OMA.S_mo_282979.rowCombo A (fun i => c i / t) j
        = OMA.S_mo_282979.rowCombo A c j / t := by
    intro c t j
    unfold OMA.S_mo_282979.rowCombo
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  constructor
  · rintro ⟨c, hnn, hiff⟩
    have hpos : ∀ j ∈ S, 0 < OMA.S_mo_282979.rowCombo A c j := fun j hj =>
      lt_of_le_of_ne (hnn j) (Ne.symm ((hiff j).mpr hj))
    have hzero : ∀ j, j ∉ S → OMA.S_mo_282979.rowCombo A c j = 0 := by
      intro j hj
      by_contra h
      exact hj ((hiff j).mp h)
    obtain ⟨t, ht, hmin⟩ : ∃ t : ℝ, 0 < t ∧ ∀ j ∈ S, t ≤ OMA.S_mo_282979.rowCombo A c j := by
      rcases S.eq_empty_or_nonempty with hS | hS
      · refine ⟨1, one_pos, fun j hj => ?_⟩
        rw [hS] at hj
        simp at hj
      · obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image S (OMA.S_mo_282979.rowCombo A c) hS
        exact ⟨OMA.S_mo_282979.rowCombo A c x, hpos x hx, hxmin⟩
    refine ⟨fun i => c i / t, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hscale, le_div_iff₀ ht, one_mul]
      exact hmin j hj
    · rw [hscale, hzero j hj, zero_div]
  · rintro ⟨c, h1, h0⟩
    refine ⟨c, fun j => ?_, fun j => ⟨fun h => ?_, fun hj => ?_⟩⟩
    · by_cases hj : j ∈ S
      · linarith [h1 j hj]
      · rw [h0 j hj]
    · by_contra hj
      exact h (h0 j hj)
    · intro h
      linarith [h1 j hj]
