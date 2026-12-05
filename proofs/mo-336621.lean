import OMAStatements.S_mo_336621

-- Problem: Toric Fan for the Du Val's singularities D_n and E_n
-- Upstream: formal-conjectures statements/mo-336621.lean:0 (declaration OMA.S_mo_336621.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_336621

private lemma no_fan_of_pos (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨lo, hi, rays, _, _, e, he⟩
  let v0 : vertices a b c := ⟨none, trivial⟩
  let v1 : vertices a b c := ⟨some (0, 0), by simpa [vertices, armLength] using ha⟩
  let v2 : vertices a b c := ⟨some (1, 0), by simpa [vertices, armLength] using hb⟩
  let v3 : vertices a b c := ⟨some (2, 0), by simpa [vertices, armLength] using hc⟩
  have hadj1 : adjacent (a := a) (b := b) (c := c) v0.val v1.val := rfl
  have hadj2 : adjacent (a := a) (b := b) (c := c) v0.val v2.val := rfl
  have hadj3 : adjacent (a := a) (b := b) (c := c) v0.val v3.val := rfl
  have hno1 := ((he v0 v1).mp hadj1).2
  have hno2 := ((he v0 v2).mp hadj2).2
  have hno3 := ((he v0 v3).mp hadj3).2
  have hne : ∀ u w : vertices a b c, u.val ≠ w.val → (e u).val ≠ (e w).val := by
    intro u w h heq
    apply h
    have : e u = e w := Subtype.ext heq
    exact congrArg Subtype.val (e.injective this)
  have h01 : (e v0).val ≠ (e v1).val := hne v0 v1 (by simp [v0, v1])
  have h02 : (e v0).val ≠ (e v2).val := hne v0 v2 (by simp [v0, v2])
  have h03 : (e v0).val ≠ (e v3).val := hne v0 v3 (by simp [v0, v3])
  have h12 : (e v1).val ≠ (e v2).val := hne v1 v2 (by simp [v1, v2])
  have h13 : (e v1).val ≠ (e v3).val := hne v1 v3 (by simp [v1, v3])
  have h23 : (e v2).val ≠ (e v3).val := hne v2 v3 (by simp [v2, v3])
  have hcontra : ∀ (u w : vertices a b c),
      (¬ ∃ r ∈ rays, (e v0).val < r ∧ r < (e u).val ∨ (e u).val < r ∧ r < (e v0).val) →
      (¬ ∃ r ∈ rays, (e v0).val < r ∧ r < (e w).val ∨ (e w).val < r ∧ r < (e v0).val) →
      (e u).val ≠ (e w).val →
      (((e v0).val < (e u).val ∧ (e v0).val < (e w).val) ∨
       ((e u).val < (e v0).val ∧ (e w).val < (e v0).val)) → False := by
    intro u w hnu hnw hne' hside
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hnw ⟨(e u).val, (e u).property, Or.inl ⟨h1, hlt⟩⟩
      · exact hnu ⟨(e w).val, (e w).property, Or.inl ⟨h2, hgt⟩⟩
    · rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hnu ⟨(e w).val, (e w).property, Or.inr ⟨hlt, h2⟩⟩
      · exact hnw ⟨(e u).val, (e u).property, Or.inr ⟨hgt, h1⟩⟩
  rcases lt_or_gt_of_ne h01 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h02 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h03 with h3 | h3
  · exact hcontra v1 v2 hno1 hno2 h12 (Or.inl ⟨h1, h2⟩)
  · exact hcontra v1 v2 hno1 hno2 h12 (Or.inl ⟨h1, h2⟩)
  · exact hcontra v1 v3 hno1 hno3 h13 (Or.inl ⟨h1, h3⟩)
  · exact hcontra v2 v3 hno2 hno3 h23 (Or.inr ⟨h2, h3⟩)
  · exact hcontra v2 v3 hno2 hno3 h23 (Or.inl ⟨h2, h3⟩)
  · exact hcontra v1 v3 hno1 hno3 h13 (Or.inr ⟨h1, h3⟩)
  · exact hcontra v1 v2 hno1 hno2 h12 (Or.inr ⟨h1, h2⟩)
  · exact hcontra v1 v2 hno1 hno2 h12 (Or.inr ⟨h1, h2⟩)

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨fun n hn => no_fan_of_pos 1 1 (n - 3) (by omega) (by omega) (by omega),
    no_fan_of_pos 1 2 2 (by omega) (by omega) (by omega),
    no_fan_of_pos 1 2 3 (by omega) (by omega) (by omega),
    no_fan_of_pos 1 2 4 (by omega) (by omega) (by omega)⟩
