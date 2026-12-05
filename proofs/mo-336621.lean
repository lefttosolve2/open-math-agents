import OMAStatements.S_mo_336621

namespace OMA.P_mo_336621

open OMA.S_mo_336621

private lemma not_hasResolutionFan_of_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨_, _, rays, _, _, e, he⟩
  let v0 : vertices a b c := ⟨none, trivial⟩
  let v1 : vertices a b c := ⟨some (0, 0), by simpa [vertices, armLength] using ha⟩
  let v2 : vertices a b c := ⟨some (1, 0), by simpa [vertices, armLength] using hb⟩
  let v3 : vertices a b c := ⟨some (2, 0), by simpa [vertices, armLength] using hc⟩
  have hadj : ∀ u : vertices a b c, adjacent (a := a) (b := b) (c := c) v0.val u.val →
      (e v0).val ≠ (e u).val ∧
      ¬ ∃ r ∈ rays,
        (e v0).val < r ∧ r < (e u).val ∨ (e u).val < r ∧ r < (e v0).val := by
    intro u hu
    have h := (he v0 u).mp hu
    refine ⟨fun hEq => h.1 (e.injective (Subtype.ext hEq)), h.2⟩
  have h1 := hadj v1 rfl
  have h2 := hadj v2 rfl
  have h3 := hadj v3 rfl
  have h12 : (e v1).val ≠ (e v2).val := fun h => by
    have := congrArg Subtype.val (e.injective (Subtype.ext h))
    simp [v1, v2] at this
  have h13 : (e v1).val ≠ (e v3).val := fun h => by
    have := congrArg Subtype.val (e.injective (Subtype.ext h))
    simp [v1, v3] at this
  have h23 : (e v2).val ≠ (e v3).val := fun h => by
    have := congrArg Subtype.val (e.injective (Subtype.ext h))
    simp [v2, v3] at this
  set r0 := (e v0).val
  set r1 := (e v1).val
  set r2 := (e v2).val
  set r3 := (e v3).val
  have hnot2 : ∀ (u w : vertices a b c),
      (e u).val ≠ (e w).val →
      (¬ ∃ r ∈ rays, r0 < r ∧ r < (e u).val ∨ (e u).val < r ∧ r < r0) →
      (¬ ∃ r ∈ rays, r0 < r ∧ r < (e w).val ∨ (e w).val < r ∧ r < r0) →
      ((e u).val < r0 ∧ (e w).val < r0 ∨ r0 < (e u).val ∧ r0 < (e w).val) → False := by
    intro u w hne hu hw hsame
    rcases hsame with ⟨hu0, hw0⟩ | ⟨h0u, h0w⟩
    · rcases lt_or_gt_of_ne hne with huw | hwu
      · exact hu ⟨(e w).val, (e w).property, Or.inr ⟨huw, hw0⟩⟩
      · exact hw ⟨(e u).val, (e u).property, Or.inr ⟨hwu, hu0⟩⟩
    · rcases lt_or_gt_of_ne hne with huw | hwu
      · exact hw ⟨(e u).val, (e u).property, Or.inl ⟨h0u, huw⟩⟩
      · exact hu ⟨(e w).val, (e w).property, Or.inl ⟨h0w, hwu⟩⟩
  rcases lt_or_gt_of_ne h1.1 with h01 | h10
  · rcases lt_or_gt_of_ne h2.1 with h02 | h20
    · exact hnot2 v1 v2 h12 h1.2 h2.2 (Or.inr ⟨h01, h02⟩)
    · rcases lt_or_gt_of_ne h3.1 with h03 | h30
      · exact hnot2 v1 v3 h13 h1.2 h3.2 (Or.inr ⟨h01, h03⟩)
      · exact hnot2 v2 v3 h23 h2.2 h3.2 (Or.inl ⟨h20, h30⟩)
  · rcases lt_or_gt_of_ne h2.1 with h02 | h20
    · rcases lt_or_gt_of_ne h3.1 with h03 | h30
      · exact hnot2 v2 v3 h23 h2.2 h3.2 (Or.inr ⟨h02, h03⟩)
      · exact hnot2 v1 v3 h13 h1.2 h3.2 (Or.inl ⟨h10, h30⟩)
    · exact hnot2 v1 v2 h12 h1.2 h2.2 (Or.inl ⟨h10, h20⟩)

theorem solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨fun n hn => not_hasResolutionFan_of_pos (by norm_num) (by norm_num) (by omega),
    not_hasResolutionFan_of_pos (by norm_num) (by norm_num) (by norm_num),
    not_hasResolutionFan_of_pos (by norm_num) (by norm_num) (by norm_num),
    not_hasResolutionFan_of_pos (by norm_num) (by norm_num) (by norm_num)⟩

end OMA.P_mo_336621

theorem OMA.solution : type_of% @OMA.S_mo_336621.main :=
  OMA.P_mo_336621.solution
