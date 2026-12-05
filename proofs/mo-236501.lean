import OMAStatements.S_mo_236501

namespace OMA.S_mo_236501

lemma ideal_card_eq (R : Index → Index → Prop) [DecidableRel R] :
    idealCount R = (ideals R).card := by
  unfold idealCount
  convert rfl

lemma onIndices_eq (R : W → W → Prop) (hR : Intrinsic R) (i j : Index) :
    onIndices R i j ↔ i = j := by
  obtain ⟨hrefl, htrans, hanti, hconj⟩ := hR
  have m0 : simple₁ ∈ refls := by decide
  have m1 : simple₂ ∈ refls := by decide
  have m2 : Equiv.swap (2:Index) 0 ∈ refls := by decide
  have c0 : conjugate simple₁ = simple₂ := by decide
  have c1 : conjugate simple₂ = Equiv.swap 2 0 := by decide
  have c2 : conjugate (Equiv.swap (2:Index) 0) = simple₁ := by decide
  have tri : ∀ x y z, x ∈ refls → y ∈ refls → z ∈ refls → x ≠ z →
      R x y → R y z → R z x → False := by
    intro x y z hx hy hz hne a b c
    exact hne (hanti x hx z hz (htrans x hx y hy z hz a b) c)
  have h01 : simple₁ ≠ Equiv.swap (2:Index) 0 := by decide
  have h12 : simple₂ ≠ Equiv.swap (2:Index) 0 := by decide
  have h10 : simple₂ ≠ simple₁ := by decide
  constructor
  · intro h
    fin_cases i <;> fin_cases j <;> simp [onIndices, reflection] at h ⊢
    · have a := hconj _ m0 _ m1 h; rw [c0, c1] at a
      have b := hconj _ m1 _ m2 a; rw [c1, c2] at b
      exact tri _ _ _ m0 m1 m2 h01 h a b
    · have a := hconj _ m0 _ m2 h; rw [c0, c2] at a
      have b := hconj _ m1 _ m0 a; rw [c1, c0] at b
      exact tri _ _ _ m0 m2 m1 h10.symm h b a
    · have a := hconj _ m1 _ m0 h; rw [c1, c0] at a
      have b := hconj _ m2 _ m1 a; rw [c2, c1] at b
      exact tri _ _ _ m1 m0 m2 h12 h b a
    · have a := hconj _ m1 _ m2 h; rw [c1, c2] at a
      have b := hconj _ m2 _ m0 a; rw [c2, c0] at b
      exact tri _ _ _ m0 m1 m2 h01 b h a
    · have a := hconj _ m2 _ m0 h; rw [c2, c0] at a
      have b := hconj _ m0 _ m1 a; rw [c0, c1] at b
      exact tri _ _ _ m0 m1 m2 h01 a b h
    · have a := hconj _ m2 _ m1 h; rw [c2, c1] at a
      have b := hconj _ m0 _ m2 a; rw [c0, c2] at b
      exact tri _ _ _ m0 m2 m1 h10.symm a h b
  · rintro rfl
    exact hrefl _ (by fin_cases i <;> decide)

end OMA.S_mo_236501

open OMA.S_mo_236501 in
theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro R hR
    have : onIndices R = fun i j => i = j := by
      funext i j; exact propext (onIndices_eq R hR i j)
    have e : ∀ S T : Index → Index → Prop, S = T → idealCount S = idealCount T := by
      rintro S T rfl; rfl
    rw [e _ _ this, ideal_card_eq]; decide
  · rw [ideal_card_eq]; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro h
    have := h.2.2.2 simple₁ (by decide) (Equiv.swap 2 0) (by decide) ⟨0, 2, rfl, rfl, by decide⟩
    revert this; decide
