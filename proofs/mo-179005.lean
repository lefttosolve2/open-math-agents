import OMAStatements.S_mo_179005
import Mathlib
open OMA.S_mo_179005
private theorem mapped {G H : Type*} [Group G] [Group H] (f : G →* H) (w : List G) : (w.map f).prod = f w.prod := by induction w with | nil => simp | cons a w ih => simp [ih]
private theorem contract {G H : Type*} [Group G] [Group H] (A : Alphabet G) (T : Set H) (f : G →* H) (hf : ∀ a ∈ A.letters, f a ∈ T) (x y : G) : wd T (f x) (f y) ≤ wd A.letters x y := by
  unfold wd
  apply le_csInf
  · obtain ⟨w, hw, he⟩ := A.generates (x⁻¹*y)
    exact ⟨_, w, hw, he, rfl⟩
  · rintro n ⟨w,hw,he,rfl⟩
    apply Nat.sInf_le
    refine ⟨w.map f, ?_, ?_, by simp⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hf b (hw b hb)
    · simp [mapped, he]
theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B bad
  let i := MonoidHom.inl G H
  let j := MonoidHom.inr G H
  let S := i '' A.letters ∪ j '' B.letters
  have hi : ∀ a ∈ A.letters, i a ∈ S := fun a ha => Or.inl ⟨a,ha,rfl⟩
  have hj : ∀ b ∈ B.letters, j b ∈ S := fun b hb => Or.inr ⟨b,hb,rfl⟩
  let P : Alphabet (G × H) := { letters := S, finite := (A.finite.image _).union (B.finite.image _), unit := hi 1 A.unit, inverse := by
                                  rintro _ (⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩)
                                  · simpa using hi _ (A.inverse a ha)
                                  · simpa using hj _ (B.inverse b hb)
                                generates := by
                                  rintro ⟨a,b⟩
                                  obtain ⟨u,hu,eu⟩ := A.generates a
                                  obtain ⟨v,hv,ev⟩ := B.generates b
                                  refine ⟨u.map i ++ v.map j, ?_, ?_⟩
                                  · intro z hz
                                    rcases List.mem_append.mp hz with h|h
                                    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
                                      exact hi _ (hu _ hc)
                                    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
                                      exact hj _ (hv _ hc)
                                  · simp [mapped,eu,ev,i,j] }
  refine ⟨P,rfl,?_⟩
  rintro ⟨f,C,hC,hf⟩
  apply bad
  refine ⟨fun x => f (i x),C,hC,?_⟩
  intro x y
  have h₁ := contract A S i hi x y
  have h₂ := contract P A.letters (MonoidHom.fst G H) (by
    rintro _ (⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩)
    · exact ha
    · exact A.unit) (i x) (i y)
  change wd A.letters x y ≤ wd S (i x) (i y) at h₂
  have e : wd P.letters (i x) (i y) = wd A.letters x y := Nat.le_antisymm h₁ h₂
  simpa only [e] using hf (i x) (i y)
