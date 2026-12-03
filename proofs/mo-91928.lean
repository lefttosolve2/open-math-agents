import OMAStatements.S_mo_91928
import Mathlib

namespace OMA.X_mo_91928

open OMA.S_mo_91928 Set

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def AtZero (s : Set R) : Prop := ∃ ε : R, 0 < ε ∧ Ioo 0 ε ⊆ s

private theorem at_interval {I : Set R} (hI : I.OrdConnected) : AtZero I ∨ AtZero Iᶜ := by
  classical
  by_cases h : ∀ ε : R, 0 < ε → (I ∩ Ioo 0 ε).Nonempty
  · obtain ⟨b,hb,hb'⟩ := h 1 zero_lt_one
    left
    refine ⟨b,hb'.1,?_⟩
    intro t ht
    obtain ⟨a,ha,ha'⟩ := h t ht.1
    exact hI.out ha hb ⟨ha'.2.le,ht.2.le⟩
  · right
    push Not at h
    obtain ⟨ε,hε,hempty⟩ := h
    refine ⟨ε,hε,?_⟩
    intro t ht hmem
    have he : (I ∩ Ioo 0 ε).Nonempty := ⟨t,hmem,ht⟩
    exact he.ne_empty hempty

private theorem at_union (T : Finset (Set R)) (hT : ∀ I ∈ T, I.OrdConnected) :
    AtZero (⋃ I ∈ T, I) ∨ AtZero (⋃ I ∈ T, I)ᶜ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact Or.inr ⟨1,zero_lt_one,by simp⟩
  | insert I T hi ih =>
    have he : (⋃ J ∈ insert I T, J) = I ∪ ⋃ J ∈ T, J := by
      ext x
      simp
    rw [he]
    obtain h | h := at_interval (hT I (Finset.mem_insert_self _ _))
    · obtain ⟨ε,hε,hs⟩ := h
      exact Or.inl ⟨ε,hε,hs.trans subset_union_left⟩
    · obtain h'|h' := ih fun J hJ => hT J (Finset.mem_insert_of_mem hJ)
      · obtain ⟨ε,hε,hs⟩ := h'
        exact Or.inl ⟨ε,hε,hs.trans subset_union_right⟩
      · obtain ⟨a,ha,hA⟩ := h
        obtain ⟨b,hb,hB⟩ := h'
        refine Or.inr ⟨min a b,lt_min ha hb,?_⟩
        intro t ht
        rintro (hmem|hmem)
        · exact hA ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩ hmem
        · exact hB ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩ hmem

private theorem lift_definable (f : R → R) {s : Set (R × R)} (hs : Semialgebraic s) :
    Definable f 2 {x | (x 0,x 1) ∈ s} := by
  have hv (x : Fin 2 → R) : ![x 0,x 1] = x := by
    funext i
    fin_cases i <;> rfl
  induction hs with
  | zero p =>
    convert Definable.zero (f := f) p using 1
    ext x
    simp only [Set.mem_ofPred,hv]
  | pos p =>
    convert Definable.pos (f := f) p using 1
    ext x
    simp only [Set.mem_ofPred,hv]
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'

theorem result : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f h s hs
  let S : Set (Fin 1 → R) := {x | (x 0,f (x 0)) ∈ s}
  have hS : Definable f 1 S := by
    have h0 := (lift_definable f hs).inter (Definable.graph 1 0)
    have hProj := Definable.proj h0
    convert hProj using 1
    ext x
    change ((x 0,f (x 0)) ∈ s) ↔ ∃ y : R, (x 0,y) ∈ s ∧ y = f (x 0)
    constructor
    · intro hx
      exact ⟨_,hx,rfl⟩
    · rintro ⟨_,hy,rfl⟩
      exact hy
  obtain ⟨T,hT,hEq⟩ := h S hS
  have he (t : R) : (t,f t) ∈ s ↔ t ∈ ⋃ I ∈ T, I := by
    have := Set.ext_iff.mp hEq (fun _ => t)
    exact this
  rcases at_union T hT with ⟨ε,hε,h₁⟩|⟨ε,hε,h₁⟩
  · exact Or.inl ⟨ε,hε,fun t ht ht' => (he t).2 (h₁ ⟨ht,ht'⟩)⟩
  · exact Or.inr ⟨ε,hε,fun t ht ht' hm => h₁ ⟨ht,ht'⟩ ((he t).1 hm)⟩

end OMA.X_mo_91928

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := OMA.X_mo_91928.result
