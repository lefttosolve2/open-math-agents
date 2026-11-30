import OMAStatements.S_mo_490911

namespace OMA.P_mo_490911

inductive Pt
  | a
  | b
  | c
  deriving DecidableEq

open Pt

instance top : TopologicalSpace Pt where
  IsOpen s := c ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h := by
    rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion S hS h := by
    obtain ⟨s, hsS, h2⟩ := Set.mem_sUnion.1 h
    have hs := hS s hsS h2
    apply Set.eq_univ_of_univ_subset
    rw [← hs]
    exact Set.subset_sUnion_of_mem hsS

lemma isOpen_iff (s : Set Pt) : IsOpen s ↔ (c ∈ s → s = Set.univ) := Iff.rfl

lemma closure_eq (S : Set Pt) (hS : S.Nonempty) : closure S = insert c S := by
  apply le_antisymm
  · apply closure_minimal (Set.subset_insert _ _)
    rw [← isOpen_compl_iff, isOpen_iff]
    intro h
    exact absurd (Set.mem_insert c S) h
  · intro x hx
    rcases hx with rfl | hx
    · rw [mem_closure_iff]
      intro o ho hco
      rw [(isOpen_iff o).1 ho hco, Set.univ_inter]
      exact hS
    · exact subset_closure hx

lemma nonempty_of_mem_closure {S : Set Pt} {x : Pt} (hx : x ∈ closure S) : S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  rw [closure_empty] at hx
  exact hx

lemma mem_of_mem_closure {S : Set Pt} {x : Pt} (hx : x ∈ closure S) (hxc : x ≠ c) : x ∈ S := by
  rw [closure_eq S (nonempty_of_mem_closure hx)] at hx
  rcases hx with h | h
  · exact absurd h hxc
  · exact h

lemma triple (U₁ U₂ U₃ : Set Pt) (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (h₃ : IsOpen U₃)
    (p q r : Pt) (hp : p ∈ U₁ ∩ U₂) (hq : q ∈ U₁ ∩ U₃) (hr : r ∈ U₂ ∩ U₃) :
    (U₁ ∩ U₂ ∩ U₃).Nonempty := by
  by_cases c₁ : c ∈ U₁
  · rw [(isOpen_iff _).1 h₁ c₁]
    exact ⟨r, ⟨trivial, hr.1⟩, hr.2⟩
  by_cases c₂ : c ∈ U₂
  · rw [(isOpen_iff _).1 h₂ c₂]
    exact ⟨q, ⟨hq.1, trivial⟩, hq.2⟩
  by_cases c₃ : c ∈ U₃
  · rw [(isOpen_iff _).1 h₃ c₃]
    exact ⟨p, ⟨hp.1, hp.2⟩, trivial⟩
  have hpc : p ≠ c := fun h => c₁ (h ▸ hp.1)
  have hqc : q ≠ c := fun h => c₁ (h ▸ hq.1)
  have hrc : r ≠ c := fun h => c₂ (h ▸ hr.1)
  have : p = q ∨ p = r ∨ q = r := by
    cases p <;> cases q <;> cases r <;> simp_all
  rcases this with h | h | h
  · subst h; exact ⟨p, ⟨hp.1, hp.2⟩, hq.2⟩
  · subst h; exact ⟨p, ⟨hp.1, hp.2⟩, hr.2⟩
  · subst h; exact ⟨q, ⟨hq.1, hr.1⟩, hq.2⟩

end OMA.P_mo_490911

open OMA.P_mo_490911 OMA.P_mo_490911.Pt in
theorem OMA.solution : type_of% @OMA.S_mo_490911.main := by
  refine ⟨Pt, top, ?_, ?_⟩
  · intro U₁ U₂ U₃ h₁ h₂ h₃ x hx
    obtain ⟨⟨h23, h13⟩, h12⟩ := hx
    obtain ⟨p, hp⟩ := nonempty_of_mem_closure h12
    obtain ⟨q, hq⟩ := nonempty_of_mem_closure h13
    obtain ⟨r, hr⟩ := nonempty_of_mem_closure h23
    rw [closure_eq _ (triple U₁ U₂ U₃ h₁ h₂ h₃ p q r hp hq hr)]
    by_cases hxc : x = c
    · rw [hxc]; exact Set.mem_insert c _
    · have a23 := mem_of_mem_closure h23 hxc
      have a13 := mem_of_mem_closure h13 hxc
      exact Set.mem_insert_of_mem _ ⟨⟨a13.1, a23.1⟩, a23.2⟩
  · intro hED
    have ho : IsOpen (closure ({a} : Set Pt)) := hED.open_closure _ (by
      rw [isOpen_iff]
      intro h
      simp at h)
    rw [closure_eq _ (Set.singleton_nonempty a), isOpen_iff] at ho
    have := ho (Set.mem_insert c _)
    have hb : b ∈ insert c ({a} : Set Pt) := this ▸ Set.mem_univ b
    simp at hb
