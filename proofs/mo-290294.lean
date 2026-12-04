import OMAStatements.S_mo_290294

open OMA.S_mo_290294
open CategoryTheory

lemma directImageThirdOfSubset {U V : Type*} (g : U → V)
    (A B : Set U) (hab : A ⊆ B) (hne : A ≠ B) (himage : g '' A = g '' B) :
    ∃ C : Set U, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
  classical
  have hex : ∃ x ∈ B, x ∉ A := by
    by_contra hn
    apply hne
    apply Set.Subset.antisymm hab
    intro x hxB
    by_contra hxA
    exact hn ⟨x, hxB, hxA⟩
  obtain ⟨x, hxB, hxA⟩ := hex
  have hximg : g x ∈ g '' A := by
    rw [himage]
    exact ⟨x, hxB, rfl⟩
  obtain ⟨y, hyA, hy⟩ := hximg
  have hxy : x ≠ y := by
    intro h
    exact hxA (h.symm ▸ hyA)
  have hxC : x ∈ B \ {y} := ⟨hxB, by simpa only [Set.mem_singleton_iff] using hxy⟩
  refine ⟨B \ {y}, ?_, ?_, ?_⟩
  · intro h
    exact hxA (h ▸ hxC)
  · intro h
    have hyC : y ∈ B \ {y} := h.symm ▸ hab hyA
    exact hyC.2 (by simp)
  · apply Set.Subset.antisymm
    · rw [himage]
      exact Set.image_mono (fun _ hz => hz.1)
    · intro v hv
      have hvB : v ∈ g '' B := himage ▸ hv
      obtain ⟨z, hzB, hz⟩ := hvB
      by_cases hzy : z = y
      · subst z
        exact ⟨x, hxC, hy.symm.trans hz⟩
      · exact ⟨z, ⟨hzB, by simpa only [Set.mem_singleton_iff] using hzy⟩, hz⟩

lemma directImageThird {U V : Type*} (g : U → V)
    (A B : Set U) (hne : A ≠ B) (himage : g '' A = g '' B) :
    ∃ C : Set U, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
  classical
  by_cases hab : A ⊆ B
  · exact directImageThirdOfSubset g A B hab hne himage
  by_cases hba : B ⊆ A
  · obtain ⟨C, hCB, hCA, hC⟩ := directImageThirdOfSubset g B A hba hne.symm himage.symm
    exact ⟨C, hCA, hCB, hC.trans himage.symm⟩
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro h
    apply hba
    intro x hx
    have hxU : x ∈ A ∪ B := Or.inr hx
    exact h ▸ hxU
  · intro h
    apply hab
    intro x hx
    have hxU : x ∈ A ∪ B := Or.inl hx
    exact h ▸ hxU
  · rw [Set.image_union, ← himage, Set.union_self]

theorem OMA.solution : type_of% @OMA.S_mo_290294.main := by
  intro T G e X Y f a b hab hf
  have hom_inj (Z : Type _) :
      Function.Injective (fun z : T.obj Z => e.hom.app Z z) := by
    apply Function.LeftInverse.injective
      (g := fun w : (G ⋙ powerset).obj Z => e.inv.app Z w)
    intro z
    exact congrArg (fun k : T.obj Z ⟶ T.obj Z => k z) (e.app Z).hom_inv_id
  have comm (z : T.obj X) :
      (fun x : G.obj X => G.map f x) '' (e.hom.app X z) =
        e.hom.app Y (T.map f z) := by
    exact (congrArg (fun k : T.obj X ⟶ (G ⋙ powerset).obj Y => k z)
      (e.hom.naturality f)).symm
  obtain ⟨S, hSa, hSb, hS⟩ := directImageThird (fun x : G.obj X => G.map f x)
    (e.hom.app X a) (e.hom.app X b) (fun h => hab (hom_inj X h))
    ((comm a).trans ((congrArg (fun z => e.hom.app Y z) hf).trans (comm b).symm))
  let c : T.obj X := e.inv.app X S
  have hc : e.hom.app X c = S :=
    congrArg (fun k : (G ⋙ powerset).obj X ⟶ (G ⋙ powerset).obj X => k S)
      (e.app X).inv_hom_id
  refine ⟨c, ?_, ?_, ?_⟩
  · intro h
    exact hSa (hc.symm.trans (congrArg (fun z => e.hom.app X z) h))
  · intro h
    exact hSb (hc.symm.trans (congrArg (fun z => e.hom.app X z) h))
  · apply hom_inj Y
    change e.hom.app Y (T.map f c) = e.hom.app Y (T.map f a)
    rw [← comm c, ← comm a, hc]
    exact hS
