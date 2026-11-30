import OMAStatements.S_mo_371744
import Mathlib

theorem OMA.anti_sub371744 {P : Type} [PartialOrder P] (A B : Set P)
    (hA : IsAntichain (· ≤ ·) A) (h : lowerClosure A = lowerClosure B) : A ⊆ B := by
  intro x hx
  have h1 : x ∈ lowerClosure B := by
    rw [← h]
    exact subset_lowerClosure hx
  obtain ⟨b, hb, hxb⟩ := mem_lowerClosure.mp h1
  have h2 : b ∈ lowerClosure A := by
    rw [h]
    exact subset_lowerClosure hb
  obtain ⟨a, ha, hba⟩ := mem_lowerClosure.mp h2
  have hxa : x = a := by
    by_contra hne
    exact hA hx ha hne (hxb.trans hba)
  subst hxa
  have : b = x := le_antisymm hba hxb
  rw [← this]
  exact hb

theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  let f : {A : Set P // IsAntichain (· ≤ ·) A} → LowerSet P := fun A => lowerClosure A.1
  have hinj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    exact Set.Subset.antisymm (OMA.anti_sub371744 A.1 B.1 A.2 h)
      (OMA.anti_sub371744 B.1 A.1 B.2 h.symm)
  have hsurj : Function.Surjective f := by
    intro L
    refine ⟨⟨{x | Maximal (· ∈ L) x}, ?_⟩, ?_⟩
    · intro x hx y hy hne hxy
      exact hne (le_antisymm hxy (hx.2 hy.1 hxy))
    · apply SetLike.ext
      intro x
      constructor
      · intro hx
        obtain ⟨m, hm, hxm⟩ := mem_lowerClosure.mp hx
        exact L.lower hxm hm.1
      · intro hx
        obtain ⟨b, hxb, hb⟩ := Finite.exists_le_maximal (p := (· ∈ L)) hx
        exact mem_lowerClosure.mpr ⟨b, hb, hxb⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun A => rfl, fun A B => ?_⟩
  show lowerClosure A.1 ≤ lowerClosure B.1 ↔ _
  rw [lowerClosure_le]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := mem_lowerClosure.mp (h hx)
    exact ⟨y, hy, hxy⟩
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact mem_lowerClosure.mpr ⟨y, hy, hxy⟩
