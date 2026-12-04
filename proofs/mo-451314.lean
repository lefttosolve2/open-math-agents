import OMAStatements.S_mo_451314
import Mathlib.Order.Zorn

private theorem countableSup {L : Type} [CompleteBooleanAlgebra L]
    (ccc : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable)
    (S : Set L) : ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  classical
  let P : Set (Set L) := {A | (∀ x ∈ A, x ≠ ⊥ ∧ ∃ s ∈ S, x ≤ s) ∧ A.PairwiseDisjoint id}
  obtain ⟨A, hA⟩ := zorn_subset P (by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
    · rintro x ⟨a, ha, hx⟩
      exact (hc ha).1 x hx
    · rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩ hxy
      obtain ⟨d, hd, had, hbd⟩ := chain.directedOn a ha b hb
      exact (hc hd).2 (had hx) (hbd hy) hxy
    · intro a ha x hx
      exact ⟨a, ha, hx⟩)
  have good := hA.prop
  have hcnt := ccc A (fun h => (good.1 ⊥ h).1 rfl) good.2
  let : Countable A := hcnt.to_subtype
  choose f hf hle using fun x : A => (good.1 x x.property).2
  refine ⟨Set.range f, ?_, Set.countable_range f, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hf x
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, rfl⟩
    exact le_sSup (hf x)
  · apply sSup_le
    intro s hs
    have bound : sSup A ≤ sSup (Set.range f) := sSup_le fun x hx =>
      (hle ⟨x, hx⟩).trans (le_sSup (Set.mem_range_self (⟨x, hx⟩ : A)))
    apply le_trans _ bound
    by_contra bad
    let u := s ⊓ (sSup A)ᶜ
    have hu : u ≠ ⊥ := by
      intro he
      exact bad (disjoint_compl_right_iff.mp (disjoint_iff.mpr he))
    have hd : ∀ x ∈ A, Disjoint u x := fun x hx =>
      (disjoint_compl_left.mono_left (inf_le_right : u ≤ (sSup A)ᶜ)).mono_right (le_sSup hx)
    have hi : insert u A ∈ P := by
      constructor
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨hu, s, hs, inf_le_left⟩
        · exact good.1 x hx
      · intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hx <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hd _ hy
        · exact (hd _ hx).symm
        · exact good.2 hx hy hxy
    have mem : u ∈ A := hA.le_of_ge hi (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hu (disjoint_self.mp (hd u mem))

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  classical
  intro L inst
  constructor
  · intro h A hbot hdis
    obtain ⟨C, hsub, hc, he⟩ := (h A).1
    apply hc.mono
    intro x hx
    by_contra hnot
    have hd : Disjoint x (sSup C) := disjoint_sSup_iff.mpr fun y hy =>
      hdis hx (hsub hy) (fun e => hnot (e ▸ hy))
    rw [he] at hd
    exact hbot ((disjoint_self.mp (hd.mono_right (le_sSup hx))) ▸ hx)
  · intro h S
    refine ⟨countableSup h S, ?_⟩
    obtain ⟨C, hsub, hc, he⟩ := countableSup h (Compl.compl '' S)
    refine ⟨Compl.compl '' C, ?_, hc.image _, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hsub hx
      simpa using hs
    simpa [compl_sSup', Set.image_image] using congrArg Compl.compl he
