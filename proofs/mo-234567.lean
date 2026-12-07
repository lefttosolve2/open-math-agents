import OMAStatements.S_mo_234567

namespace OMA.S_mo_234567.Proof

open CategoryTheory

private def filteredTopology {X : Type} [TopologicalSpace X] {k : ℕ}
    (D : Fin (k + 1) → Set X) (hmono : Monotone D) :
    GrothendieckTopology (Patch D) where
  sieves A := {S | Covers A S}
  top_mem' A x hx := ⟨A, 𝟙 A, rfl, hx, trivial⟩
  pullback_stable' A A' S g hS x hx := by
    have hg : A' ≤ A := leOfHom g
    obtain ⟨B, f, hstage, hxB, hfS⟩ := hS x (hg.2 hx)
    obtain ⟨OA, hOA_open, hOA_eq⟩ := A'.relOpen
    obtain ⟨OB, hOB_open, hOB_eq⟩ := B.relOpen
    let B' : Patch D :=
      { stage := A'.stage
        carrier := A'.carrier ∩ B.carrier
        relOpen := ⟨OA ∩ OB, hOA_open.inter hOB_open, by
          rw [hOA_eq, hOB_eq, hstage]
          have hsub : D A'.stage ⊆ D A.stage := hmono hg.1
          ext y
          simp only [Set.mem_inter_iff]
          constructor
          · rintro ⟨⟨hy1, hy2⟩, ⟨_, hy4⟩⟩
            exact ⟨hy1, hy2, hy4⟩
          · rintro ⟨hy1, hy2, hy4⟩
            exact ⟨⟨hy1, hy2⟩, ⟨hsub hy1, hy4⟩⟩⟩ }
    have hB'A' : B' ≤ A' := ⟨le_rfl, Set.inter_subset_left⟩
    have hB'B : B' ≤ B := ⟨by rw [hstage]; exact hg.1, Set.inter_subset_right⟩
    let f' : B' ⟶ A' := homOfLE hB'A'
    let h : B' ⟶ B := homOfLE hB'B
    refine ⟨B', f', rfl, ⟨hx, hxB⟩, ?_⟩
    change S.arrows (f' ≫ g)
    have heq : f' ≫ g = h ≫ f := Subsingleton.elim _ _
    rw [heq]
    exact S.downward_closed hfS h
  transitive' A S hS R hR x hx := by
    obtain ⟨B, f, hstageB, hxB, hfS⟩ := hS x hx
    obtain ⟨C, g, hstageC, hxC, hgR⟩ := hR hfS x hxB
    exact ⟨C, g ≫ f, hstageC.trans hstageB, hxC, hgR⟩

end OMA.S_mo_234567.Proof

theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hmono _
  exact ⟨OMA.S_mo_234567.Proof.filteredTopology D hmono, fun _ _ => Iff.rfl⟩
