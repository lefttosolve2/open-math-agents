import OMAStatements.S_mo_234567
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hD _
  refine ⟨{
    sieves := fun A => {S | OMA.S_mo_234567.Covers A S}
    top_mem' := fun A x hx => ⟨A, 𝟙 A, rfl, hx, trivial⟩
    pullback_stable' := ?_
    transitive' := ?_ }, fun A S => Iff.rfl⟩
  · intro A C S f hS x hx
    have hCA := leOfHom f
    obtain ⟨B, g, hst, hxB, hSg⟩ := hS x (hCA.2 hx)
    obtain ⟨OB, hOB, hBc⟩ := B.relOpen
    obtain ⟨OC, hOC, hCc⟩ := C.relOpen
    let B' : OMA.S_mo_234567.Patch D :=
      ⟨C.stage, C.carrier ∩ OB, ⟨OC ∩ OB, hOC.inter hOB, by rw [hCc, Set.inter_assoc]⟩⟩
    have h1 : B' ≤ C := ⟨le_rfl, Set.inter_subset_left⟩
    have h2 : B' ≤ B := by
      refine ⟨hst ▸ hCA.1, fun y hy => ?_⟩
      rw [hBc]
      have hyC := hy.1
      rw [hCc] at hyC
      exact ⟨hD (hst ▸ hCA.1) hyC.1, hy.2⟩
    have hxB' : x ∈ B'.carrier := by
      refine ⟨hx, ?_⟩
      rw [hBc] at hxB
      exact hxB.2
    refine ⟨B', homOfLE h1, rfl, hxB', ?_⟩
    show S.arrows (homOfLE h1 ≫ f)
    have : homOfLE h1 ≫ f = homOfLE h2 ≫ g := Subsingleton.elim _ _
    rw [this]
    exact S.downward_closed hSg _
  · intro A S hS R hR x hx
    obtain ⟨B, f, hst, hxB, hSf⟩ := hS x hx
    obtain ⟨B'', g, hst', hx'', hRg⟩ := hR hSf x hxB
    exact ⟨B'', g ≫ f, hst'.trans hst, hx'', hRg⟩
