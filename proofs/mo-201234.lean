import OMAStatements.S_mo_201234
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro h
  have hl := h _ (Or.inl rfl)
  let X : Scheme.{0} := Spec (CommRingCat.of ℤ)
  let g : Bool → ((b : Bool) → (if b then X else (∅ : Scheme.{0})) ⟶ X) := fun _ b =>
    match b with
    | true => 𝟙 X
    | false => Scheme.emptyTo X
  have hR : Presieve.ofArrows (fun b : Bool => if b then X else (∅ : Scheme.{0})) (g true)
      ∈ Scheme.zariskiPrecoverage X := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ⟨true, x, rfl⟩, fun b => ?_⟩
    cases b
    · change IsOpenImmersion (Scheme.emptyTo X)
      exact AlgebraicGeometry.isOpenImmersion_of_isEmpty _
    · exact inferInstanceAs (IsOpenImmersion (𝟙 X))
  have hs : Surjective (𝟙 X) := inferInstance
  have := hl.comp hR (g true false) (Presieve.ofArrows.mk false) hs
  obtain ⟨y, -⟩ := this.surj (Classical.arbitrary X)
  change (∅ : Scheme.{0}) at y
  exact (show IsEmpty (∅ : Scheme.{0}) from inferInstance).elim y
