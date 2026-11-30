import OMAStatements.S_mo_353651
import Mathlib

/-! Disproof. The statement never assumes `p ≠ q`. Take `K = ℚ` (lifted to universe `u`),
`V = Spec K`, `w = 𝟙` and `p = q = 𝟙`. All hypotheses hold (`Spec` of a field is reduced; the
identity is separated, locally of finite type and quasi-compact; `𝟙 ≫ 𝟙 = 𝟙`). But then for every
`U`, `f` the two evaluations `evalAt p U hp f` and `evalAt q U hq f` coincide (the membership proofs
are equal by proof irrelevance), so they cannot differ. -/

open AlgebraicGeometry CategoryTheory

universe u

theorem OMA.P353651.aux : ¬ (type_of% @OMA.S_mo_353651.main.{u}) := by
  intro h
  obtain ⟨U, hp, hq, f, hne⟩ := h (K := ULift.{u} ℚ) (Spec (.of (ULift.{u} ℚ))) (𝟙 _)
    inferInstance inferInstance inferInstance inferInstance (𝟙 _) (𝟙 _)
    (Category.id_comp _) (Category.id_comp _)
  exact hne rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353651.main) := OMA.P353651.aux
