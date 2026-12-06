import OMAStatements.S_mo_463244

/-!
# Inconsistency of `FoundationA` with an empty element (MO 463244)

Proves `OMA.S_mo_463244.main`: for any type `D` with membership relation `mem` admitting an
empty element `e`, no element `A` satisfies `FoundationA mem A` (and any side condition `φ A`),
since instantiating `FoundationA mem A` at `x = e` makes its antecedent hold vacuously and yields
some `y` with `mem y e`, contradicting `∀ y, ¬ mem y e`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  rintro D mem ⟨e, he⟩ φ ⟨A, hA, _⟩
  obtain ⟨y, _, hye⟩ := hA e fun y hy => False.elim (he y hy)
  exact he y hye
