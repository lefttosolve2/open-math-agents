import OMAStatements.S_mo_307386
import Mathlib

/-!
Let `i : A ⟶ B` be a monomorphism whose diagonal is anodyne and let `f : A ⟶ X`. Transpose
`f ≫ s : A ⟶ R.obj K` along the adjunction to a map from the diagonal of `A` to `K`. The Kan
complex `K` is fibrant, so the anodyne map `diagonal.map i` lifts against `K ⟶ 1`: the transposed
map extends to the diagonal of `B`. Transposing the extension back gives `B ⟶ R.obj K`, whose
restriction along `i` is `f ≫ s` by naturality. Composing with `r` gives the wanted extension,
since `s ≫ r = 𝟙 X`.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet.modelCategoryQuillen in
theorem OMA.solution : type_of% @OMA.S_mo_307386.main := by
  intro X _ R adj ⟨K, hK, s, r, hsr⟩ A B i _ hi f
  have hfib : fibrations SSet (terminal.from K) := (hK : Fibration (terminal.from K)).mem
  have hl : HasLiftingProperty (OMA.S_mo_307386.diagonal.map i) (terminal.from K) :=
    hi (terminal.from K) hfib
  have sq : CommSq ((adj.homEquiv A K).symm (f ≫ s)) (OMA.S_mo_307386.diagonal.map i)
      (terminal.from K) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨adj.homEquiv B K sq.lift ≫ r, ?_⟩
  rw [← Category.assoc, ← adj.homEquiv_naturality_left, sq.fac_left, Equiv.apply_symm_apply,
    Category.assoc, hsr, Category.comp_id]
