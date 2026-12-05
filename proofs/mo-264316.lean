import OMAStatements.S_mo_264316
import Mathlib
open OMA.S_mo_264316
 theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  intro F _ _ _ K D hD hg
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext (by simpa using h))
  let v : Fin 5 → C F := fun j i => w (j,i)
  obtain ⟨s,p,h⟩ := hg (fun j i => algebraMap F K (v j i)) (by
    change MvPolynomial.eval₂ (algebraMap F K) ((algebraMap F K) ∘ w) D ≠ 0
    rw [← MvPolynomial.eval₂_comp]
    intro hz
    exact hw ((algebraMap F K).injective (by simpa using hz)))
  let T := Set.range (fun z : Fin 3264 × Fin 6 => s z.1 z.2) ∪ Set.range (fun z : Fin 3264 × Fin 5 × Fin 3 => p z.1 z.2.1 z.2.2)
  let L := IntermediateField.adjoin F T
  have hf : T.Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Finite T := hf.to_subtype
  have hd : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨v,L,hd,(fun j i => ⟨s j i, IntermediateField.subset_adjoin F T (Or.inl ⟨(j,i),rfl⟩)⟩),(fun j l i => ⟨p j l i, IntermediateField.subset_adjoin F T (Or.inr ⟨(j,l,i),rfl⟩)⟩),h⟩
