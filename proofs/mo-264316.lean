import OMAStatements.S_mo_264316
import Mathlib

open OMA.S_mo_264316

theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  intro F _ _ h2 K D hD hcfg
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin 5 × Fin 6 → F, MvPolynomial.eval v0 D ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hD (MvPolynomial.funext (fun x => by rw [hcon x, map_zero]))
  have hne : MvPolynomial.eval₂ (algebraMap F K)
      (fun z : Fin 5 × Fin 6 => algebraMap F K (v0 (z.1, z.2))) D ≠ 0 := by
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap F K) (RingHom.id F) v0 D
    rw [RingHom.comp_id] at h1
    have h3 : MvPolynomial.eval₂ (algebraMap F K)
        (fun z : Fin 5 × Fin 6 => algebraMap F K (v0 (z.1, z.2))) D
        = algebraMap F K (MvPolynomial.eval v0 D) := h1.symm
    rw [h3]
    exact (map_ne_zero (algebraMap F K)).2 hv0
  obtain ⟨s, p, hsp⟩ := hcfg (fun j i => algebraMap F K (v0 (j, i))) hne
  let S : Set K := Set.range (fun x : Fin 3264 × Fin 6 => s x.1 x.2) ∪
    Set.range (fun x : (Fin 3264 × Fin 5) × Fin 3 => p x.1.1 x.1.2 x.2)
  have hS : ∀ x ∈ S, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have hfin : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  exact ⟨fun j i => v0 (j, i), IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin hS,
    fun j i => ⟨s j i, IntermediateField.subset_adjoin F S (Or.inl ⟨(j, i), rfl⟩)⟩,
    fun j l i => ⟨p j l i, IntermediateField.subset_adjoin F S (Or.inr ⟨((j, l), i), rfl⟩)⟩,
    hsp⟩
