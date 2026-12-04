import OMAStatements.S_mo_327841
import Mathlib

open scoped MonoidAlgebra
open OMA.S_mo_327841

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  letI iH : Fintype H := Fintype.ofFinite H
  letI iQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  set S : G ⧸ H → Module.End ℂ V := fun q => ∑ h : H, ρ (r q * h * (r q)⁻¹) with hS
  have hT : ρ.asAlgebraHom (cosetAverage H r) = (Nat.card H : ℂ)⁻¹ • ∑ q, S q := by
    simp only [cosetAverage, map_smul, map_sum, Representation.asAlgebraHom_single_one, hS]
  have hrep : ∀ (q : G ⧸ H) (a : G), (a : G ⧸ H) = q → ∑ h : H, ρ (a * h * a⁻¹) = S q := by
    intro q a ha
    have hmem : (r q)⁻¹ * a ∈ H := by
      rw [← QuotientGroup.eq, hr, ha]
    set h0 : H := ⟨(r q)⁻¹ * a, hmem⟩ with hh0
    have ha' : a = r q * h0 := by simp [h0]
    rw [hS]; dsimp only
    rw [ha']
    refine Fintype.sum_equiv (MulAut.conj h0).toEquiv _ _ ?_
    intro h
    simp [mul_assoc]
  have hcomm : ∀ g : G, ρ g * (∑ q, S q) = (∑ q, S q) * ρ g := by
    intro g
    have h1 : ∀ q, ρ g * S q = S (g • q) * ρ g := by
      intro q
      rw [← hrep (g • q) (g * r q) (by
        conv_rhs => rw [← hr q]
        exact (MulAction.Quotient.smul_mk H g (r q)).symm)]
      rw [hS]; dsimp only
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← map_mul, ← map_mul]
      congr 1
      group
    rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h1]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => rfl)
  set T := ρ.asAlgebraHom (cosetAverage H r) with hTdef
  have hTc : ∀ g, T * ρ g = ρ g * T := by
    intro g; rw [hT, smul_mul_assoc, mul_smul_comm, hcomm]
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := T, isIntertwining' := fun g => hTc g }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f
  have hcT : T = c • (1 : Module.End ℂ V) := by
    ext v
    have := congrArg (fun φ : Representation.IntertwiningMap ρ ρ => φ v) hc
    simp [f] at this
    simpa using this.symm
  have htr : LinearMap.trace ℂ V T =
      (H.index : ℂ) * Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) := by
    rw [hT, map_smul, map_sum]
    have hSq : ∀ q, LinearMap.trace ℂ V (S q) = ∑ h : H, LinearMap.trace ℂ V (ρ h) := by
      intro q; rw [hS]; dsimp only; rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
      simp
    simp_rw [hSq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card H : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero]
    letI : Invertible (Fintype.card H : ℂ) := invertibleOfNonzero hcard
    have hp := (Representation.isProj_averageMap (ρ.comp H.subtype)).trace
    rw [Representation.averageMap, GroupAlgebra.average] at hp
    simp only [map_smul, map_sum, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
      MonoidHom.comp_apply, Subgroup.coe_subtype] at hp
    rw [← hp]
    simp only [Subgroup.index, Nat.card_eq_fintype_card, invOf_eq_inv, smul_eq_mul]
    field_simp
  haveI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  haveI : Nontrivial V := this
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    have := Module.finrank_pos (R := ℂ) (M := V)
    exact_mod_cast this.ne'
  rw [hcT, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [hcT]
  congr 1
  rw [← htr]
  field_simp
