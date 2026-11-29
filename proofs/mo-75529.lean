import OMAStatements.S_mo_75529

open OMA.S_mo_75529
open scoped TensorProduct nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_75529.main := by
  classical
  intro R S T _ _ _ _ _ _ _ _ _ _ p hp
  let A := Localization.AtPrime p.asIdeal
  let B := A ⊗[R] S
  let U := fun q : PrimeSpectrum B => Localization.AtPrime q.asIdeal
  haveI : Ring.KrullDimLE 0 A := .of_isLocalization _ hp _
  haveI : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let K := FractionRing R
  haveI : Module.Flat R A := Module.Flat.trans R T A
  have unit (r : R⁰) : IsUnit (algebraMap R A (r : R)) := by
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) r.property
    simpa [Algebra.smul_def, mul_comm] using ha
  let scalar : K →ₐ[R] A := IsLocalization.liftAlgHom (f := Algebra.ofId R A) unit
  letI : Algebra K A := scalar.toRingHom.toAlgebra
  letI : IsScalarTower R K A := IsScalarTower.of_algHom scalar
  let E := K ⊗[R] S
  let gen : (A ⊗[K] E) ≃ₐ[A] B := Algebra.TensorProduct.cancelBaseChange R K A A S
  haveI : Module.Finite A B := Module.Finite.of_surjective gen.toLinearMap gen.surjective
  haveI : Module.Free A B := Module.Free.of_equiv gen.toLinearEquiv
  haveI : IsArtinianRing B := IsArtinianRing.of_finite A B
  letI := Fintype.ofFinite (PrimeSpectrum B)
  refine ⟨⟨scalar, ⟨(Algebra.TensorProduct.cancelBaseChange R T A A S).trans gen.symm⟩⟩, ?_⟩
  change _ * Module.length A A = ∑ᶠ q : PrimeSpectrum B, Module.length (U q) (U q) * residueDegree A (U q)
  rw [finsum_eq_sum_of_fintype]
  let e : B ≃ₗ[A] ((q : PrimeSpectrum B) → U q) :=
    ((PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars A).toLinearEquiv
  have split : Module.length A B = Module.length A ((q : PrimeSpectrum B) → U q) :=
    LinearEquiv.length_eq e
  rw [Module.length_pi_of_fintype] at split
  calc
    _ = Module.length A B := by
      rw [Module.length_of_free_of_finite A B]
      congr 1
      exact_mod_cast ((Module.finrank_baseChange (R := A) (S := K) (M' := E)).symm.trans
        gen.toLinearEquiv.finrank_eq)
    _ = _ := split.trans (Finset.sum_congr rfl fun q _ => by
      letI : IsLocalHom (algebraMap A (U q)) := ⟨fun a ha => by
        by_contra hn
        have hn' : IsNilpotent a := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr hn
        have hnil : IsNilpotent (algebraMap A (U q) a) := hn'.map (algebraMap A (U q))
        exact IsNilpotent.not_isUnit (R := U q) (x := algebraMap A (U q) a) hnil ha⟩
      rw [IsLocalRing.length_restrictScalars A (U q) (U q)]
      congr 1
      exact (Module.length_eq_of_surjective (M := IsLocalRing.ResidueField (U q))
        (IsLocalRing.residue_surjective (R := A))).symm)
