import OMAStatements.S_mo_488863

open scoped Manifold ContDiff

namespace OMA.S_mo_488863

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

lemma class_eq_exact {a b : ClosedOneForm E M} :
    (Quot.mk ExactDifference a : DeRhamOne E M) = Quot.mk ExactDifference b ↔
      ExactDifference a b := by
  refine ⟨?_, Quot.sound⟩
  intro h
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel a b h => exact h
  | refl a =>
    refine ⟨0, contMDiff_const, ?_⟩
    intro x v
    simp
  | symm a b h ih =>
    obtain ⟨f, hf, hdf⟩ := ih
    refine ⟨-f, hf.neg, ?_⟩
    intro x v
    rw [mvfderiv_neg, neg_apply, ← hdf, neg_sub]
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    obtain ⟨f, hf, hdf⟩ := ih₁
    obtain ⟨g, hg, hdg⟩ := ih₂
    refine ⟨f + g, hf.add hg, ?_⟩
    intro x v
    rw [mvfderiv_add (hf.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x),
      ContinuousLinearMap.add_apply, ← hdf, ← hdg]
    ring

lemma contract_class_sub {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (sigma : ManifoldForm E M 2)
    (rho : 𝔤 →ₗ[ℝ] ((x : M) → TangentSpace (𝓘(ℝ, E)) x))
    (hc : ∀ a, IsSmoothClosedOneForm (contract sigma (rho a))) (a b : 𝔤) :
    (Quot.mk ExactDifference ⟨contract sigma (rho a), hc a⟩ : DeRhamOne E M) =
      Quot.mk ExactDifference ⟨contract sigma (rho b), hc b⟩ ↔
      IsHamiltonian sigma (rho (a - b)) := by
  rw [class_eq_exact]
  have hs (x : M) (v : TangentSpace (𝓘(ℝ, E)) x) :
      contract sigma (rho (a - b)) x v =
        contract sigma (rho a) x v - contract sigma (rho b) x v := by
    simpa only [contract, map_sub, Pi.sub_apply] using
      (sigma x).map_vecCons_sub (rho a x) (rho b x) ![v]
  constructor
  · rintro ⟨f, hf, hd⟩
    refine ⟨-f, hf.neg, fun x v => ?_⟩
    rw [hs, mvfderiv_neg, neg_apply, neg_neg]
    exact hd x v
  · rintro ⟨f, hf, hd⟩
    refine ⟨-f, hf.neg, fun x v => ?_⟩
    rw [mvfderiv_neg, neg_apply]
    exact (hs x v).symm.trans (hd x v)

end OMA.S_mo_488863

open OMA.S_mo_488863

theorem OMA.solution : type_of% @OMA.S_mo_488863.main := by
  intro E M _ _ _ _ _ _ _ _ 𝔤 _ _ sigma _ rho _ _ hc
  let D := (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule
  let C : 𝔤 → DeRhamOne E M := fun a =>
    Quot.mk ExactDifference ⟨contract sigma (rho a), hc a⟩
  have hC (a b : 𝔤) : C a = C b ↔ IsHamiltonian sigma (rho (a - b)) :=
    contract_class_sub sigma rho hc a b
  change ((D : Set 𝔤) = {a : 𝔤 | IsHamiltonian sigma (rho a)}) ↔
    ∃ F : (𝔤 ⧸ D) → DeRhamOne E M, Function.Injective F ∧
      ∀ a : 𝔤, F (Submodule.Quotient.mk a) = C a
  constructor
  · intro h
    have hp (a b : 𝔤) : (Submodule.Quotient.mk a : 𝔤 ⧸ D) =
        Submodule.Quotient.mk b ↔ C a = C b := by
      rw [Submodule.Quotient.eq, hC]
      exact Set.ext_iff.mp h (a - b)
    let F : (𝔤 ⧸ D) → DeRhamOne E M := Quotient.lift C (fun a b hab =>
      (hp a b).mp (Quotient.sound hab))
    refine ⟨F, ?_, fun a => rfl⟩
    intro q r
    induction q using Quotient.inductionOn with
    | h a =>
      induction r using Quotient.inductionOn with
      | h b => exact (hp a b).mpr
  · rintro ⟨F, hF, hval⟩
    ext a
    change a ∈ D ↔ IsHamiltonian sigma (rho a)
    rw [← sub_zero a, ← hC a 0, ← Submodule.Quotient.eq, ← hval a, ← hval 0]
    exact ⟨congrArg F, @hF _ _⟩
