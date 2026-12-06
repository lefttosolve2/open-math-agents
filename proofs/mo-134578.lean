import OMAStatements.S_mo_134578
import Mathlib

/-!
The norm map `N = ∑ g, ρ g` has values in the invariants and kills the relations `ρ g m - m`
(reindex the sum by left/right multiplication), so it descends to `D : M ⧸ R → invariants`.
The map `ker N → ker D`, `x ↦ [x]`, is surjective with kernel `R ∩ ker N`, which gives the
isomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  intro k _ G _ _ M _ _ ρ R
  have hmul : ∀ g h : G, ∀ m : M, ρ g (ρ h m) = ρ (g * h) m := fun g h m => by
    rw [map_mul, Module.End.mul_apply]
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN : ∀ m, N m = ∑ g : G, ρ g m := fun m => LinearMap.sum_apply _ _ _
  have hinv : ∀ h : G, ∀ m, ρ h (N m) = N m := fun h m => by
    rw [hN, map_sum]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g m)
  have hRN : R ≤ LinearMap.ker N := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨g, m, rfl⟩
    show N (ρ g m - m) = 0
    rw [map_sub, hN, hN, sub_eq_zero]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h => ρ h m)
  let N' : M →ₗ[k] ρ.invariants := LinearMap.codRestrict ρ.invariants N
    (fun m => (Representation.mem_invariants ρ _).mpr (fun h => hinv h m))
  have hR' : R ≤ LinearMap.ker N' := by
    rw [LinearMap.ker_codRestrict]
    exact hRN
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ N' hR'
  refine ⟨N, D, hN, hRN, fun m => rfl, ?_⟩
  let φ : LinearMap.ker N →ₗ[k] LinearMap.ker D :=
    LinearMap.codRestrict (LinearMap.ker D) ((R.mkQ).comp (LinearMap.ker N).subtype)
      (fun x => LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.2)))
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨m, rfl⟩ := R.mkQ_surjective z
    have hm : N m = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    exact ⟨⟨m, LinearMap.mem_ker.mpr hm⟩, rfl⟩
  have hker : LinearMap.ker φ = R.comap (LinearMap.ker N).subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero R
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)⟩
