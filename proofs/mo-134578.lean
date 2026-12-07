import OMAStatements.S_mo_134578

namespace OMA.S_mo_134578_Proof

private theorem main_proof :
    ∀ (k : Type) [CommRing k] (G : Type) [Fintype G] [Group G]
      (M : Type) [AddCommGroup M] [Module k M] (ρ : Representation k G M),
      let R : Submodule k M :=
        Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m}
      ∃ N : M →ₗ[k] M, ∃ D : (M ⧸ R) →ₗ[k] ρ.invariants,
        (∀ m, N m = ∑ g : G, ρ g m) ∧
        R ≤ N.ker ∧
        (∀ m, (D (R.mkQ m) : M) = N m) ∧
        Nonempty ((N.ker ⧸ R.comap N.ker.subtype) ≃ₗ[k] D.ker) := by
  intro k _ G _ _ M _ _ ρ
  let R : Submodule k M := Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m}
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN_apply : ∀ m : M, N m = ∑ g : G, ρ g m := fun m => by
    simp [N, LinearMap.sum_apply]
  have hN_inv : ∀ (h : G) (m : M), ρ h (N m) = N m := by
    intro h m
    rw [hN_apply, map_sum]
    have hcomp : ∀ g : G, ρ h (ρ g m) = ρ (h * g) m := fun g => by
      rw [map_mul]; rfl
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g m)
  have hN_right : ∀ (h : G) (m : M), N (ρ h m) = N m := by
    intro h m
    rw [hN_apply, hN_apply]
    have hcomp : ∀ g : G, ρ g (ρ h m) = ρ (g * h) m := fun g => by
      rw [map_mul]; rfl
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g => ρ g m)
  have hR_le : R ≤ LinearMap.ker N := by
    rw [Submodule.span_le]
    rintro _ ⟨g, m, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hN_right g m, sub_self]
  let N_inv : M →ₗ[k] ρ.invariants :=
    N.codRestrict ρ.invariants (fun m => fun h => hN_inv h m)
  have hR_le_inv : R ≤ LinearMap.ker N_inv := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext
    exact LinearMap.mem_ker.mp (hR_le hx)
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := Submodule.liftQ R N_inv hR_le_inv
  have hD_apply : ∀ m : M, (D (R.mkQ m) : M) = N m := fun m => rfl
  -- Construct `(N.ker ⧸ R.comap N.ker.subtype) ≃ₗ[k] D.ker`
  let f : LinearMap.ker N →ₗ[k] LinearMap.ker D :=
    LinearMap.codRestrict (LinearMap.ker D) (R.mkQ.comp (LinearMap.ker N).subtype) (by
      intro ⟨m, hm⟩
      rw [LinearMap.mem_ker]
      ext
      exact hm)
  have hf_ker : LinearMap.ker f = R.comap (LinearMap.ker N).subtype := by
    ext ⟨m, hm⟩
    simp [f, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective R q
    have hm : m ∈ LinearMap.ker N := by
      rw [LinearMap.mem_ker]
      have h0 : (D (R.mkQ m) : M) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
      rwa [hD_apply] at h0
    exact ⟨⟨m, hm⟩, rfl⟩
  let e1 : (LinearMap.ker N ⧸ LinearMap.ker f) ≃ₗ[k] LinearMap.ker D :=
    LinearMap.quotKerEquivOfSurjective f hf_surj
  let e2 : (LinearMap.ker N ⧸ R.comap (LinearMap.ker N).subtype) ≃ₗ[k]
      (LinearMap.ker N ⧸ LinearMap.ker f) :=
    Submodule.quotEquivOfEq _ _ hf_ker.symm
  exact ⟨N, D, hN_apply, hR_le, hD_apply, ⟨e2.trans e1⟩⟩

end OMA.S_mo_134578_Proof

theorem OMA.solution : type_of% @OMA.S_mo_134578.main :=
  OMA.S_mo_134578_Proof.main_proof
