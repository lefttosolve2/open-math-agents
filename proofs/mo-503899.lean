import OMAStatements.S_mo_503899

namespace OMA.P_mo_503899

private lemma smul_mem_reflectionCone {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) {c : ℝ} (hc : 0 ≤ c) {x : A}
    (hx : x ∈ OMA.S_mo_503899.reflectionCone θ L) :
    c • x ∈ OMA.S_mo_503899.reflectionCone θ L := by
  let S : Set A := {y : A | ∃ z ∈ L, y = θ z * z}
  let M : AddSubmonoid A := AddSubmonoid.closure S
  have hS_smul : ∀ y ∈ S, c • y ∈ (M : Set A) := by
    rintro y ⟨z, hzL, rfl⟩
    refine AddSubmonoid.subset_closure ⟨Real.sqrt c • z, L.smul_mem hzL (Real.sqrt c), ?_⟩
    rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hc]
  have hM_smul : ∀ y ∈ M, c • y ∈ M := by
    let φ : A →+ A := DistribSMul.toAddMonoidHom A c
    change ∀ y ∈ M, y ∈ M.comap φ
    refine AddSubmonoid.closure_le.mpr ?_
    exact fun y hy => hS_smul y hy
  have hcont : Continuous (fun y : A => c • y) := continuous_const_smul c
  exact closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact hM_smul y hy) (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)

private lemma starAlgHom_mem_reflectionCone {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) (K : A →⋆ₐ[ℝ] A)
    (hcont : Continuous K)
    (hL : ∀ z, z ∈ L → K z ∈ L)
    (hθ : ∀ z, z ∈ L → K (θ z) = θ (K z))
    {x : A} (hx : x ∈ OMA.S_mo_503899.reflectionCone θ L) :
    K x ∈ OMA.S_mo_503899.reflectionCone θ L := by
  let S : Set A := {y : A | ∃ z ∈ L, y = θ z * z}
  let M : AddSubmonoid A := AddSubmonoid.closure S
  have hS_map : ∀ y ∈ S, K y ∈ (M : Set A) := by
    rintro y ⟨z, hzL, rfl⟩
    refine AddSubmonoid.subset_closure ⟨K z, hL z hzL, ?_⟩
    rw [map_mul, hθ z hzL]
  have hM_map : ∀ y ∈ M, K y ∈ M := by
    change ∀ y ∈ M, y ∈ M.comap (K : A →+ A)
    exact AddSubmonoid.closure_le.mpr hS_map
  exact closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact hM_map y hy) (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)

end OMA.P_mo_503899

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hcont hL hθ hw _ x hx
  let M : AddSubmonoid A := AddSubmonoid.closure {y : A | ∃ z ∈ L, y = θ z * z}
  let C : AddSubmonoid A := M.topologicalClosure
  have hmemC : ∀ y : A, y ∈ OMA.S_mo_503899.reflectionCone θ L ↔ y ∈ C := fun _ => Iff.rfl
  rw [hmemC]
  refine C.sum_mem fun i _ => ?_
  rw [← hmemC]
  exact OMA.P_mo_503899.smul_mem_reflectionCone θ L (hw i)
    (OMA.P_mo_503899.starAlgHom_mem_reflectionCone θ L (K i) (hcont i) (hL i) (hθ i) hx)
