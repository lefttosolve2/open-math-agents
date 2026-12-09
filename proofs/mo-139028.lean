import OMAStatements.S_mo_139028

open TensorProduct
open OMA.S_mo_139028

theorem fiber_aux {S R Q : Type} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower S R Q]
    (q : Ideal R) [hq : q.IsPrime] (ε : Q →ₗ[R] R) (z : Q)
    (h : (1 : (Ideal.comap (algebraMap S R) q).ResidueField) ⊗ₜ[S] z = 0) :
    ε z ∈ q := by
  have hp : (Ideal.comap (algebraMap S R) q).IsPrime := Ideal.comap_isPrime _ _
  let ψ : (Ideal.comap (algebraMap S R) q).ResidueField →ₐ[S] q.ResidueField :=
    Ideal.ResidueField.mapₐ _ q (Algebra.ofId S R) rfl
  let B : (Ideal.comap (algebraMap S R) q).ResidueField →ₗ[S] Q →ₗ[S] q.ResidueField :=
    LinearMap.mk₂ S (fun t w => ψ t * algebraMap R q.ResidueField (ε w))
      (by intros; simp [add_mul]) (by intros; simp [Algebra.smul_def, mul_assoc])
      (by intros; simp [mul_add])
      (by
        intro c m n
        rw [← algebraMap_smul R c n, map_smul, smul_eq_mul, map_mul]
        simp only [Algebra.smul_def, mul_left_comm]
        rw [← IsScalarTower.algebraMap_apply S R q.ResidueField c])
  have h2 : B 1 z = 0 := by simpa using congrArg (TensorProduct.lift B) h
  have h3 : ψ 1 * algebraMap R q.ResidueField (ε z) = 0 := h2
  rw [map_one, one_mul] at h3
  exact Ideal.algebraMap_residueField_eq_zero.mp h3

theorem part_one (S R P Q : Type) [CommRing S] [CommRing R] [Algebra S R]
    [IsReduced R]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower S R P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower S R Q]
    [Module.Finite R Q] [Module.Projective R Q]
    (φ : P →ₗ[R] Q) (hφ : FiberVanishes S R P Q φ) : φ = 0 := by
  obtain ⟨n, f, g, -, hg, -⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  ext x
  apply hg
  funext i
  have hall : ∀ q : PrimeSpectrum R, g (φ x) i ∈ q.asIdeal := by
    intro q
    have hp : (Ideal.comap (algebraMap S R) q.asIdeal).IsPrime := Ideal.comap_isPrime _ _
    have h1 := LinearMap.congr_fun (hφ ⟨Ideal.comap (algebraMap S R) q.asIdeal, hp⟩)
      ((1 : (Ideal.comap (algebraMap S R) q.asIdeal).ResidueField) ⊗ₜ[S] x)
    simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, LinearMap.zero_apply,
      ] at h1
    exact fiber_aux q.asIdeal ((LinearMap.proj i).comp g) (φ x) h1
  have hnil : g (φ x) i ∈ nilradical R := by
    rw [nilradical_eq_sInf]
    simp only [Submodule.mem_sInf]
    intro J hJ
    exact hall ⟨J, hJ⟩
  have := mem_nilradical.mp hnil
  simp [IsReduced.eq_zero _ this]

theorem part_two (R : Type) [CommRing R] (hR : ¬ IsReduced R) :
    ∃ φ : R →ₗ[R] R, FiberVanishes R R R R φ ∧ φ ≠ 0 := by
  obtain ⟨a, ha, ha0⟩ : ∃ a : R, IsNilpotent a ∧ a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hR ⟨fun a ha => hcon a ha⟩
  refine ⟨LinearMap.lsmul R R a, ?_, ?_⟩
  · intro p
    have hmem : a ∈ p.asIdeal := by
      obtain ⟨k, hk⟩ := ha
      exact p.isPrime.mem_of_pow_mem k (by rw [hk]; exact p.asIdeal.zero_mem)
    have h0 : algebraMap R p.asIdeal.ResidueField a = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr hmem
    refine LinearMap.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u x =>
      simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars,
        LinearMap.lsmul_apply, LinearMap.zero_apply]
      rw [← smul_tmul, Algebra.smul_def, h0, zero_mul, zero_tmul]
    | add u v hu hv => simp only [map_add, hu, hv, LinearMap.zero_apply]
  · intro h
    exact ha0 (by simpa using LinearMap.congr_fun h 1)

theorem OMA.solution : type_of% @OMA.S_mo_139028.main := by
  refine ⟨fun S R P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ h => part_one S R P Q φ h, ?_⟩
  intro R _ _ h
  exact part_two R h
