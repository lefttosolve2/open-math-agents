import OMAStatements.S_mo_139028

open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_139028.main := by
  constructor
  · intro B A _ _ _ _ m n M h
    ext i j
    change M i j = 0
    apply isNilpotent_iff_eq_zero.mp
    refine nilpotent_iff_mem_prime.mpr fun q hq => ?_
    let Q : PrimeSpectrum A := ⟨q, hq⟩
    let p := Q.comap (algebraMap B A)
    let e := PrimeSpectrum.preimageEquivFiber B A p
    let u : (PrimeSpectrum.comap (algebraMap B A)) ⁻¹' {p} := ⟨Q, rfl⟩
    let v := e u
    have he := congrArg Subtype.val (e.symm_apply_apply u)
    change v.comap (includeRight : A →ₐ[B] p.asIdeal.Fiber A).toRingHom = Q at he
    have hm := congrArg (fun N : Matrix (Fin m) (Fin n) (p.asIdeal.Fiber A) => N i j) (h p)
    change (includeRight : A →ₐ[B] p.asIdeal.Fiber A) (M i j) = 0 at hm
    change M i j ∈ Q.asIdeal
    rw [← he]
    change (includeRight : A →ₐ[B] p.asIdeal.Fiber A) (M i j) ∈ v.asIdeal
    rw [hm]
    exact v.asIdeal.zero_mem
  · refine ⟨DualNumber.eps, ?_, ?_⟩
    · intro h
      have := congrArg TrivSqZeroExt.snd h
      simpa using this
    · intro p
      let A := DualNumber ℚ
      let e := Algebra.TensorProduct.rid A p.asIdeal.ResidueField p.asIdeal.ResidueField
      apply e.injective
      rw [map_zero]
      apply isNilpotent_iff_eq_zero.mp
      exact (show IsNilpotent (DualNumber.eps : A) from ⟨2, DualNumber.eps_pow_two⟩).map
        (e.toRingHom.comp (includeRight : A →ₐ[A] p.asIdeal.Fiber A).toRingHom)
