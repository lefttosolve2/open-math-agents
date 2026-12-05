import OMAStatements.S_mo_136038

open AlgebraicGeometry CategoryTheory Polynomial

namespace OMA.Cex

abbrev K := FractionRing (Polynomial (ZMod 2))

noncomputable abbrev a : K := algebraMap (Polynomial (ZMod 2)) K Polynomial.X

lemma not_sq (b : K) : b ^ 2 ≠ a := by
  intro h
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial (ZMod 2)) b
  have hq' : algebraMap (Polynomial (ZMod 2)) K q ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hq')] at h
  have h2 : p ^ 2 = Polynomial.X * q ^ 2 := by
    apply IsFractionRing.injective (Polynomial (ZMod 2)) K
    simpa using h
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hq0] at h2
  have := congrArg Polynomial.natDegree h2
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero 2 hq0), natDegree_pow, natDegree_X] at this
  omega

lemma irr : Irreducible (X ^ 2 - C a : K[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

instance : Fact (Irreducible (X ^ 2 - C a : K[X])) := ⟨irr⟩

abbrev L := AdjoinRoot (X ^ 2 - C a : K[X])

lemma finrank_L : Module.finrank K L = 2 := by
  rw [(AdjoinRoot.powerBasis irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C]

end OMA.Cex

namespace OMA.Cex

instance : Module.Finite K L := (AdjoinRoot.powerBasis irr.ne_zero).finite

lemma two_eq_zero : (2 : L) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) L) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma algHom_eq_id (φ : L →ₐ[K] L) : φ = AlgHom.id K L := by
  apply AdjoinRoot.algHom_ext
  set r := AdjoinRoot.root (X ^ 2 - C a : K[X])
  have hr : r ^ 2 = algebraMap K L a := by
    have := AdjoinRoot.eval₂_root (X ^ 2 - C a : K[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    rw [sub_eq_zero] at this
    exact this
  have hφ : (φ r) ^ 2 = algebraMap K L a := by
    rw [← map_pow, hr, AlgHom.commutes]
  have h0 : (φ r - r) ^ 2 = 0 := by
    have : (φ r - r) ^ 2 = (φ r)^2 + r^2 - 2 * (φ r * r) := by ring
    rw [this, hφ, hr, two_eq_zero, ← two_mul, two_eq_zero]; ring
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  simpa [sub_eq_zero] using this

end OMA.Cex

open OMA.Cex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro H
  let f : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)
  have : IsFinite (Spec.map f) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Flat (Spec.map f) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨σ, h1, -, h3⟩ := H (Spec (CommRingCat.of L)) (Spec (CommRingCat.of K)) (Spec.map f)
    (fun y => by
      rw [Scheme.Hom.finrank_SpecMap_algebraMap K L y, Module.rankAtStalk_eq_finrank_of_free,
        finrank_L]; rfl)
  apply h3
  have hσ : σ = 𝟙 _ := by
    rw [← Spec.map_preimage σ]
    set φ := Spec.preimage σ
    rw [← Spec.map_preimage σ, ← Spec.map_comp] at h1
    have h1' := Spec.map_injective h1
    have : φ.hom = (AlgHom.id K L).toRingHom := by
      have hc : ∀ k : K, φ.hom (algebraMap K L k) = algebraMap K L k := fun k => by
        have := congrArg (fun g => g.hom k) h1'
        simpa [f] using this
      let ψ : L →ₐ[K] L := AlgHom.mk φ.hom hc
      have := algHom_eq_id ψ
      refine RingHom.ext fun x => ?_
      exact congrArg (fun g => g x) this
    have : φ = 𝟙 _ := CommRingCat.hom_ext (by rw [this]; rfl)
    rw [this, Spec.map_id]
  simp [hσ]
