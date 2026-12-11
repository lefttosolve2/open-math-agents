import OMAReductions.R_mo_368849_R1
import Mathlib

namespace Mo368849H2

private structure DualNum (K : Type) where
  val : TrivSqZeroExt K K

private def dualEquiv (K : Type) : DualNum K ≃ TrivSqZeroExt K K :=
  ⟨DualNum.val, DualNum.mk, fun _ => rfl, fun _ => rfl⟩

private instance instCommRingDualNum (K : Type) [CommRing K] : CommRing (DualNum K) :=
  (dualEquiv K).commRing

private def dualRingEquiv (K : Type) [CommRing K] : DualNum K ≃+* TrivSqZeroExt K K :=
  (dualEquiv K).ringEquiv

private lemma isLocalization_intermediateField_adjoin
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (B : Set K) (hB : AlgebraicIndependent k (Subtype.val : B → K)) :
    let F : IntermediateField k K := IntermediateField.adjoin k B
    let toF : MvPolynomial B k →ₐ[k] F :=
      MvPolynomial.aeval (fun b : B => (⟨b.1, IntermediateField.subset_adjoin k B b.2⟩ : F))
    letI : Algebra (MvPolynomial B k) F := toF.toRingHom.toAlgebra
    IsLocalization (nonZeroDivisors (MvPolynomial B k)) F := by
  intro F toF
  let _ : Algebra (MvPolynomial B k) F := toF.toRingHom.toAlgebra
  have hcomp : F.val.comp toF = MvPolynomial.aeval (Subtype.val : B → K) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp [toF]
  have h_aeval_inj : Function.Injective (MvPolynomial.aeval (R := k) (Subtype.val : B → K)) :=
    algebraicIndependent_iff_injective_aeval.mp hB
  have h_toF_inj : Function.Injective toF := by
    intro p q hpq
    apply h_aeval_inj
    have h1 := congrArg F.val hpq
    simpa only [← AlgHom.comp_apply, hcomp] using h1
  refine
    { map_units := fun y => by
        change IsUnit (toF y.1)
        refine isUnit_iff_ne_zero.mpr (fun h0 => ?_)
        have hy0 : y.1 = 0 := h_toF_inj (h0.trans (map_zero toF).symm)
        exact nonZeroDivisors.ne_zero y.2 hy0
      surj := fun z => by
        let E : IntermediateField k K :=
          { carrier := { x : K | ∃ p q : MvPolynomial B k, q ≠ 0 ∧
              x * MvPolynomial.aeval Subtype.val q = MvPolynomial.aeval Subtype.val p }
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := by
              rintro x y ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
              refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
              simp only [map_add, map_mul]
              linear_combination MvPolynomial.aeval Subtype.val q₂ * h₁ +
                MvPolynomial.aeval Subtype.val q₁ * h₂
            mul_mem' := by
              rintro x y ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
              refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
              simp only [map_mul]
              calc
                x * y * (MvPolynomial.aeval Subtype.val q₁ * MvPolynomial.aeval Subtype.val q₂)
                    = (x * MvPolynomial.aeval Subtype.val q₁) *
                        (y * MvPolynomial.aeval Subtype.val q₂) := by ring
                _ = MvPolynomial.aeval Subtype.val p₁ * MvPolynomial.aeval Subtype.val p₂ := by
                    rw [h₁, h₂]
            inv_mem' := by
              rintro x ⟨p, q, hq, h⟩
              by_cases hx : x = 0
              · rw [hx, inv_zero]
                exact ⟨0, 1, one_ne_zero, by simp⟩
              · have hqK : MvPolynomial.aeval (R := k) (Subtype.val : B → K) q ≠ 0 := by
                  intro h0
                  exact hq (h_aeval_inj (h0.trans (map_zero _).symm))
                have hpK : MvPolynomial.aeval (R := k) (Subtype.val : B → K) p ≠ 0 := by
                  rw [← h]
                  exact mul_ne_zero hx hqK
                have hp0 : p ≠ 0 := by
                  intro h0
                  rw [h0, map_zero] at hpK
                  exact hpK rfl
                refine ⟨q, p, hp0, ?_⟩
                rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
            algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩ }
        have hFE : F ≤ E := by
          rw [IntermediateField.adjoin_le_iff]
          intro b hb
          exact ⟨MvPolynomial.X ⟨b, hb⟩, 1, one_ne_zero, by simp⟩
        obtain ⟨p, q, hq, hzq⟩ := hFE z.2
        refine ⟨(p, ⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩), ?_⟩
        apply Subtype.ext
        change z.1 * F.val (toF q) = F.val (toF p)
        simpa only [← AlgHom.comp_apply, hcomp] using hzq
      exists_of_eq := fun {x y} hxy => by
        have h : x = y := h_toF_inj hxy
        exact ⟨1, by rw [h]⟩ }

private lemma formallyUnramified_not_transcendental
    {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Algebra.FormallyUnramified k K] (t : K) (ht_trans : Transcendental k t) : False := by
  classical
  have ht_ind : AlgebraicIndepOn k id ({t} : Set K) := by
    change AlgebraicIndependent k (fun y : ({t} : Set K) => y.1)
    exact (algebraicIndependent_singleton_iff (⟨t, Set.mem_singleton t⟩ : ({t} : Set K))).mpr ht_trans
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset ht_ind
  have htB : t ∈ B := hsub (Set.mem_singleton t)
  set F : IntermediateField k K := IntermediateField.adjoin k B
  let toF : MvPolynomial B k →ₐ[k] F :=
    MvPolynomial.aeval (fun b : B => (⟨b.1, IntermediateField.subset_adjoin k B b.2⟩ : F))
  let algPF : Algebra (MvPolynomial B k) F := toF.toRingHom.toAlgebra
  let algPK : Algebra (MvPolynomial B k) K :=
    (MvPolynomial.aeval (R := k) (Subtype.val : B → K)).toRingHom.toAlgebra
  have hcompF : F.val.comp toF = MvPolynomial.aeval (Subtype.val : B → K) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp [toF]
  have : IsScalarTower k (MvPolynomial B k) K := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap k K c = MvPolynomial.aeval (R := k) (Subtype.val : B → K) (MvPolynomial.C c)
    simp)
  have : IsScalarTower (MvPolynomial B k) F K := IsScalarTower.of_algebraMap_eq (fun p => by
    change MvPolynomial.aeval (R := k) (Subtype.val : B → K) p = F.val (toF p)
    exact (AlgHom.congr_fun hcompF p).symm)
  have : IsLocalization (nonZeroDivisors (MvPolynomial B k)) F :=
    isLocalization_intermediateField_adjoin B hB.1
  have : Algebra.FormallySmooth (MvPolynomial B k) F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors (MvPolynomial B k))
  have : Algebra.IsAlgebraic F K := by
    have h1 := hB.isAlgebraic_field
    rw [Subtype.range_val] at h1
    exact h1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsSeparable F K :=
    ⟨fun y => (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic y).isIntegral).separable⟩
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallySmooth (MvPolynomial B k) K :=
    Algebra.FormallySmooth.comp (MvPolynomial B k) F K
  let φTSZE : MvPolynomial B k →ₐ[k] TrivSqZeroExt K K :=
    MvPolynomial.aeval (fun b : B =>
      TrivSqZeroExt.inl b.1 + if b.1 = t then TrivSqZeroExt.inr (1 : K) else 0)
  let e := dualRingEquiv K
  let φ : MvPolynomial B k →+* DualNum K := e.symm.toRingHom.comp φTSZE.toRingHom
  let algkD : Algebra k (DualNum K) :=
    (e.symm.toRingHom.comp (algebraMap k (TrivSqZeroExt K K))).toAlgebra
  let algPD : Algebra (MvPolynomial B k) (DualNum K) := φ.toAlgebra
  have : IsScalarTower k (MvPolynomial B k) (DualNum K) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change e.symm (algebraMap k (TrivSqZeroExt K K) c) =
        e.symm (φTSZE (MvPolynomial.C c))
      simp [φTSZE])
  have hfst_comp : (TrivSqZeroExt.fstHom k K K).comp φTSZE =
      MvPolynomial.aeval (R := k) (Subtype.val : B → K) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, φTSZE]
    split_ifs <;> simp
  let fstRing : DualNum K →+* K := (TrivSqZeroExt.fstHom k K K).toRingHom.comp e.toRingHom
  let fstP : DualNum K →ₐ[MvPolynomial B k] K :=
    { fstRing with
      commutes' := fun p => by
        change (TrivSqZeroExt.fstHom k K K) (e (e.symm (φTSZE p))) =
          MvPolynomial.aeval (R := k) (Subtype.val : B → K) p
        rw [RingEquiv.apply_symm_apply]
        exact AlgHom.congr_fun hfst_comp p }
  have hfst_surj : Function.Surjective fstP := fun y =>
    ⟨e.symm (TrivSqZeroExt.inl y), by
      change (TrivSqZeroExt.fstHom k K K) (e (e.symm (TrivSqZeroExt.inl y))) = y
      rw [RingEquiv.apply_symm_apply]
      rfl⟩
  have hfst_nilp : IsNilpotent (RingHom.ker (fstP : DualNum K →+* K)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    have ha0 : (e a).fst = 0 := ha
    have hb0 : (e b).fst = 0 := hb
    apply e.injective
    rw [map_mul, map_zero]
    apply TrivSqZeroExt.ext
    · simp [ha0, hb0]
    · simp [ha0, hb0]
  let ψ : K →ₐ[MvPolynomial B k] DualNum K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial B k) K) fstP hfst_surj hfst_nilp
  let ψk : K →ₐ[k] DualNum K := ψ.restrictScalars k
  let inlk : K →ₐ[k] DualNum K :=
    { e.symm.toRingHom.comp (TrivSqZeroExt.inlHom K K) with
      commutes' := fun c => by
        change e.symm (TrivSqZeroExt.inl (algebraMap k K c)) =
          e.symm (algebraMap k (TrivSqZeroExt K K) c)
        rfl }
  have hψ_eq : ψk = inlk := by
    refine Algebra.FormallyUnramified.ext' fstRing hfst_nilp ψk inlk (fun y => ?_)
    have h1 := Algebra.FormallySmooth.liftOfSurjective_apply
      (AlgHom.id (MvPolynomial B k) K) fstP hfst_surj hfst_nilp y
    have h2 : fstRing (inlk y) = y := by
      change (TrivSqZeroExt.fstHom k K K) (e (e.symm (TrivSqZeroExt.inl y))) = y
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [h2]
    exact h1
  have hψt : e (ψk t) = TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1 := by
    have ht_eq : algebraMap (MvPolynomial B k) K (MvPolynomial.X ⟨t, htB⟩) = t := by
      change MvPolynomial.aeval (R := k) (Subtype.val : B → K) (MvPolynomial.X ⟨t, htB⟩) = t
      simp
    calc
      e (ψk t) = e (ψ (algebraMap (MvPolynomial B k) K (MvPolynomial.X ⟨t, htB⟩))) := by
        rw [ht_eq]; rfl
      _ = e (algebraMap (MvPolynomial B k) (DualNum K) (MvPolynomial.X ⟨t, htB⟩)) := by
        rw [ψ.commutes]
      _ = e (e.symm (φTSZE (MvPolynomial.X ⟨t, htB⟩))) := rfl
      _ = φTSZE (MvPolynomial.X ⟨t, htB⟩) := RingEquiv.apply_symm_apply e _
      _ = TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1 := by simp [φTSZE]
  have h10 : (1 : K) = 0 := by
    have heq := congrArg (fun f : K →ₐ[k] DualNum K => (e (f t)).snd) hψ_eq
    rw [hψt] at heq
    have hinl : e (inlk t) = TrivSqZeroExt.inl t := RingEquiv.apply_symm_apply e _
    rw [hinl] at heq
    simp at heq
  exact one_ne_zero h10

end Mo368849H2

theorem OMA.solution : OMA.R_mo_368849_R1.H2 := by
  classical
  intro k A _ _ _ _ hUnr
  refine ⟨fun x => ?_⟩
  by_contra hnotInt
  have h_aeval_inj : Function.Injective (Polynomial.aeval (R := k) x) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply hnotInt
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    refine ⟨Polynomial.C p.leadingCoeff⁻¹ * p, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    · rw [← Polynomial.aeval_def, map_mul, hp, mul_zero]
  let S : Submonoid A :=
    (nonZeroDivisors (Polynomial k)).map (Polynomial.aeval (R := k) x).toRingHom.toMonoidHom
  have h0_notMem : (0 : A) ∉ S := by
    rintro ⟨p, hp, hp0⟩
    have hpz : p = 0 := h_aeval_inj (hp0.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero hp hpz
  have : Nontrivial (Localization S) := by
    rw [nontrivial_iff]
    refine ⟨0, 1, fun h01 => ?_⟩
    have h01' : algebraMap A (Localization S) 0 = algebraMap A (Localization S) 1 := by
      simpa only [map_zero, map_one] using h01
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h01'
    simp only [mul_zero, mul_one] at hc
    exact h0_notMem (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization S)
  let K : Type := Localization S ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  have : Algebra.FormallyUnramified k (Localization S) := inferInstance
  have : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.quotient m
  let t : K := algebraMap A K x
  have ht_trans : Transcendental k t := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := halg
    have hpS : Polynomial.aeval (R := k) x p ∈ S :=
      ⟨p, mem_nonZeroDivisors_of_ne_zero hp0, rfl⟩
    have huL : IsUnit (algebraMap A (Localization S) (Polynomial.aeval (R := k) x p)) :=
      IsLocalization.map_units (Localization S) ⟨_, hpS⟩
    have huK : IsUnit (algebraMap A K (Polynomial.aeval (R := k) x p)) := by
      have hmap : algebraMap A K = (Ideal.Quotient.mk m).comp (algebraMap A (Localization S)) := rfl
      rw [hmap, RingHom.comp_apply]
      exact huL.map (Ideal.Quotient.mk m)
    have hpt : algebraMap A K (Polynomial.aeval (R := k) x p) = Polynomial.aeval t p := by
      have hcomp := Polynomial.aeval_algebraMap_apply K x p
      simpa only [t] using hcomp.symm
    rw [hpt, hp] at huK
    exact huK.ne_zero rfl
  exact Mo368849H2.formallyUnramified_not_transcendental t ht_trans
