import OMAStatements.S_mo_295949

namespace OMA.S_mo_295949.Proof

noncomputable section

private lemma conic_reduction_homeomorph
    {G M E : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    [AddCommGroup E] [Module ℝ E]
    (H : ConicHamiltonianSpace G M E) (ξ : E) {lam : ℝ} (hlam : 0 < lam) :
    Nonempty (SymplecticReduction G H.μ ξ ≃ₜ SymplecticReduction G H.μ (lam • ξ)) := by
  have hd_ne : H.deg ≠ 0 := H.deg_pos.ne'
  have hlam_inv : 0 < lam⁻¹ := inv_pos.mpr hlam
  let s : {r : ℝ // 0 < r} := ⟨lam ^ (1 / H.deg), Real.rpow_pos_of_pos hlam _⟩
  let t : {r : ℝ // 0 < r} := ⟨lam⁻¹ ^ (1 / H.deg), Real.rpow_pos_of_pos hlam_inv _⟩
  have hs_pow : s.1 ^ H.deg = lam := by
    change (lam ^ (1 / H.deg)) ^ H.deg = lam
    rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have ht_pow : t.1 ^ H.deg = lam⁻¹ := by
    change (lam⁻¹ ^ (1 / H.deg)) ^ H.deg = lam⁻¹
    rw [← Real.rpow_mul hlam_inv.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hst : s.1 * t.1 = 1 := by
    change lam ^ (1 / H.deg) * lam⁻¹ ^ (1 / H.deg) = 1
    rw [← Real.mul_rpow hlam.le hlam_inv.le, mul_inv_cancel₀ hlam.ne', Real.one_rpow]
  have hts : t.1 * s.1 = 1 := by rw [mul_comm, hst]
  let toLevel : {p : M // H.μ p = ξ} → {p : M // H.μ p = lam • ξ} :=
    fun p => ⟨H.scale s p.1, by rw [H.μ_homog, hs_pow, p.2]⟩
  let invLevel : {p : M // H.μ p = lam • ξ} → {p : M // H.μ p = ξ} :=
    fun p => ⟨H.scale t p.1, by
      rw [H.μ_homog, ht_pow, p.2, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]⟩
  have hcont_to : Continuous toLevel :=
    Continuous.subtype_mk ((H.scale_continuous s).comp continuous_subtype_val) _
  have hcont_inv : Continuous invLevel :=
    Continuous.subtype_mk ((H.scale_continuous t).comp continuous_subtype_val) _
  have hresp_to : ∀ p q : {p : M // H.μ p = ξ},
      (orbitSetoid G H.μ ξ).r p q →
      Quotient.mk (orbitSetoid G H.μ (lam • ξ)) (toLevel p) =
      Quotient.mk (orbitSetoid G H.μ (lam • ξ)) (toLevel q) := by
    intro p q ⟨g, hg⟩
    apply Quotient.sound
    exact ⟨g, by change g • H.scale s p.1 = H.scale s q.1; rw [← H.scale_equivariant, hg]⟩
  have hresp_inv : ∀ p q : {p : M // H.μ p = lam • ξ},
      (orbitSetoid G H.μ (lam • ξ)).r p q →
      Quotient.mk (orbitSetoid G H.μ ξ) (invLevel p) =
      Quotient.mk (orbitSetoid G H.μ ξ) (invLevel q) := by
    intro p q ⟨g, hg⟩
    apply Quotient.sound
    exact ⟨g, by change g • H.scale t p.1 = H.scale t q.1; rw [← H.scale_equivariant, hg]⟩
  have hleft : ∀ p : {p : M // H.μ p = ξ}, invLevel (toLevel p) = p := by
    intro p
    apply Subtype.ext
    change H.scale t (H.scale s p.1) = p.1
    rw [← H.scale_mul]
    have h1 : (⟨t.1 * s.1, mul_pos t.2 s.2⟩ : {r : ℝ // 0 < r}) = ⟨1, zero_lt_one⟩ :=
      Subtype.ext hts
    rw [h1, H.scale_one]
  have hright : ∀ p : {p : M // H.μ p = lam • ξ}, toLevel (invLevel p) = p := by
    intro p
    apply Subtype.ext
    change H.scale s (H.scale t p.1) = p.1
    rw [← H.scale_mul]
    have h1 : (⟨s.1 * t.1, mul_pos s.2 t.2⟩ : {r : ℝ // 0 < r}) = ⟨1, zero_lt_one⟩ :=
      Subtype.ext hst
    rw [h1, H.scale_one]
  exact ⟨{
    toFun := Quotient.lift (fun p => Quotient.mk _ (toLevel p)) hresp_to
    invFun := Quotient.lift (fun p => Quotient.mk _ (invLevel p)) hresp_inv
    left_inv := fun q => Quotient.inductionOn q fun p => by
      change Quotient.mk _ (invLevel (toLevel p)) = Quotient.mk _ p
      rw [hleft p]
    right_inv := fun q => Quotient.inductionOn q fun p => by
      change Quotient.mk _ (toLevel (invLevel p)) = Quotient.mk _ p
      rw [hright p]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hcont_to)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hcont_inv)
  }⟩

private def weightedConic (m r : ℕ) (k : Fin r → ℕ) :
    ConicHamiltonianSpace UnitCircle (WeightedSpace m r k) ℝ where
  μ := weightedMomentMap m r k
  μ_inv z p := by
    unfold weightedMomentMap
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ‖z.1⁻¹ * p.1 i‖ ^ 2 = ‖p.1 i‖ ^ 2
      rw [norm_mul, norm_inv, z.2, inv_one, one_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change (k j : ℝ) * ‖z.1 ^ (k j) * p.2 j‖ ^ 2 = (k j : ℝ) * ‖p.2 j‖ ^ 2
      rw [norm_mul, norm_pow, z.2, one_pow, one_mul]
  scale s p := (fun i => (s.1 : ℂ) * p.1 i, fun j => (s.1 : ℂ) * p.2 j)
  scale_continuous s := by
    have h1 : Continuous (fun p : WeightedSpace m r k => fun i : Fin m => (s.1 : ℂ) * p.1 i) :=
      continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_fst)
    have h2 : Continuous (fun p : WeightedSpace m r k => fun j : Fin r => (s.1 : ℂ) * p.2 j) :=
      continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp continuous_snd)
    exact h1.prodMk h2
  scale_one p := by
    change (fun i => ((1 : ℝ) : ℂ) * p.1 i, fun j => ((1 : ℝ) : ℂ) * p.2 j) = p
    ext i <;> simp
  scale_mul s t p := by
    change (fun i => ((s.1 * t.1 : ℝ) : ℂ) * p.1 i,
        fun j => ((s.1 * t.1 : ℝ) : ℂ) * p.2 j) =
      (fun i => (s.1 : ℂ) * ((t.1 : ℂ) * p.1 i),
        fun j => (s.1 : ℂ) * ((t.1 : ℂ) * p.2 j))
    ext i <;> simp [mul_assoc]
  scale_equivariant s z p := by
    change (fun i => (s.1 : ℂ) * (z.1⁻¹ * p.1 i),
        fun j => (s.1 : ℂ) * (z.1 ^ (k j) * p.2 j)) =
      (fun i => z.1⁻¹ * ((s.1 : ℂ) * p.1 i),
        fun j => z.1 ^ (k j) * ((s.1 : ℂ) * p.2 j))
    ext i <;> simp [mul_left_comm]
  deg := 2
  deg_pos := two_pos
  μ_homog s p := by
    unfold weightedMomentMap
    rw [Real.rpow_two, smul_eq_mul, mul_sub]
    have hs_norm : ‖(s.1 : ℂ)‖ = s.1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg s.2.le]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(s.1 : ℂ) * p.1 i‖ ^ 2 = s.1 ^ 2 * ‖p.1 i‖ ^ 2
      rw [norm_mul, hs_norm, mul_pow]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (k j : ℝ) * ‖(s.1 : ℂ) * p.2 j‖ ^ 2 = s.1 ^ 2 * ((k j : ℝ) * ‖p.2 j‖ ^ 2)
      rw [norm_mul, hs_norm, mul_pow]
      ring

private lemma weighted_reduction_homeomorph_bundle (m r : ℕ) (k : Fin r → ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Nonempty (SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
      WeightedBundleQuotient m r k) := by
  let uNormSq : WeightedSpace m r k → ℝ := fun p => ∑ i : Fin m, ‖p.1 i‖ ^ 2
  let vWeightSq : WeightedSpace m r k → ℝ := fun p => ∑ j : Fin r, (k j : ℝ) * ‖p.2 j‖ ^ 2
  have hv_nonneg : ∀ p : WeightedSpace m r k, 0 ≤ vWeightSq p := fun p =>
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg (k j)) (sq_nonneg _)
  have hu_eq : ∀ p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ},
      uNormSq p.1 = ξ + vWeightSq p.1 := fun p => by
    have hp : uNormSq p.1 - vWeightSq p.1 = ξ := p.2
    linarith
  have hu_pos : ∀ p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ},
      0 < uNormSq p.1 := fun p => by
    rw [hu_eq p]
    linarith [hv_nonneg p.1]
  have hsqrt_u_pos : ∀ p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ},
      0 < Real.sqrt (uNormSq p.1) := fun p => Real.sqrt_pos.mpr (hu_pos p)
  have hrad_pos : ∀ q : WeightedSpace m r k, 0 < ξ + vWeightSq q := fun q => by
    linarith [hv_nonneg q]
  let toSphere : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} →
      WeightedSphereBundle m r k := fun p =>
    ⟨(fun i => (((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹) * p.1.1 i, p.1.2), by
      have hsq : Real.sqrt (uNormSq p.1) ^ 2 = uNormSq p.1 :=
        Real.sq_sqrt (hu_pos p).le
      have hnorm : ‖((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)‖ = Real.sqrt (uNormSq p.1) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hsqrt_u_pos p).le]
      calc ∑ i : Fin m, ‖(((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹) * p.1.1 i‖ ^ 2
          = ∑ i : Fin m, (Real.sqrt (uNormSq p.1))⁻¹ ^ 2 * ‖p.1.1 i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_inv, hnorm, mul_pow]
        _ = (Real.sqrt (uNormSq p.1))⁻¹ ^ 2 * uNormSq p.1 := by
            rw [← Finset.mul_sum]
        _ = (uNormSq p.1)⁻¹ * uNormSq p.1 := by
            rw [inv_pow, hsq]
        _ = 1 := inv_mul_cancel₀ (hu_pos p).ne'⟩
  let fromSphere : WeightedSphereBundle m r k →
      {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} := fun q =>
    ⟨(fun i => ((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i, q.1.2), by
      unfold weightedMomentMap
      have hrad : 0 ≤ ξ + vWeightSq q.1 := (hrad_pos q.1).le
      have hnorm : ‖((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ)‖ =
          Real.sqrt (ξ + vWeightSq q.1) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsum : (∑ i : Fin m, ‖((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i‖ ^ 2) =
          ξ + vWeightSq q.1 := by
        calc ∑ i : Fin m, ‖((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i‖ ^ 2
            = ∑ i : Fin m, (Real.sqrt (ξ + vWeightSq q.1)) ^ 2 * ‖q.1.1 i‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_mul, hnorm, mul_pow]
          _ = (Real.sqrt (ξ + vWeightSq q.1)) ^ 2 * (∑ i : Fin m, ‖q.1.1 i‖ ^ 2) := by
              rw [← Finset.mul_sum]
          _ = (ξ + vWeightSq q.1) * 1 := by
              rw [Real.sq_sqrt hrad, q.2]
          _ = ξ + vWeightSq q.1 := mul_one _
      change (∑ i : Fin m, ‖((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i‖ ^ 2) -
          vWeightSq q.1 = ξ
      rw [hsum]
      ring⟩
  have hcont_uNormSq : Continuous uNormSq :=
    continuous_finsetSum _ fun i _ =>
      (continuous_norm.comp ((continuous_apply i).comp continuous_fst)).pow 2
  have hcont_vWeightSq : Continuous vWeightSq :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul
        ((continuous_norm.comp ((continuous_apply j).comp continuous_snd)).pow 2)
  have hcont_to : Continuous toSphere := by
    refine Continuous.subtype_mk ?_ _
    have hscale : Continuous
        (fun p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} =>
          (((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹)) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (hcont_uNormSq.comp continuous_subtype_val))).inv₀
        (fun p => Complex.ofReal_ne_zero.mpr (hsqrt_u_pos p).ne')
    have h1 : Continuous
        (fun p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} =>
          fun i : Fin m => (((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹) * p.1.1 i) :=
      continuous_pi fun i =>
        hscale.mul ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
    have h2 : Continuous
        (fun p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} => p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact h1.prodMk h2
  have hcont_from : Continuous fromSphere := by
    refine Continuous.subtype_mk ?_ _
    have hscale : Continuous (fun q : WeightedSphereBundle m r k =>
        ((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp
          (continuous_const.add (hcont_vWeightSq.comp continuous_subtype_val)))
    have h1 : Continuous (fun q : WeightedSphereBundle m r k =>
        fun i : Fin m => ((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i) :=
      continuous_pi fun i =>
        hscale.mul ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
    have h2 : Continuous (fun q : WeightedSphereBundle m r k => q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact h1.prodMk h2
  have huNormSq_inv : ∀ (z : UnitCircle) (p : WeightedSpace m r k),
      uNormSq (z • p) = uNormSq p := fun z p => by
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖z.1⁻¹ * p.1 i‖ ^ 2 = ‖p.1 i‖ ^ 2
    rw [norm_mul, norm_inv, z.2, inv_one, one_mul]
  have hvWeightSq_inv : ∀ (z : UnitCircle) (p : WeightedSpace m r k),
      vWeightSq (z • p) = vWeightSq p := fun z p => by
    refine Finset.sum_congr rfl fun j _ => ?_
    change (k j : ℝ) * ‖z.1 ^ (k j) * p.2 j‖ ^ 2 = (k j : ℝ) * ‖p.2 j‖ ^ 2
    rw [norm_mul, norm_pow, z.2, one_pow, one_mul]
  have hresp_to : ∀ p q : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ},
      (orbitSetoid UnitCircle (weightedMomentMap m r k) ξ).r p q →
      Quotient.mk (weightedBundleSetoid m r k) (toSphere p) =
      Quotient.mk (weightedBundleSetoid m r k) (toSphere q) := by
    intro p q ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨z, ?_⟩
    have hq_norm : uNormSq q.1 = uNormSq p.1 := by rw [← hz, huNormSq_inv]
    change (fun i => z.1⁻¹ * ((((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹) * p.1.1 i),
        fun j => z.1 ^ (k j) * p.1.2 j) =
      (fun i => (((Real.sqrt (uNormSq q.1) : ℝ) : ℂ)⁻¹) * q.1.1 i, q.1.2)
    have h1 : ∀ i, z.1⁻¹ * p.1.1 i = q.1.1 i := fun i => congrFun (congrArg Prod.fst hz) i
    have h2 : (fun j => z.1 ^ (k j) * p.1.2 j) = q.1.2 := congrArg Prod.snd hz
    rw [hq_norm, h2]
    refine Prod.ext ?_ rfl
    funext i
    dsimp only
    rw [← h1 i, mul_left_comm]
  have hresp_from : ∀ p q : WeightedSphereBundle m r k,
      (weightedBundleSetoid m r k).r p q →
      Quotient.mk (orbitSetoid UnitCircle (weightedMomentMap m r k) ξ) (fromSphere p) =
      Quotient.mk (orbitSetoid UnitCircle (weightedMomentMap m r k) ξ) (fromSphere q) := by
    intro p q ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨z, ?_⟩
    have hq_v : vWeightSq q.1 = vWeightSq p.1 := by rw [← hz, hvWeightSq_inv]
    change (fun i => z.1⁻¹ * (((Real.sqrt (ξ + vWeightSq p.1) : ℝ) : ℂ) * p.1.1 i),
        fun j => z.1 ^ (k j) * p.1.2 j) =
      (fun i => ((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i, q.1.2)
    have h1 : ∀ i, z.1⁻¹ * p.1.1 i = q.1.1 i := fun i => congrFun (congrArg Prod.fst hz) i
    have h2 : (fun j => z.1 ^ (k j) * p.1.2 j) = q.1.2 := congrArg Prod.snd hz
    rw [hq_v, h2]
    refine Prod.ext ?_ rfl
    funext i
    dsimp only
    rw [← h1 i, mul_left_comm]
  have hleft : ∀ p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ},
      fromSphere (toSphere p) = p := by
    intro p
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    change ((Real.sqrt (ξ + vWeightSq p.1) : ℝ) : ℂ) *
      ((((Real.sqrt (uNormSq p.1) : ℝ) : ℂ)⁻¹) * p.1.1 i) = p.1.1 i
    rw [← hu_eq p, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hsqrt_u_pos p).ne'), one_mul]
  have hright : ∀ q : WeightedSphereBundle m r k,
      toSphere (fromSphere q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    have hrad : 0 < ξ + vWeightSq q.1 := hrad_pos q.1
    have hsqrt_ne : ((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrad).ne'
    have hu_from : uNormSq (fromSphere q).1 = ξ + vWeightSq q.1 := by
      have hp : weightedMomentMap m r k (fromSphere q).1 = ξ := (fromSphere q).2
      have hv : vWeightSq (fromSphere q).1 = vWeightSq q.1 := rfl
      have hdef : uNormSq (fromSphere q).1 - vWeightSq (fromSphere q).1 = ξ := hp
      linarith
    change (((Real.sqrt (uNormSq (fromSphere q).1) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt (ξ + vWeightSq q.1) : ℝ) : ℂ) * q.1.1 i) = q.1.1 i
    rw [hu_from, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  exact ⟨{
    toFun := Quotient.lift (fun p => Quotient.mk _ (toSphere p)) hresp_to
    invFun := Quotient.lift (fun q => Quotient.mk _ (fromSphere q)) hresp_from
    left_inv := fun x => Quotient.inductionOn x fun p => by
      change Quotient.mk _ (fromSphere (toSphere p)) = Quotient.mk _ p
      rw [hleft p]
    right_inv := fun y => Quotient.inductionOn y fun q => by
      change Quotient.mk _ (toSphere (fromSphere q)) = Quotient.mk _ q
      rw [hright q]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hcont_to)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hcont_from)
  }⟩

private lemma puncturedC2_free (z : UnitCircle) (p : PuncturedC2) (h : z • p = p) : z = 1 := by
  have hval : (z.1 * p.1.1, z.1 * p.1.2) = (p.1.1, p.1.2) := congrArg Subtype.val h
  have h1 : z.1 * p.1.1 = p.1.1 := congrArg Prod.fst hval
  have h2 : z.1 * p.1.2 = p.1.2 := congrArg Prod.snd hval
  apply Subtype.ext
  change z.1 = 1
  by_cases hx : p.1.1 = 0
  · have hy : p.1.2 ≠ 0 := by
      intro hy0
      exact p.2 (Prod.ext hx hy0)
    exact mul_right_cancel₀ hy (by rw [h2, one_mul])
  · exact mul_right_cancel₀ hx (by rw [h1, one_mul])

private lemma shiftedMomentMap_inv (z : UnitCircle) (p : PuncturedC2) :
    shiftedMomentMap (z • p) = shiftedMomentMap p := by
  unfold shiftedMomentMap
  change ‖z.1 * p.1.1‖ ^ 2 + ‖z.1 * p.1.2‖ ^ 2 - 2 = ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 - 2
  rw [norm_mul, norm_mul, z.2, one_mul, one_mul]

private lemma shiftedMomentMap_scaling_fails :
    ∃ (ξ lam : ℝ), 0 < lam ∧
      Nonempty (SymplecticReduction UnitCircle shiftedMomentMap ξ) ∧
      IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap (lam * ξ)) ∧
      IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap ξ ≃ₜ
        SymplecticReduction UnitCircle shiftedMomentMap (lam * ξ)) := by
  refine ⟨-1, 3, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨Quotient.mk _ ⟨⟨(1, 0), by simp⟩, ?_⟩⟩
    unfold shiftedMomentMap
    norm_num
  · refine ⟨fun q => Quotient.inductionOn q fun p => ?_⟩
    have hp : ‖p.1.1.1‖ ^ 2 + ‖p.1.1.2‖ ^ 2 - 2 = 3 * (-1) := p.2
    have h1 : 0 ≤ ‖p.1.1.1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖p.1.1.2‖ ^ 2 := sq_nonneg _
    linarith
  · refine ⟨fun e => ?_⟩
    have h0 : SymplecticReduction UnitCircle shiftedMomentMap (-1) :=
      Quotient.mk _ ⟨⟨(1, 0), by simp⟩, by unfold shiftedMomentMap; norm_num⟩
    have h_empty : IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap (3 * (-1))) := by
      refine ⟨fun q => Quotient.inductionOn q fun p => ?_⟩
      have hp : ‖p.1.1.1‖ ^ 2 + ‖p.1.1.2‖ ^ 2 - 2 = 3 * (-1) := p.2
      have h1 : 0 ≤ ‖p.1.1.1‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖p.1.1.2‖ ^ 2 := sq_nonneg _
      linarith
    exact h_empty.false (e h0)

end

end OMA.S_mo_295949.Proof

open OMA.S_mo_295949 in
theorem OMA.solution : type_of% @OMA.S_mo_295949.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M E _ _ _ _ _ H ξ lam hlam
    exact OMA.S_mo_295949.Proof.conic_reduction_homeomorph H ξ hlam
  · intro m r k
    refine ⟨?_, ?_⟩
    · intro ξ lam hlam
      exact OMA.S_mo_295949.Proof.conic_reduction_homeomorph
        (OMA.S_mo_295949.Proof.weightedConic m r k) ξ hlam
    · intro ξ hξ
      exact OMA.S_mo_295949.Proof.weighted_reduction_homeomorph_bundle m r k hξ
  · exact ⟨OMA.S_mo_295949.Proof.puncturedC2_free,
      OMA.S_mo_295949.Proof.shiftedMomentMap_inv,
      OMA.S_mo_295949.Proof.shiftedMomentMap_scaling_fails⟩
