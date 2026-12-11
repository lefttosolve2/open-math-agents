import OMAStatements.S_mo_335496

namespace OMA.S_mo_335496

private lemma gammaL1Hom_injective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (gammaL1Hom F K) := by
  intro p q hpq
  have h1 : (p.left : K) = (q.left : K) := by
    have h := LinearEquiv.congr_fun hpq 1
    simpa [gammaL1Hom] using h
  have hleft : p.left = q.left := Units.ext h1
  have hright : p.right = q.right := by
    ext x
    have h := LinearEquiv.congr_fun hpq x
    simp only [gammaL1Hom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [h1] at h
    exact mul_left_cancel₀ q.left.ne_zero h
  exact SemidirectProduct.ext hleft hright

private lemma natCard_gammaL1 (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    Nat.card (gammaL1 F K) = Module.finrank F K * (Nat.card K - 1) := by
  classical
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite K
  have hbij : Function.Bijective (gammaL1Hom F K).rangeRestrict :=
    ⟨fun p q h => gammaL1Hom_injective F K (congrArg Subtype.val h),
      (gammaL1Hom F K).rangeRestrict_surjective⟩
  have hcard1 : Nat.card (gammaL1 F K) =
      Nat.card (Kˣ ⋊[unitsAutAction F K] (K ≃ₐ[F] K)) :=
    (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  have hprod : (Kˣ ⋊[unitsAutAction F K] (K ≃ₐ[F] K)) ≃ (Kˣ × (K ≃ₐ[F] K)) :=
    { toFun := fun p => (p.left, p.right)
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgal : Nat.card (K ≃ₐ[F] K) = Module.finrank F K := by
    have hb := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]
  have hunits : Nat.card Kˣ = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard1, Nat.card_congr hprod, Nat.card_prod, hunits, hgal, mul_comm]

private lemma natCard_linearEquiv (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    Nat.card (K ≃ₗ[F] K) =
      ∏ i : Fin (Module.finrank F K),
        (Nat.card F ^ Module.finrank F K - Nat.card F ^ (i : ℕ)) := by
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite K
  have : Module.Finite F K := Module.Finite.of_finite
  let b := Module.finBasis F K
  let e1 : (K ≃ₗ[F] K) ≃* (K →ₗ[F] K)ˣ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F K).symm
  let e2 : (K →ₗ[F] K)ˣ ≃* Matrix.GeneralLinearGroup (Fin (Module.finrank F K)) F :=
    Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv
  rw [Nat.card_congr (e1.trans e2).toEquiv, Matrix.card_GL_field, Nat.card_eq_fintype_card]

private lemma two_pow_gt_add_two : ∀ d : ℕ, 3 ≤ d → d + 2 < 2 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      k + 1 + 2 ≤ 2 * (k + 2) := by omega
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma prod_gt_of_factor_gt {n : ℕ} (f : Fin n → ℕ) (d : ℕ)
    (hpos : ∀ i, 1 ≤ f i) (hgt : ∃ i, d < f i) :
    d < ∏ i : Fin n, f i := by
  rcases hgt with ⟨i₀, hi₀⟩
  have hle : f i₀ ≤ ∏ i : Fin n, f i := by
    have hsplit := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    have hprod_pos : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, f i :=
      Finset.one_le_prod' fun i _ => hpos i
    calc
      f i₀ = f i₀ * 1 := (mul_one _).symm
      _ ≤ f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := Nat.mul_le_mul_left _ hprod_pos
      _ = ∏ i : Fin n, f i := hsplit
  exact lt_of_lt_of_le hi₀ hle

private lemma prod_gl_split (q d : ℕ) (hd : 1 ≤ d) :
    (∏ i : Fin d, (q ^ d - q ^ (i : ℕ))) =
      (q ^ d - 1) * ∏ i : Fin (d - 1), (q ^ d - q ^ (i.1 + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, Fin.prod_univ_succ]
  simp

private lemma gl_eq_gammaL1_arith (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    d * (q ^ d - 1) = (∏ i : Fin d, (q ^ d - q ^ (i : ℕ))) ↔ q = 2 ∧ d = 2 := by
  rw [prod_gl_split q d (by omega)]
  have hqd_pos : 0 < q ^ d - 1 := by
    have : 1 < q ^ d := one_lt_pow₀ (by omega) (by omega)
    omega
  have hcancel :
      d * (q ^ d - 1) = (q ^ d - 1) * ∏ i : Fin (d - 1), (q ^ d - q ^ (i.1 + 1)) ↔
        d = ∏ i : Fin (d - 1), (q ^ d - q ^ (i.1 + 1)) := by
    rw [mul_comm (q ^ d - 1)]
    exact mul_left_inj' (Nat.ne_of_gt hqd_pos)
  rw [hcancel]
  constructor
  · intro heq
    by_contra hne
    have hlt : d < ∏ i : Fin (d - 1), (q ^ d - q ^ (i.1 + 1)) := by
      apply prod_gt_of_factor_gt
      · intro i
        have hlt_pow : q ^ (i.1 + 1) < q ^ d :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [zero_add, pow_one]
        by_cases hd2 : d = 2
        · subst hd2
          have hq3 : 3 ≤ q := by omega
          have hqsq : 2 + q < q ^ 2 := by nlinarith
          omega
        · have hd3 : 3 ≤ d := by omega
          have h2d : d + 2 < 2 ^ d := two_pow_gt_add_two d hd3
          have hqpow : 2 ^ (d - 1) ≤ q ^ (d - 1) := Nat.pow_le_pow_left hq (d - 1)
          have hstep : 2 ^ d - 2 ≤ q ^ d - q := by
            have hq_decomp : q ^ d = q * q ^ (d - 1) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
            have h2_decomp : 2 ^ d = 2 * 2 ^ (d - 1) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
            have hsub : 2 * (2 ^ (d - 1) - 1) ≤ q * (q ^ (d - 1) - 1) :=
              Nat.mul_le_mul hq (Nat.sub_le_sub_right hqpow 1)
            have h1 : 2 ^ d - 2 = 2 * (2 ^ (d - 1) - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← h2_decomp]
            have h2 : q ^ d - q = q * (q ^ (d - 1) - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← hq_decomp]
            omega
          omega
    omega
  · rintro ⟨rfl, rfl⟩
    decide

private lemma isSolvable_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    Group.IsSolvable G :=
  Group.isSolvable_of_comm (IsCyclic.commGroup (α := G)).mul_comm

end OMA.S_mo_335496

open OMA.S_mo_335496 in
theorem OMA.solution : type_of% @OMA.S_mo_335496.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) No linear subgroup acts transitively on all of a nontrivial vector space V.
    intro F V _ _ _ _ G htrans
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨g, _, hg⟩ := htrans 0 v
    rw [map_zero] at hg
    exact hv hg.symm
  · -- (1b) For a = 1, SL(1, K) is trivial (Subsingleton).
    intro K _
    refine ⟨fun A B => ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    have hA := A.prop
    have hB := B.prop
    simp only [Matrix.det_unique, Fin.default_eq_zero] at hA hB
    exact hA.trans hB.symm
  · -- (1c) Exact cardinality formulas and properness criterion for ΓL(1, K/F).
    intro F K _ _ _ _
    have : Finite F := Finite.of_injective _ (algebraMap F K).injective
    have := Fintype.ofFinite F
    have := Fintype.ofFinite K
    have : Module.Finite F K := Module.Finite.of_finite
    refine ⟨natCard_linearEquiv F K, natCard_gammaL1 F K, ?_⟩
    intro hd
    have hq2 : 2 ≤ Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hcardK : Nat.card K = Nat.card F ^ Module.finrank F K := by
      let b := Module.finBasis F K
      rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
    have htop_iff : gammaL1 F K = ⊤ ↔ Nat.card (gammaL1 F K) = Nat.card (K ≃ₗ[F] K) := by
      have : Finite (K ≃ₗ[F] K) := Finite.of_equiv (Fin (Module.finrank F K) → Fin (Module.finrank F K) → F)
        ((LinearMap.toMatrixAlgEquiv (Module.finBasis F K)).toEquiv.symm.trans
          (Equiv.refl _)) |>.of_injective (fun g : K ≃ₗ[F] K => (g : K →ₗ[F] K))
            (fun _ _ h => LinearEquiv.ext (LinearMap.congr_fun h))
      constructor
      · intro h
        rw [h, Nat.card_congr Subgroup.topEquiv.toEquiv]
      · intro h
        exact Subgroup.eq_top_of_card_eq _ h
    rw [htop_iff, natCard_gammaL1 F K, natCard_linearEquiv F K, hcardK]
    exact gl_eq_gammaL1_arith (Nat.card F) (Module.finrank F K) hq2 hd
  · -- (2a) Structure of ΓL(1, K/F) for any field extension K / F.
    intro F K _ _ _
    refine ⟨gammaL1Hom_injective F K, ?_, ?_, ?_⟩
    · intro x y hx hy
      let u : Kˣ := Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx))
      refine ⟨gammaL1Hom F K (SemidirectProduct.inl u), ⟨SemidirectProduct.inl u, rfl⟩, ?_⟩
      change (u : K) * (1 : K ≃ₐ[F] K) x = y
      simp [u, mul_assoc, inv_mul_cancel₀ hx]
    · intro x y hx hy
      let u : Kˣ := Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx))
      refine ⟨u, ?_, ?_⟩
      · change (u : K) * (1 : K ≃ₐ[F] K) x = y
        simp [u, mul_assoc, inv_mul_cancel₀ hx]
      · intro v hv
        change (v : K) * (1 : K ≃ₐ[F] K) x = y at hv
        simp only [AlgEquiv.one_apply] at hv
        ext
        simp only [u, Units.val_mk0]
        rw [← hv, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    · intro g
      constructor
      · rintro ⟨⟨p, rfl⟩, hg1⟩
        have hpleft : (p.left : K) = 1 := by
          simpa [gammaL1Hom] using hg1
        have hpu : p.left = 1 := Units.ext hpleft
        refine ⟨p.right, ?_⟩
        congr 1
        exact SemidirectProduct.ext hpu rfl
      · rintro ⟨σ, rfl⟩
        refine ⟨⟨SemidirectProduct.inr σ, rfl⟩, ?_⟩
        simp [gammaL1Hom]
  · -- (2b) For finite K / F, Kˣ and Gal(K/F) are cyclic and ΓL(1, K/F) is solvable.
    intro F K _ _ _ _
    have : Finite F := Finite.of_injective _ (algebraMap F K).injective
    have := Fintype.ofFinite F
    have := Fintype.ofFinite K
    refine ⟨inferInstance, inferInstance, ?_⟩
    have : Group.IsSolvable (K ≃ₐ[F] K) := isSolvable_of_isCyclic
    have : Group.IsSolvable (Kˣ ⋊[unitsAutAction F K] (K ≃ₐ[F] K)) := by
      refine Group.isSolvable_of_ker_le_range
        (SemidirectProduct.inl (N := Kˣ) (G := K ≃ₐ[F] K) (φ := unitsAutAction F K))
        SemidirectProduct.rightHom ?_
      intro p hp
      rw [MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right] at hp
      exact ⟨p.left, SemidirectProduct.ext rfl hp.symm⟩
    exact Group.isSolvable_of_surjective (gammaL1Hom F K).rangeRestrict_surjective
  · -- (3a) Restriction of scalars GL_E(V) ↪ GL_F(V).
    intro F E V _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g h hgh
      ext v
      exact LinearEquiv.congr_fun hgh v
    · intro G
      constructor
      · intro hG u v hu hv
        obtain ⟨g, hg, hgu⟩ := hG u v hu hv
        exact ⟨restrictScalarsGL F E V g, ⟨g, hg, rfl⟩, hgu⟩
      · intro hG u v hu hv
        obtain ⟨_, ⟨g, hg, rfl⟩, hgu⟩ := hG u v hu hv
        exact ⟨g, hg, hgu⟩
    · intro H
      constructor
      · intro hH h hh e v
        obtain ⟨g, rfl⟩ := hH hh
        exact g.map_smul e v
      · intro hcomm h hh
        refine ⟨{
          toFun := h
          invFun := h.symm
          left_inv := h.left_inv
          right_inv := h.right_inv
          map_add' := h.map_add
          map_smul' := fun e v => hcomm h hh e v }, ?_⟩
        ext v
        rfl
  · -- (3b) Finite field tower F ≤ E ≤ K.
    intro F E K _ _ _ _ _ _ _ _
    have : Finite E := Finite.of_injective _ (algebraMap E K).injective
    have : Finite F := Finite.of_injective _ (algebraMap F K).injective
    have : Module.Finite F E := Module.Finite.of_finite
    have : Module.Finite E K := Module.Finite.of_finite
    constructor
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨p.left, p.right.restrictScalars F⟩, ?_⟩
      ext x
      rfl
    · rw [natCard_gammaL1 F K, natCard_gammaL1 E K, ← mul_assoc,
        Module.finrank_mul_finrank F E K]

