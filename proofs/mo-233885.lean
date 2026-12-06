import OMAStatements.S_mo_233885

namespace OMA.P_mo_233885

open NumberField IsDedekindDomain

section FieldSetup

noncomputable abbrev MyF : Type := (Polynomial.X ^ 2 - 2 : Polynomial ℚ).SplittingField

instance : NumberField MyF := {}

lemma X_sq_sub_two_natDegree : (Polynomial.X ^ 2 - 2 : Polynomial ℚ).natDegree = 2 := by
  rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.natDegree_X_pow_sub_C]

lemma myF_splits :
    (Polynomial.map (algebraMap ℚ MyF) (Polynomial.X ^ 2 - 2 : Polynomial ℚ)).Splits :=
  Polynomial.SplittingField.splits _

lemma exists_sqrt_two_in_myF : ∃ s : MyF, s ^ 2 = 2 := by
  have hdeg : (Polynomial.map (algebraMap ℚ MyF) (Polynomial.X ^ 2 - 2 : Polynomial ℚ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map, X_sq_sub_two_natDegree]
  have hcard : (Polynomial.map (algebraMap ℚ MyF) (Polynomial.X ^ 2 - 2 : Polynomial ℚ)).roots.card = 2 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots myF_splits, hdeg]
  have hne : (Polynomial.map (algebraMap ℚ MyF) (Polynomial.X ^ 2 - 2 : Polynomial ℚ)).roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hne
  have hne0 : Polynomial.map (algebraMap ℚ MyF) (Polynomial.X ^ 2 - 2 : Polynomial ℚ) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  rw [Polynomial.mem_roots hne0] at hs
  refine ⟨s, ?_⟩
  simpa [sub_eq_zero, map_ofNat] using hs

noncomputable def sF : MyF := Classical.choose exists_sqrt_two_in_myF

lemma sF_sq : sF ^ 2 = 2 := Classical.choose_spec exists_sqrt_two_in_myF

lemma real_splits :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.X ^ 2 - 2 : Polynomial ℚ)).Splits := by
  have hfact : Polynomial.map (algebraMap ℚ ℝ) (Polynomial.X ^ 2 - 2 : Polynomial ℚ) =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) * (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := by norm_num
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
    calc Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)
        = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 2 ^ 2) := by rw [hsq]
      _ = (Polynomial.X - Polynomial.C (Real.sqrt 2)) * (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
          rw [Polynomial.C_pow, Polynomial.C_neg]; ring
  rw [hfact]
  exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)

noncomputable def sigmaReal : MyF →ₐ[ℚ] ℝ :=
  Polynomial.SplittingField.lift (Polynomial.X ^ 2 - 2 : Polynomial ℚ) real_splits

lemma sigmaReal_sF_sq : sigmaReal sF ^ 2 = 2 := by
  have := congrArg sigmaReal sF_sq
  simpa [map_pow, map_ofNat] using this

lemma sF_not_rat : ∀ q : ℚ, algebraMap ℚ MyF q ≠ sF := by
  intro q hq
  have h := congrArg sigmaReal hq
  rw [AlgHom.commutes] at h
  change (q : ℝ) = sigmaReal sF at h
  have hq2 : (q : ℝ) ^ 2 = 2 := by rw [h]; exact sigmaReal_sF_sq
  have hsqrt : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hq2]
  rcases abs_cases (q : ℝ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · exact irrational_sqrt_two ⟨q, by linarith⟩
  · exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩

lemma sF_isIntegral : IsIntegral ℤ sF := by
  refine ⟨Polynomial.X ^ 2 - 2, Polynomial.monic_X_pow_sub_C 2 (by norm_num), ?_⟩
  simp [sF_sq]

noncomputable def sO : 𝓞 MyF := ⟨sF, sF_isIntegral⟩
noncomputable def uO : 𝓞 MyF := 3 + 2 * sO
noncomputable def uInvO : 𝓞 MyF := 3 - 2 * sO

lemma uO_mul_uInvO : uO * uInvO = 1 := by
  apply Subtype.ext
  have hs : (sO : MyF) ^ 2 = 2 := sF_sq
  calc ((uO * uInvO : 𝓞 MyF) : MyF)
      = (3 + 2 * (sO : MyF)) * (3 - 2 * (sO : MyF)) := by
        dsimp [uO, uInvO]; push_cast; rfl
    _ = 9 - 4 * (sO : MyF) ^ 2 := by ring
    _ = 9 - 4 * 2 := by rw [hs]
    _ = (1 : MyF) := by norm_num

noncomputable def uUnitO : (𝓞 MyF)ˣ where
  val := uO
  inv := uInvO
  val_inv := uO_mul_uInvO
  inv_val := by rw [mul_comm]; exact uO_mul_uInvO

noncomputable def u0O : (𝓞 MyF)ˣ := uUnitO ^ 4
noncomputable def u0F : MyF := (u0O : 𝓞 MyF)
noncomputable def uF : MyF := (uO : 𝓞 MyF)

lemma u0F_eq : u0F = (uF ^ 2) ^ 2 := by
  dsimp [u0F, u0O, uUnitO, uF]
  push_cast
  ring

lemma u0F_ne_zero : u0F ≠ 0 := by
  have hu : (u0O : 𝓞 MyF) ≠ 0 := Units.ne_zero u0O
  exact fun h => hu (Subtype.ext h)

lemma u0F_pow_ne_one {D : ℕ} (hD : 0 < D) : u0F ^ D ≠ 1 := by
  intro h
  have hs := congrArg sigmaReal h
  rw [map_pow, map_one] at hs
  have hu : sigmaReal uF = 3 + 2 * sigmaReal sF := by
    have huf : uF = 3 + 2 * sF := by
      dsimp [uF, uO, sO]
      push_cast
      rfl
    rw [huf]
    simp [map_add, map_mul, map_ofNat]
  have hpos : 0 < sigmaReal uF := by
    have h4 : (2 * sigmaReal sF) ^ 2 = 8 := by
      calc (2 * sigmaReal sF) ^ 2 = 4 * sigmaReal sF ^ 2 := by ring
        _ = 4 * 2 := by rw [sigmaReal_sF_sq]
        _ = 8 := by norm_num
    have hlt : -(3 : ℝ) < 2 * sigmaReal sF := by nlinarith
    linarith
  have hne1 : sigmaReal uF ≠ 1 := by
    intro h1
    have hs1 : sigmaReal sF = -1 := by linarith
    have := sigmaReal_sF_sq
    rw [hs1] at this
    norm_num at this
  have hpow : sigmaReal uF ^ (4 * D) = 1 := by
    rw [← hs, u0F_eq, map_pow, map_pow]
    ring
  have h4D : 0 < 4 * D := by omega
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hlt1 : sigmaReal uF ^ (4 * D) < 1 := pow_lt_one₀ hpos.le hlt h4D.ne'
    linarith
  · have hgt1 : 1 < sigmaReal uF ^ (4 * D) := one_lt_pow₀ hgt h4D.ne'
    linarith

lemma myF_eq_rat_add_rat_mul_sF (x : MyF) :
    ∃ p q : ℚ, x = algebraMap ℚ MyF p + algebraMap ℚ MyF q * sF := by
  have htop : Algebra.adjoin ℚ ({sF} : Set MyF) = ⊤ := by
    have hsub : (Polynomial.X ^ 2 - 2 : Polynomial ℚ).rootSet MyF ⊆ ({sF, -sF} : Set MyF) := by
      intro r hr
      rw [Polynomial.mem_rootSet] at hr
      have hr2 : r ^ 2 = 2 := by
        simpa [Polynomial.aeval_sub, Polynomial.aeval_X_pow, sub_eq_zero, map_ofNat] using hr.2
      have hfac : (r - sF) * (r + sF) = 0 := by
        calc (r - sF) * (r + sF) = r ^ 2 - sF ^ 2 := by ring
          _ = 2 - 2 := by rw [hr2, sF_sq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hadj : Algebra.adjoin ℚ ((Polynomial.X ^ 2 - 2 : Polynomial ℚ).rootSet MyF) ≤
        Algebra.adjoin ℚ ({sF} : Set MyF) := by
      refine Algebra.adjoin_le fun r hr => ?_
      rcases hsub hr with rfl | rfl
      · exact Algebra.subset_adjoin rfl
      · exact Subalgebra.neg_mem _ (Algebra.subset_adjoin rfl)
    have hsplit := Polynomial.SplittingField.adjoin_rootSet (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
    change Algebra.adjoin ℚ ((Polynomial.X ^ 2 - 2 : Polynomial ℚ).rootSet MyF) = ⊤ at hsplit
    rw [hsplit] at hadj
    exact top_le_iff.mp hadj
  have hx : x ∈ Algebra.adjoin ℚ ({sF} : Set MyF) := htop ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, rfl⟩ := hx
  have hmain : ∀ Q : Polynomial ℚ, ∃ p q : ℚ,
      Polynomial.aeval sF Q = algebraMap ℚ MyF p + algebraMap ℚ MyF q * sF := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add P1 P2 hP1 hP2 =>
      obtain ⟨p1, q1, hp1⟩ := hP1
      obtain ⟨p2, q2, hp2⟩ := hP2
      refine ⟨p1 + p2, q1 + q2, ?_⟩
      rw [map_add, hp1, hp2]
      simp only [map_add]
      ring
    | monomial n c =>
      induction n with
      | zero =>
        refine ⟨c, 0, ?_⟩
        simp
      | succ k ih =>
        obtain ⟨p, q, hpq⟩ := ih
        refine ⟨2 * q, p, ?_⟩
        have heq : Polynomial.aeval sF (Polynomial.monomial (k + 1) c) =
            Polynomial.aeval sF (Polynomial.monomial k c) * sF := by
          simp [Polynomial.aeval_monomial, pow_succ, mul_assoc]
        rw [heq, hpq]
        calc (algebraMap ℚ MyF p + algebraMap ℚ MyF q * sF) * sF
            = algebraMap ℚ MyF p * sF + algebraMap ℚ MyF q * sF ^ 2 := by ring
          _ = algebraMap ℚ MyF p * sF + algebraMap ℚ MyF q * 2 := by rw [sF_sq]
          _ = algebraMap ℚ MyF (2 * q) + algebraMap ℚ MyF p * sF := by
              simp [map_mul, map_ofNat]; ring
  exact hmain P

end FieldSetup

section InfiniteComponent

noncomputable def u0Inf : (InfiniteAdeleRing MyF)ˣ :=
  Units.map (algebraMap MyF (InfiniteAdeleRing MyF)).toMonoidHom
    (Units.mk0 u0F u0F_ne_zero)

lemma u0Inf_mem_connectedComponentOfOne :
    u0Inf ∈ Subgroup.connectedComponentOfOne (InfiniteAdeleRing MyF)ˣ := by
  classical
  let S : (w : InfinitePlace MyF) → Set (w.Completion)ˣ := fun w =>
    if hw : w.IsReal then
      Set.range (fun t : {t : ℝ // 0 < t} =>
        Units.mk0 ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm t.1)
          (by simp [t.2.ne']))
    else
      Set.range (fun z : {z : ℂ // z ≠ 0} =>
        Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (w.isReal_or_isComplex.resolve_left hw)).symm z.1)
          (by simp [z.2]))
  have hS_conn : ∀ w, IsPreconnected (S w) := by
    intro w
    dsimp [S]
    split_ifs with hw
    · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hiso : Isometry (e : w.Completion → ℝ) :=
        InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw
      have hcont_symm : Continuous e.symm :=
        Isometry.continuous (fun x y => by
          rw [← hiso.edist_eq, e.apply_symm_apply, e.apply_symm_apply])
      let φ : {t : ℝ // 0 < t} → (w.Completion)ˣ := fun t =>
        Units.mk0 (e.symm t.1) (by simp [ne_of_gt t.2])
      have hφ_cont : Continuous φ := by
        rw [Units.continuous_iff]
        refine ⟨hcont_symm.comp continuous_subtype_val, ?_⟩
        convert hcont_symm.comp (Continuous.inv₀ continuous_subtype_val
          (fun t : {t : ℝ // 0 < t} => ne_of_gt t.2)) using 1
        funext t
        simp [φ, map_inv₀]
      have : ConnectedSpace {t : ℝ // 0 < t} := Subtype.connectedSpace isConnected_Ioi
      rw [← Set.image_univ]
      exact isPreconnected_univ.image φ hφ_cont.continuousOn
    · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (w.isReal_or_isComplex.resolve_left hw)
      have hiso : Isometry (e : w.Completion → ℂ) :=
        InfinitePlace.Completion.isometry_extensionEmbedding w
      have hcont_symm : Continuous e.symm :=
        Isometry.continuous (fun x y => by
          rw [← hiso.edist_eq, e.apply_symm_apply, e.apply_symm_apply])
      let φ : {z : ℂ // z ≠ 0} → (w.Completion)ˣ := fun z =>
        Units.mk0 (e.symm z.1) (by simp [z.2])
      have hφ_cont : Continuous φ := by
        rw [Units.continuous_iff]
        refine ⟨hcont_symm.comp continuous_subtype_val, ?_⟩
        convert hcont_symm.comp (Continuous.inv₀ continuous_subtype_val
          (fun z : {z : ℂ // z ≠ 0} => z.2)) using 1
        funext z
        simp [φ, map_inv₀]
      have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
        rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
        exact_mod_cast (by norm_num : (1 : ℕ) < 2)
      have hcplx : IsConnected ({(0 : ℂ)}ᶜ) :=
        (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected
      have : ConnectedSpace {z : ℂ // z ≠ 0} := Subtype.connectedSpace hcplx
      rw [← Set.image_univ]
      exact isPreconnected_univ.image φ hφ_cont.continuousOn
  let mkInf : (∀ w : InfinitePlace MyF, (w.Completion)ˣ) → (InfiniteAdeleRing MyF)ˣ := fun a =>
    ⟨fun w => (a w : w.Completion),
     fun w => (((a w)⁻¹ : (w.Completion)ˣ) : w.Completion),
     funext fun w => Units.mul_inv (a w),
     funext fun w => Units.inv_mul (a w)⟩
  have hmkInf_cont : Continuous mkInf := by
    rw [Units.continuous_iff]
    refine ⟨continuous_pi fun w => Units.continuous_val.comp (continuous_apply w), ?_⟩
    exact continuous_pi fun w => (Units.continuous_val.comp continuous_inv).comp (continuous_apply w)
  have hpi_conn : IsPreconnected (mkInf '' (Set.univ.pi S)) :=
    (isPreconnected_univ_pi hS_conn).image mkInf hmkInf_cont.continuousOn
  have h1_mem : (1 : (InfiniteAdeleRing MyF)ˣ) ∈ mkInf '' (Set.univ.pi S) := by
    refine ⟨1, fun w _ => ?_, Units.ext rfl⟩
    dsimp [S]
    split_ifs with hw
    · refine ⟨⟨1, by norm_num⟩, ?_⟩
      ext; simp
    · refine ⟨⟨1, by norm_num⟩, ?_⟩
      ext; simp
  have hu_mem : u0Inf ∈ mkInf '' (Set.univ.pi S) := by
    refine ⟨MulEquiv.piUnits u0Inf, fun w _ => ?_, Units.ext rfl⟩
    dsimp [S]
    split_ifs with hw
    · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      let y : ℝ := e (algebraMap MyF w.Completion (uF ^ 2))
      have hy0 : y ≠ 0 := by
        intro h0
        have h1 : algebraMap MyF w.Completion (uF ^ 2) = 0 :=
          e.injective (by simpa [y] using h0)
        have huf2 : uF ^ 2 = 0 :=
          (RingHom.injective (algebraMap MyF w.Completion)).eq_iff.mp (h1.trans (map_zero _).symm)
        have h0' : u0F = 0 := by rw [u0F_eq, huf2]; ring
        exact u0F_ne_zero h0'
      refine ⟨⟨y ^ 2, sq_pos_of_ne_zero hy0⟩, ?_⟩
      apply Units.ext
      change e.symm (y ^ 2) = algebraMap MyF w.Completion u0F
      rw [u0F_eq, map_pow]
      have hy' : e.symm y = algebraMap MyF w.Completion (uF ^ 2) := e.symm_apply_apply _
      rw [map_pow, hy']
    · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (w.isReal_or_isComplex.resolve_left hw)
      let z : ℂ := e (algebraMap MyF w.Completion u0F)
      have hz0 : z ≠ 0 := by
        intro h0
        have h1 : algebraMap MyF w.Completion u0F = 0 :=
          e.injective (by simpa [z] using h0)
        have h0' : u0F = 0 :=
          (RingHom.injective (algebraMap MyF w.Completion)).eq_iff.mp (h1.trans (map_zero _).symm)
        exact u0F_ne_zero h0'
      refine ⟨⟨z, hz0⟩, ?_⟩
      apply Units.ext
      change e.symm z = algebraMap MyF w.Completion u0F
      exact e.symm_apply_apply _
  exact hpi_conn.subset_connectedComponent h1_mem hu_mem

end InfiniteComponent

section PrimeThree

lemma three_not_isUnit_O : ¬ IsUnit (3 : 𝓞 MyF) := by
  rintro ⟨u, hu⟩
  have h1 : (3 : MyF) * ((u⁻¹ : (𝓞 MyF)ˣ) : MyF) = 1 := by
    have hmul : ((u : 𝓞 MyF) : MyF) * ((u⁻¹ : (𝓞 MyF)ˣ) : MyF) = 1 := by
      exact_mod_cast Units.mul_inv u
    have h3 : ((u : 𝓞 MyF) : MyF) = 3 := by
      rw [hu]; rfl
    rwa [h3] at hmul
  have hrat : algebraMap ℚ MyF (1 / 3 : ℚ) = (((u⁻¹ : (𝓞 MyF)ˣ) : 𝓞 MyF) : MyF) := by
    rw [map_div₀, map_one, map_ofNat]
    refine (eq_div_of_mul_eq (by norm_num) ?_).symm
    simpa [mul_comm] using h1
  have hint : IsIntegral ℤ (1 / 3 : ℚ) := by
    have hO : IsIntegral ℤ (((u⁻¹ : (𝓞 MyF)ˣ) : 𝓞 MyF) : MyF) := (u⁻¹ : (𝓞 MyF)ˣ).1.2
    have hO' : IsIntegral ℤ (algebraMap ℚ MyF (1 / 3 : ℚ)) := by rwa [hrat]
    exact (isIntegral_algebraMap_iff (algebraMap ℚ MyF).injective).mp hO'
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hq : (n : ℚ) * 3 = 1 := by
    have := congrArg (· * (3 : ℚ)) hn
    simpa [one_div] using this
  have hz : n * 3 = 1 := by exact_mod_cast hq
  omega

lemma exists_prime_over_three : ∃ v : HeightOneSpectrum (𝓞 MyF), (3 : 𝓞 MyF) ∈ v.asIdeal := by
  have hne_top : Ideal.span ({(3 : 𝓞 MyF)} : Set (𝓞 MyF)) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    exact three_not_isUnit_O ⟨⟨3, y, hy.symm, by rw [mul_comm]; exact hy.symm⟩, rfl⟩
  obtain ⟨M, hM, h3M⟩ := Ideal.exists_le_maximal _ hne_top
  have h3_in : (3 : 𝓞 MyF) ∈ M := h3M (Ideal.subset_span rfl)
  have hne_bot : M ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h3_in
    have : (3 : MyF) = 0 := congrArg Subtype.val h3_in
    norm_num at this
  exact ⟨⟨M, hM.isPrime, hne_bot⟩, h3_in⟩

lemma two_mul_O_eq_int_add_int_mul_sO (z : 𝓞 MyF) :
    ∃ a b : ℤ, 2 * z = (a : 𝓞 MyF) + (b : 𝓞 MyF) * sO := by
  obtain ⟨p, q, hpq⟩ := myF_eq_rat_add_rat_mul_sF (z : MyF)
  have hz_int : IsIntegral ℤ (z : MyF) := z.2
  have hmp : minpoly ℚ (z : MyF) = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ (z : MyF)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int
  by_cases hq : q = 0
  · subst hq
    simp only [map_zero, zero_mul, add_zero] at hpq
    have hp_int : IsIntegral ℤ p := by
      have hO' : IsIntegral ℤ (algebraMap ℚ MyF p) := by simpa [hpq] using hz_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ MyF).injective).mp hO'
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
    refine ⟨2 * n, 0, Subtype.ext ?_⟩
    change (2 : MyF) * (z : MyF) = (2 * n : ℤ) + (0 : ℤ) * sF
    rw [hpq, ← hn]
    simp [map_intCast]
  · let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 * p) * Polynomial.X +
      Polynomial.C (p ^ 2 - 2 * q ^ 2)
    have hroot : Polynomial.aeval (z : MyF) P = 0 := by
      have h1 : (z : MyF) - algebraMap ℚ MyF p = algebraMap ℚ MyF q * sF := by
        rw [hpq]; ring
      have h2 : ((z : MyF) - algebraMap ℚ MyF p) ^ 2 = algebraMap ℚ MyF (2 * q ^ 2) := by
        rw [h1, mul_pow, sF_sq]
        simp only [map_mul, map_pow, map_ofNat]
        ring
      dsimp [P]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
        Polynomial.aeval_C]
      simp only [map_mul, map_pow, map_ofNat] at h2
      linear_combination h2
    have hdeg_ge : 2 ≤ (minpoly ℚ (z : MyF)).natDegree := by
      by_contra hlt
      have hpos : 0 < (minpoly ℚ (z : MyF)).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (z : MyF))
      have hdeg1 : (minpoly ℚ (z : MyF)).natDegree = 1 := by omega
      have hmon : (minpoly ℚ (z : MyF)).Monic :=
        minpoly.monic (Algebra.IsIntegral.isIntegral (z : MyF))
      set c0 := (minpoly ℚ (z : MyF)).coeff 0
      have hlin : minpoly ℚ (z : MyF) = Polynomial.X + Polynomial.C c0 := by
        have hle := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
        have hc1 : (minpoly ℚ (z : MyF)).coeff 1 = 1 := by
          rw [← hdeg1]; exact hmon.leadingCoeff
        rw [hc1, map_one, one_mul] at hle
        exact hle
      have hae := minpoly.aeval ℚ (z : MyF)
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hae
      have hz_rat : (z : MyF) = algebraMap ℚ MyF (-c0) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left hae
      have hdiff : sF * algebraMap ℚ MyF q = algebraMap ℚ MyF (-c0 - p) := by
        rw [map_sub, ← hz_rat, hpq]; ring
      have hs_rat : sF = algebraMap ℚ MyF ((-c0 - p) / q) := by
        have hq0 : algebraMap ℚ MyF q ≠ 0 := (map_ne_zero (algebraMap ℚ MyF)).mpr hq
        rw [map_div₀]
        exact eq_div_of_mul_eq hq0 hdiff
      exact sF_not_rat _ hs_rat.symm
    have hP_mon : P.Monic := by
      dsimp [P]
      have hd1 : (Polynomial.C (2 * p) * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
      have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * p) * Polynomial.X).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left (hd1.trans_lt (by norm_num))
      refine h1.add_of_left ?_
      have hd : (Polynomial.X ^ 2 - Polynomial.C (2 * p) * Polynomial.X).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow 2
        · exact hd1.trans_lt (by norm_num)
      rw [hd]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]
      compute_degree!
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ (z : MyF) hroot
    have hmp_mon : (minpoly ℚ (z : MyF)).Monic :=
      minpoly.monic (Algebra.IsIntegral.isIntegral (z : MyF))
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hP_mon.ne_zero hQ
    have hdeg_sum : P.natDegree = (minpoly ℚ (z : MyF)).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hmp_mon.ne_zero hQ0]
    have hQ_deg : Q.natDegree = 0 := by omega
    have hQ_mon : Q.Monic := by
      have hlc : (minpoly ℚ (z : MyF)).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
        rw [← Polynomial.leadingCoeff_mul, ← hQ]
      rw [hmp_mon.leadingCoeff, hP_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQ_deg
    have hmp_eq : minpoly ℚ (z : MyF) = P := by
      rw [hQ, hQ1, mul_one]
    have h2p_int : ∃ a : ℤ, (a : ℚ) = 2 * p := by
      have := congrArg (fun f : Polynomial ℚ => f.coeff 1) (hmp_eq.symm.trans hmp)
      simp only [P, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
      norm_num at this
      refine ⟨-((minpoly ℤ (z : MyF)).coeff 1), ?_⟩
      push_cast
      linarith
    have hnorm_int : ∃ c : ℤ, (c : ℚ) = p ^ 2 - 2 * q ^ 2 := by
      have := congrArg (fun f : Polynomial ℚ => f.coeff 0) (hmp_eq.symm.trans hmp)
      simp only [P, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
      norm_num at this
      refine ⟨(minpoly ℤ (z : MyF)).coeff 0, ?_⟩
      exact_mod_cast this.symm
    obtain ⟨a, ha⟩ := h2p_int
    obtain ⟨c, hc⟩ := hnorm_int
    have h2q2 : 2 * (2 * q) ^ 2 = (a : ℚ) ^ 2 - 4 * (c : ℚ) := by
      rw [ha, hc]; ring
    have h2q_int : ∃ b : ℤ, (b : ℚ) = 2 * q := by
      let r := 2 * q
      have hr : 2 * r ^ 2 = (a ^ 2 - 4 * c : ℤ) := by push_cast; exact h2q2
      have hnum : 2 * (r.num : ℤ) ^ 2 = (a ^ 2 - 4 * c) * (r.den : ℤ) ^ 2 := by
        have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hreq : (r.num : ℚ) / r.den = r := Rat.num_div_den r
        have hq : 2 * ((r.num : ℚ) / r.den) ^ 2 = ((a ^ 2 - 4 * c : ℤ) : ℚ) := by
          rw [hreq]; exact hr
        field_simp at hq
        rw [mul_comm (a ^ 2 - 4 * c)]
        exact_mod_cast hq
      have hd_dvd : (r.den : ℤ) ^ 2 ∣ 2 * (r.num : ℤ) ^ 2 :=
        ⟨a ^ 2 - 4 * c, by linarith⟩
      have hcop : IsCoprime (r.den : ℤ) (r.num : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
      have hd_dvd2 : (r.den : ℤ) ^ 2 ∣ 2 :=
        (hcop.pow_left (m := 2)).pow_right.dvd_of_dvd_mul_right hd_dvd
      have hden_le : r.den ^ 2 ≤ 2 := by
        have hle : ((r.den : ℤ) ^ 2) ≤ 2 := Int.le_of_dvd (by norm_num) hd_dvd2
        exact_mod_cast hle
      have hden_pos : 0 < r.den := r.pos
      have hden1 : r.den = 1 := by nlinarith
      refine ⟨r.num, ?_⟩
      have hreq : (r.num : ℚ) / r.den = r := Rat.num_div_den r
      rw [hden1] at hreq
      simpa using hreq
    obtain ⟨b, hb⟩ := h2q_int
    refine ⟨a, b, Subtype.ext ?_⟩
    change (2 : MyF) * (z : MyF) = (a : ℤ) + (b : ℤ) * sF
    rw [hpq]
    have ha' : algebraMap ℚ MyF (a : ℚ) = algebraMap ℚ MyF (2 * p) := by rw [ha]
    have hb' : algebraMap ℚ MyF (b : ℚ) = algebraMap ℚ MyF (2 * q) := by rw [hb]
    simp only [map_intCast] at ha' hb' ⊢
    calc (2 : MyF) * (algebraMap ℚ MyF p + algebraMap ℚ MyF q * sF)
        = algebraMap ℚ MyF (2 * p) + algebraMap ℚ MyF (2 * q) * sF := by
          simp only [map_mul, map_ofNat]; ring
      _ = (a : MyF) + (b : MyF) * sF := by rw [← ha', ← hb']

lemma prime_three_unique (w : HeightOneSpectrum (𝓞 MyF)) (hw : (3 : 𝓞 MyF) ∈ w.asIdeal) :
    w.asIdeal = Ideal.span {(3 : 𝓞 MyF)} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
  intro z hz
  obtain ⟨a, b, hab⟩ := two_mul_O_eq_int_add_int_mul_sO z
  let ra : ℤ := a % 3
  let rb : ℤ := b % 3
  let qa : ℤ := a / 3
  let qb : ℤ := b / 3
  have ha_eq : a = 3 * qa + ra := by dsimp [qa, ra]; omega
  have hb_eq : b = 3 * qb + rb := by dsimp [qb, rb]; omega
  have hra_cases : ra = 0 ∨ ra = 1 ∨ ra = 2 := by dsimp [ra]; omega
  have hrb_cases : rb = 0 ∨ rb = 1 ∨ rb = 2 := by dsimp [rb]; omega
  let rem : 𝓞 MyF := (ra : 𝓞 MyF) + (rb : 𝓞 MyF) * sO
  have hrem_in : rem ∈ w.asIdeal := by
    have h2z : 2 * z ∈ w.asIdeal := w.asIdeal.mul_mem_left 2 hz
    have h3t : (3 : 𝓞 MyF) * ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO) ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ hw
    have heq : rem = 2 * z - 3 * ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO) := by
      dsimp [rem]
      rw [hab, ha_eq, hb_eq]
      push_cast
      ring
    rw [heq]
    exact w.asIdeal.sub_mem h2z h3t
  have hnorm_in : ((ra ^ 2 - 2 * rb ^ 2 : ℤ) : 𝓞 MyF) ∈ w.asIdeal := by
    have hmul : rem * ((ra : 𝓞 MyF) - (rb : 𝓞 MyF) * sO) ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ hrem_in
    have heq : rem * ((ra : 𝓞 MyF) - (rb : 𝓞 MyF) * sO) = ((ra ^ 2 - 2 * rb ^ 2 : ℤ) : 𝓞 MyF) := by
      apply Subtype.ext
      have hs : (sO : MyF) ^ 2 = 2 := sF_sq
      dsimp [rem]
      push_cast
      calc (((ra : MyF) + (rb : MyF) * (sO : MyF)) * ((ra : MyF) - (rb : MyF) * (sO : MyF)))
          = (ra : MyF) ^ 2 - (rb : MyF) ^ 2 * (sO : MyF) ^ 2 := by ring
        _ = (ra : MyF) ^ 2 - (rb : MyF) ^ 2 * 2 := by rw [hs]
        _ = (ra : MyF) ^ 2 - 2 * (rb : MyF) ^ 2 := by ring
    rwa [heq] at hmul
  have hdvd3 : (3 : ℤ) ∣ ra ^ 2 - 2 * rb ^ 2 := by
    by_contra hnd
    have hcop : IsCoprime (ra ^ 2 - 2 * rb ^ 2) (3 : ℤ) := by
      refine Prime.coprime_iff_not_dvd Int.prime_three |>.mpr hnd |>.symm
    obtain ⟨x, y, hxy⟩ := hcop
    have h1_in : (1 : 𝓞 MyF) ∈ w.asIdeal := by
      have heq : (1 : 𝓞 MyF) = (x : 𝓞 MyF) * ((ra ^ 2 - 2 * rb ^ 2 : ℤ) : 𝓞 MyF) + (y : 𝓞 MyF) * (3 : 𝓞 MyF) := by
        exact_mod_cast hxy.symm
      rw [heq]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hnorm_in) (w.asIdeal.mul_mem_left _ hw)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one w.asIdeal).mpr h1_in)
  have hra0 : ra = 0 ∧ rb = 0 := by
    rcases hra_cases with hra | hra | hra <;> rcases hrb_cases with hrb | hrb | hrb
    · exact ⟨hra, hrb⟩
    all_goals
      exfalso
      rw [hra, hrb] at hdvd3
      revert hdvd3
      decide
  have h2z_eq : 2 * z = 3 * ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO) := by
    rw [hab, ha_eq, hb_eq, hra0.1, hra0.2]
    push_cast
    ring
  rw [Ideal.mem_span_singleton]
  refine ⟨z - ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO), ?_⟩
  calc z = 3 * z - 2 * z := by ring
    _ = 3 * z - 3 * ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO) := by rw [h2z_eq]
    _ = 3 * (z - ((qa : 𝓞 MyF) + (qb : 𝓞 MyF) * sO)) := by ring

noncomputable def v3 : HeightOneSpectrum (𝓞 MyF) := Classical.choose exists_prime_over_three

lemma v3_mem : (3 : 𝓞 MyF) ∈ v3.asIdeal := Classical.choose_spec exists_prime_over_three

lemma v3_asIdeal : v3.asIdeal = Ideal.span {(3 : 𝓞 MyF)} := prime_three_unique v3 v3_mem

lemma not_mem_of_ne_v3 {w : HeightOneSpectrum (𝓞 MyF)} (hw : w ≠ v3) :
    (3 : 𝓞 MyF) ∉ w.asIdeal := by
  intro h3
  apply hw
  apply HeightOneSpectrum.ext
  rw [prime_three_unique w h3, v3_asIdeal]

end PrimeThree

section LocalUnits

lemma prime_quot_finite (w : HeightOneSpectrum (𝓞 MyF)) :
    Finite ((𝓞 MyF) ⧸ w.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot

lemma prime_asIdeal_isMaximal (w : HeightOneSpectrum (𝓞 MyF)) : w.asIdeal.IsMaximal :=
  w.isPrime.isMaximal w.ne_bot

noncomputable def kExp (w : HeightOneSpectrum (𝓞 MyF)) : ℕ :=
  Nat.card ((𝓞 MyF) ⧸ w.asIdeal)ˣ

lemma kExp_pos (w : HeightOneSpectrum (𝓞 MyF)) : 0 < kExp w := by
  have : Finite ((𝓞 MyF) ⧸ w.asIdeal) := prime_quot_finite w
  have : Finite ((𝓞 MyF) ⧸ w.asIdeal)ˣ :=
    Finite.of_injective (Units.val : ((𝓞 MyF) ⧸ w.asIdeal)ˣ → (𝓞 MyF) ⧸ w.asIdeal)
      Units.val_injective
  exact Nat.card_pos

noncomputable def charPrime (w : HeightOneSpectrum (𝓞 MyF)) : ℕ :=
  ringChar ((𝓞 MyF) ⧸ w.asIdeal)

lemma charPrime_prime (w : HeightOneSpectrum (𝓞 MyF)) : (charPrime w).Prime := by
  have : w.asIdeal.IsMaximal := prime_asIdeal_isMaximal w
  let : Field ((𝓞 MyF) ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hfin : Finite ((𝓞 MyF) ⧸ w.asIdeal) := prime_quot_finite w
  rcases CharP.char_is_prime_or_zero ((𝓞 MyF) ⧸ w.asIdeal) (charPrime w) with hp | h0
  · exact hp
  · exfalso
    have hcp : CharP ((𝓞 MyF) ⧸ w.asIdeal) 0 := h0 ▸ ringChar.charP ((𝓞 MyF) ⧸ w.asIdeal)
    have hcz : CharZero ((𝓞 MyF) ⧸ w.asIdeal) := @CharP.charP_to_charZero _ _ hcp
    have hinf : Infinite ((𝓞 MyF) ⧸ w.asIdeal) := Infinite.of_injective Nat.cast Nat.cast_injective
    exact (not_finite_iff_infinite.mpr hinf) hfin

lemma charPrime_mem (w : HeightOneSpectrum (𝓞 MyF)) :
    ((charPrime w : ℕ) : 𝓞 MyF) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact CharP.cast_eq_zero ((𝓞 MyF) ⧸ w.asIdeal) (charPrime w)

lemma charPrime_ne_three {w : HeightOneSpectrum (𝓞 MyF)} (hw : w ≠ v3) :
    charPrime w ≠ 3 := by
  intro h3
  have hm := charPrime_mem w
  rw [h3] at hm
  exact not_mem_of_ne_v3 hw (by simpa using hm)

lemma withZero_exp_lt_one_iff (k : ℤ) :
    (WithZero.exp k : WithZero (Multiplicative ℤ)) < 1 ↔ k < 0 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]

lemma withZero_lt_one_le_exp_neg_one {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) :
    γ ≤ WithZero.exp (-1) := by
  cases γ with
  | zero => exact zero_le
  | coe a =>
    change WithZero.exp (Multiplicative.toAdd a) ≤ WithZero.exp (-1)
    rw [WithZero.exp_le_exp]
    have hk : Multiplicative.toAdd a < 0 := (withZero_exp_lt_one_iff _).mp h
    omega

lemma withZero_mul_lt_one {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) :
    a * b < 1 := by
  calc a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ = a := mul_one a
    _ < 1 := ha

lemma adicCompletion_valued_algebraMap_O (w : HeightOneSpectrum (𝓞 MyF)) (r : 𝓞 MyF) :
    Valued.v (algebraMap (𝓞 MyF) (w.adicCompletion MyF) r) = w.intValuation r := by
  have h1 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 MyF) w
    (algebraMap (𝓞 MyF) MyF r)
  have halg := congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 MyF) MyF (S := 𝓞 MyF) w) r
  dsimp only [Function.comp_def] at halg
  rw [← halg] at h1
  exact h1.trans (w.valuation_of_algebraMap r)

lemma clear_prime_denom_aux (w : HeightOneSpectrum (𝓞 MyF)) :
    ∀ n : ℕ, ∀ r d : 𝓞 MyF, r ≠ 0 → d ≠ 0 →
      w.intValuation r = w.intValuation d →
      (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {d})).factors = n →
      ∃ r' d' : 𝓞 MyF, r' ∉ w.asIdeal ∧ d' ∉ w.asIdeal ∧
        (algebraMap (𝓞 MyF) MyF r) / (algebraMap (𝓞 MyF) MyF d) =
          (algebraMap (𝓞 MyF) MyF r') / (algebraMap (𝓞 MyF) MyF d') := by
  intro n
  induction n with
  | zero =>
    intro r d hr0 hd0 hval hcnt
    have hvd1 : w.intValuation d = 1 := by
      rw [w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hd0, hcnt]
      rfl
    have hvr1 : w.intValuation r = 1 := hval.trans hvd1
    refine ⟨r, d, ?_, ?_, rfl⟩
    · exact w.intValuation_eq_one_iff.mp hvr1
    · exact w.intValuation_eq_one_iff.mp hvd1
  | succ k ih =>
    intro r d hr0 hd0 hval hcnt
    have hvd_lt : w.intValuation d < 1 := by
      rw [w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hd0, hcnt]
      exact (withZero_exp_lt_one_iff _).mpr (by omega)
    have hvr_lt : w.intValuation r < 1 := hval ▸ hvd_lt
    have hd_mem : d ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem d).mp hvd_lt
    have hr_mem : r ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem r).mp hvr_lt
    obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπ
      exact WithZero.coe_ne_zero hπ.symm
    have hπ_lt : w.intValuation π < 1 := by
      rw [hπ]
      exact (withZero_exp_lt_one_iff _).mpr (by omega)
    have hπ_mem : π ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem π).mp hπ_lt
    have hdvd_π : w.asIdeal ∣ Ideal.span {π} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem))
    obtain ⟨B, hB⟩ := hdvd_π
    have hB_ne : ¬ B ≤ w.asIdeal := by
      intro hBle
      have hw_irr : Irreducible (Associates.mk w.asIdeal) :=
        Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible
      have hspan0 : Ideal.span {π} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ0
      have hw0 : Associates.mk w.asIdeal ≠ 0 := Associates.mk_ne_zero.mpr w.ne_bot
      have hB_ne_bot : B ≠ ⊥ := by
        intro hBbot
        rw [hBbot, Submodule.mul_bot] at hB
        exact hspan0 hB
      have hB0 : Associates.mk B ≠ 0 := Associates.mk_ne_zero.mpr hB_ne_bot
      have hcnt_π : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {π})).factors = 1 := by
        have h1 : w.intValuation π = WithZero.exp (-↑((Associates.mk w.asIdeal).count
            (Associates.mk (Ideal.span {π})).factors)) := by
          rw [w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hπ0]
        rw [hπ] at h1
        have h2 := WithZero.exp_injective h1
        omega
      have hmul : Associates.mk (Ideal.span {π}) = Associates.mk w.asIdeal * Associates.mk B := by
        rw [hB, Associates.mk_mul_mk]
      have hcnt_mul : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {π})).factors =
          (Associates.mk w.asIdeal).count (Associates.mk w.asIdeal).factors +
          (Associates.mk w.asIdeal).count (Associates.mk B).factors := by
        rw [hmul, Associates.count_mul hw0 hB0 hw_irr]
      have hcnt_w : (Associates.mk w.asIdeal).count (Associates.mk w.asIdeal).factors = 1 :=
        Associates.count_self hw_irr
      have hcnt_B : (Associates.mk w.asIdeal).count (Associates.mk B).factors = 0 := by omega
      have hdvd_ideal : w.asIdeal ∣ B := Ideal.dvd_iff_le.mpr hBle
      have hw_prime_ideal : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
      have hne0 := (Associates.count_ne_zero_iff_dvd hB_ne_bot hw_prime_ideal.irreducible).mpr hdvd_ideal
      exact hne0 hcnt_B
    obtain ⟨s, hsB, hsnw⟩ := SetLike.not_le_iff_exists.mp hB_ne
    have hs0 : s ≠ 0 := fun h0 => hsnw (h0 ▸ w.asIdeal.zero_mem)
    have hsr : s * r ∈ Ideal.span {π} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul hsB hr_mem
    have hsd : s * d ∈ Ideal.span {π} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul hsB hd_mem
    rw [Ideal.mem_span_singleton] at hsr hsd
    obtain ⟨r', hr'⟩ := hsr
    obtain ⟨d', hd'⟩ := hsd
    have hr'0 : r' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr'
      exact mul_ne_zero hs0 hr0 hr'
    have hd'0 : d' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hd'
      exact mul_ne_zero hs0 hd0 hd'
    have hvs : w.intValuation s = 1 := w.intValuation_eq_one_iff.mpr hsnw
    have hval' : w.intValuation r' = w.intValuation d' := by
      have h1 : w.intValuation π * w.intValuation r' = w.intValuation s * w.intValuation r := by
        rw [← map_mul, ← map_mul, hr']
      have h2 : w.intValuation π * w.intValuation d' = w.intValuation s * w.intValuation d := by
        rw [← map_mul, ← map_mul, hd']
      have hvπ0 : w.intValuation π ≠ 0 := by rw [hπ]; exact WithZero.coe_ne_zero
      rw [hval, ← h2] at h1
      exact mul_left_cancel₀ hvπ0 h1
    have hcnt' : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {d'})).factors = k := by
      have hvsd : w.intValuation d' = WithZero.exp (-(k : ℤ)) := by
        have h2 : w.intValuation π * w.intValuation d' = w.intValuation s * w.intValuation d := by
          rw [← map_mul, ← map_mul, hd']
        have hvd_eq : w.intValuation d = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
          rw [w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hd0, hcnt]
        rw [hπ, hvs, one_mul, hvd_eq] at h2
        have h2' : WithZero.exp (-1) * w.intValuation d' = WithZero.exp (-1) * WithZero.exp (-(k : ℤ)) := by
          rw [h2, ← WithZero.exp_add]
          congr 1; omega
        exact mul_left_cancel₀ WithZero.coe_ne_zero h2'
      rw [w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hd'0] at hvsd
      have := WithZero.exp_injective hvsd
      omega
    obtain ⟨r'', d'', hr'', hd'', heq⟩ := ih r' d' hr'0 hd'0 hval' hcnt'
    refine ⟨r'', d'', hr'', hd'', ?_⟩
    rw [← heq]
    have hπF0 : algebraMap (𝓞 MyF) MyF π ≠ 0 :=
      (IsFractionRing.injective (𝓞 MyF) MyF).ne hπ0
    have hsF0 : algebraMap (𝓞 MyF) MyF s ≠ 0 :=
      (IsFractionRing.injective (𝓞 MyF) MyF).ne hs0
    have hr'eq : algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF r =
        algebraMap (𝓞 MyF) MyF π * algebraMap (𝓞 MyF) MyF r' := by
      rw [← map_mul, ← map_mul, hr']
    have hd'eq : algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF d =
        algebraMap (𝓞 MyF) MyF π * algebraMap (𝓞 MyF) MyF d' := by
      rw [← map_mul, ← map_mul, hd']
    have hdF0 : algebraMap (𝓞 MyF) MyF d ≠ 0 :=
      (IsFractionRing.injective (𝓞 MyF) MyF).ne hd0
    have hd'F0 : algebraMap (𝓞 MyF) MyF d' ≠ 0 :=
      (IsFractionRing.injective (𝓞 MyF) MyF).ne hd'0
    rw [div_eq_div_iff hdF0 hd'F0]
    have hmul_eq : algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF π *
        (algebraMap (𝓞 MyF) MyF r * algebraMap (𝓞 MyF) MyF d') =
        algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF π *
        (algebraMap (𝓞 MyF) MyF r' * algebraMap (𝓞 MyF) MyF d) := by
      calc algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF π *
            (algebraMap (𝓞 MyF) MyF r * algebraMap (𝓞 MyF) MyF d')
          = (algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF r) *
            (algebraMap (𝓞 MyF) MyF π * algebraMap (𝓞 MyF) MyF d') := by ring
        _ = (algebraMap (𝓞 MyF) MyF π * algebraMap (𝓞 MyF) MyF r') *
            (algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF d) := by rw [hr'eq, hd'eq]
        _ = algebraMap (𝓞 MyF) MyF s * algebraMap (𝓞 MyF) MyF π *
            (algebraMap (𝓞 MyF) MyF r' * algebraMap (𝓞 MyF) MyF d) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hsF0 hπF0) hmul_eq

lemma rat_pow_kExp_sub_one_lt (w : HeightOneSpectrum (𝓞 MyF)) (q : MyF)
    (hq : w.valuation MyF q = 1) :
    w.valuation MyF (q ^ kExp w - 1) < 1 := by
  obtain ⟨r, d, hd_nzd, hq_eq⟩ := IsFractionRing.div_surjective (𝓞 MyF) q
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq
    exact zero_ne_one hq
  have hr0 : r ≠ 0 := by
    intro h0
    apply hq0
    rw [← hq_eq, h0, map_zero, zero_div]
  have hval_eq : w.intValuation r = w.intValuation d := by
    have hvd0 : w.valuation MyF (algebraMap (𝓞 MyF) MyF d) ≠ 0 := by
      rw [w.valuation_of_algebraMap, w.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hd0]
      exact WithZero.coe_ne_zero
    have h1 : w.valuation MyF (algebraMap (𝓞 MyF) MyF r) =
        w.valuation MyF (algebraMap (𝓞 MyF) MyF d) := by
      have := congrArg (w.valuation MyF) hq_eq
      rw [map_div₀, hq, div_eq_one_iff_eq hvd0] at this
      exact this
    simpa [w.valuation_of_algebraMap] using h1
  obtain ⟨r', d', hr', hd', hq'⟩ := clear_prime_denom_aux w _ r d hr0 hd0 hval_eq rfl
  have hpow_eq : q ^ kExp w - 1 =
      algebraMap (𝓞 MyF) MyF (r' ^ kExp w - d' ^ kExp w) /
        algebraMap (𝓞 MyF) MyF (d' ^ kExp w) := by
    have hd'0 : algebraMap (𝓞 MyF) MyF d' ≠ 0 := by
      intro h0
      exact hd' ((IsFractionRing.injective (𝓞 MyF) MyF).eq_iff.mp (h0.trans (map_zero _).symm) ▸ w.asIdeal.zero_mem)
    have hdk0 : algebraMap (𝓞 MyF) MyF (d' ^ kExp w) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ hd'0
    rw [← hq_eq, hq', div_pow, ← map_pow, ← map_pow, div_sub_one hdk0, ← map_sub]
  have hnum_mem : r' ^ kExp w - d' ^ kExp w ∈ w.asIdeal := by
    have : w.asIdeal.IsMaximal := prime_asIdeal_isMaximal w
    let : Field ((𝓞 MyF) ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : Finite ((𝓞 MyF) ⧸ w.asIdeal) := prime_quot_finite w
    let := Classical.decEq ((𝓞 MyF) ⧸ w.asIdeal)
    let : Fintype ((𝓞 MyF) ⧸ w.asIdeal) := Fintype.ofFinite _
    let : Fintype ((𝓞 MyF) ⧸ w.asIdeal)ˣ := Fintype.ofFinite _
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow, sub_eq_zero]
    have hrq : (Ideal.Quotient.mk w.asIdeal r') ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hr'
    have hdq : (Ideal.Quotient.mk w.asIdeal d') ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hd'
    let ur : ((𝓞 MyF) ⧸ w.asIdeal)ˣ := @Units.mk0 ((𝓞 MyF) ⧸ w.asIdeal) _ (Ideal.Quotient.mk w.asIdeal r') hrq
    let ud : ((𝓞 MyF) ⧸ w.asIdeal)ˣ := @Units.mk0 ((𝓞 MyF) ⧸ w.asIdeal) _ (Ideal.Quotient.mk w.asIdeal d') hdq
    have hcard : Fintype.card ((𝓞 MyF) ⧸ w.asIdeal)ˣ = kExp w := by
      rw [kExp, Nat.card_eq_fintype_card]
    have hur : ur ^ kExp w = 1 := hcard ▸ pow_card_eq_one
    have hud : ud ^ kExp w = 1 := hcard ▸ pow_card_eq_one
    have hur' : (Ideal.Quotient.mk w.asIdeal r') ^ kExp w = 1 := congrArg Units.val hur
    have hud' : (Ideal.Quotient.mk w.asIdeal d') ^ kExp w = 1 := congrArg Units.val hud
    rw [hur', hud']
  have hden_not_mem : d' ^ kExp w ∉ w.asIdeal := by
    intro hmem
    exact hd' (w.isPrime.mem_of_pow_mem (kExp w) hmem)
  have hnum_lt : w.intValuation (r' ^ kExp w - d' ^ kExp w) < 1 :=
    (w.intValuation_lt_one_iff_mem _).mpr hnum_mem
  have hden_one : w.intValuation (d' ^ kExp w) = 1 :=
    w.intValuation_eq_one_iff.mpr hden_not_mem
  rw [hpow_eq, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap, hden_one, div_one]
  exact hnum_lt

lemma exists_rat_near_completion (w : HeightOneSpectrum (𝓞 MyF)) (x : w.adicCompletion MyF) :
    ∃ q : MyF, Valued.v (x - algebraMap MyF (w.adicCompletion MyF) q) < 1 := by
  have hcoe : DenseRange (UniformSpace.Completion.coe' :
      WithVal (w.valuation MyF) → (w.valuation MyF).Completion) :=
    UniformSpace.Completion.denseRange_coe
  let V : Set (w.valuation MyF).Completion := {z | Valued.v (x.toCompletion - z) < 1}
  have hV_open : IsOpen V := by
    have hball : IsOpen {z : (w.valuation MyF).Completion | Valued.v z < 1} := by
      simpa using Valued.isOpen_ball (w.valuation MyF).Completion 1
    exact hball.preimage (continuous_const.sub continuous_id)
  have hxV : x.toCompletion ∈ V := by simp [V]
  obtain ⟨q0, hq0⟩ := hcoe.exists_mem_open hV_open ⟨x.toCompletion, hxV⟩
  let q : MyF := WithVal.equiv (w.valuation MyF) q0
  refine ⟨q, ?_⟩
  have halg : (algebraMap MyF (w.adicCompletion MyF) q).toCompletion = (q0 : (w.valuation MyF).Completion) := by
    have hfn := congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 MyF) MyF (S := MyF) w) q
    rw [hfn]
    simp [q]
  change Valued.v (x.toCompletion - (algebraMap MyF (w.adicCompletion MyF) q).toCompletion) < 1
  rw [halg]
  exact hq0

lemma completion_unit_valued_eq_one (w : HeightOneSpectrum (𝓞 MyF))
    (y : (w.adicCompletionIntegers MyF)ˣ) :
    Valued.v ((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) = 1 := by
  have h1 : Valued.v ((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 MyF) MyF w).mp y.1.2
  have h2 : Valued.v (((y⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF) :
      w.adicCompletion MyF) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 MyF) MyF w).mp (y⁻¹).1.2
  have hmul : Valued.v ((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) *
      Valued.v (((y⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF) :
        w.adicCompletion MyF) = 1 := by
    rw [← map_mul]
    have hy : ((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) *
        (((y⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF) :
          w.adicCompletion MyF) = 1 := by
      exact_mod_cast Units.mul_inv y
    rw [hy, map_one]
  exact le_antisymm h1 (by
    by_contra hlt
    rw [not_le] at hlt
    have hprod := withZero_mul_lt_one hlt h2
    exact hprod.ne hmul)

lemma completion_unit_pow_kExp_sub_one_lt (w : HeightOneSpectrum (𝓞 MyF))
    (y : (w.adicCompletionIntegers MyF)ˣ) :
    Valued.v (((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) ^ kExp w - 1) < 1 := by
  set x : w.adicCompletion MyF := ((y : w.adicCompletionIntegers MyF) : w.adicCompletion MyF)
  have hx1 : Valued.v x = 1 := completion_unit_valued_eq_one w y
  obtain ⟨q, hdiff_lt⟩ := exists_rat_near_completion w x
  set qC : w.adicCompletion MyF := algebraMap MyF (w.adicCompletion MyF) q
  have hqC1 : Valued.v qC = 1 := by
    have heq : qC = x - (x - qC) := by ring
    rw [heq]
    have hlt : Valued.v (x - qC) < Valued.v x := by rw [hx1]; exact hdiff_lt
    rw [Valued.v.map_sub_eq_of_lt_left hlt, hx1]
  have hq_val : w.valuation MyF q = 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 MyF) w q
    have halg : qC = { toCompletion := ↑((WithVal.equiv (w.valuation MyF)).symm q) } := by
      dsimp [qC]
      have hfn := congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 MyF) MyF (S := MyF) w) q
      simpa using hfn
    rw [← halg] at h
    exact h.symm.trans hqC1
  have hq_pow_lt : Valued.v (qC ^ kExp w - 1) < 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 MyF) w (q ^ kExp w - 1)
    have halg : qC ^ kExp w - 1 =
        { toCompletion := ↑((WithVal.equiv (w.valuation MyF)).symm (q ^ kExp w - 1)) } := by
      have hfn := congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 MyF) MyF (S := MyF) w) (q ^ kExp w - 1)
      have halg2 : qC ^ kExp w - 1 = algebraMap MyF (w.adicCompletion MyF) (q ^ kExp w - 1) := by
        dsimp [qC]; simp [map_sub, map_pow, map_one]
      rw [halg2]
      simpa using hfn
    rw [← halg] at h
    rw [h]
    exact rat_pow_kExp_sub_one_lt w q hq_val
  have hpow_diff : x ^ kExp w - qC ^ kExp w =
      (∑ i ∈ Finset.range (kExp w), x ^ i * qC ^ (kExp w - 1 - i)) * (x - qC) :=
    (geom_sum₂_mul x qC (kExp w)).symm
  have hsum_le : Valued.v (∑ i ∈ Finset.range (kExp w), x ^ i * qC ^ (kExp w - 1 - i)) ≤ 1 := by
    refine Valuation.map_sum_le Valued.v fun i _ => ?_
    rw [map_mul, map_pow, map_pow, hx1, hqC1, one_pow, one_pow, mul_one]
  have hpow_diff_lt : Valued.v (x ^ kExp w - qC ^ kExp w) < 1 := by
    rw [hpow_diff, map_mul, mul_comm]
    exact withZero_mul_lt_one hdiff_lt hsum_le
  have hsplit : x ^ kExp w - 1 = (x ^ kExp w - qC ^ kExp w) + (qC ^ kExp w - 1) := by ring
  rw [hsplit]
  exact Valued.v.map_add_lt hpow_diff_lt hq_pow_lt

lemma tendsto_pow_charPrime (w : HeightOneSpectrum (𝓞 MyF))
    (y : (w.adicCompletionIntegers MyF)ˣ) :
    Filter.Tendsto (fun m : ℕ => (y ^ kExp w) ^ (charPrime w ^ m)) Filter.atTop (nhds 1) := by
  let y1 := y ^ kExp w
  let x1 : w.adicCompletion MyF := ((y1 : w.adicCompletionIntegers MyF) : w.adicCompletion MyF)
  have hx1_lt : Valued.v (x1 - 1) < 1 := by
    simpa [x1, y1] using completion_unit_pow_kExp_sub_one_lt w y
  have hx1_le : Valued.v (x1 - 1) ≤ WithZero.exp (-1) := withZero_lt_one_le_exp_neg_one hx1_lt
  let p := charPrime w
  have hp_mem : ((p : ℕ) : 𝓞 MyF) ∈ w.asIdeal := charPrime_mem w
  have hp_val_lt : Valued.v (p : w.adicCompletion MyF) < 1 := by
    have hcast : (p : w.adicCompletion MyF) =
        algebraMap (𝓞 MyF) (w.adicCompletion MyF) (p : 𝓞 MyF) := by rw [map_natCast]
    rw [hcast, adicCompletion_valued_algebraMap_O]
    exact (w.intValuation_lt_one_iff_mem _).mpr hp_mem
  have hp_le : Valued.v (p : w.adicCompletion MyF) ≤ WithZero.exp (-1) :=
    withZero_lt_one_le_exp_neg_one hp_val_lt
  have hbound : ∀ m : ℕ, Valued.v (x1 ^ (p ^ m) - 1) ≤ WithZero.exp (-((m : ℤ) + 1)) := by
    intro m
    induction m with
    | zero => simpa using hx1_le
    | succ m ih =>
      set a : w.adicCompletion MyF := x1 ^ (p ^ m) - 1
      have ha_le : Valued.v a ≤ WithZero.exp (-((m : ℤ) + 1)) := ih
      have ha_lt1 : Valued.v a < 1 :=
        ha_le.trans_lt ((withZero_exp_lt_one_iff _).mpr (by omega))
      have hpow_succ : x1 ^ (p ^ (m + 1)) - 1 = (1 + a) ^ p - 1 := by
        have hpp : x1 ^ (p ^ (m + 1)) = (x1 ^ (p ^ m)) ^ p := by
          calc x1 ^ (p ^ (m + 1)) = x1 ^ (p ^ m * p) := by rw [Nat.pow_succ]
            _ = (x1 ^ (p ^ m)) ^ p := pow_mul x1 (p ^ m) p
        have hz1 : 1 + a = x1 ^ (p ^ m) := by dsimp [a]; ring
        rw [hpp, ← hz1]
      rw [hpow_succ, add_comm 1 a, add_pow]
      have hsplit : (∑ i ∈ Finset.range (p + 1), a ^ i * 1 ^ (p - i) * ↑(p.choose i)) - 1 =
          ∑ i ∈ Finset.Ico 1 (p + 1), a ^ i * ↑(p.choose i) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ p + 1)]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          add_sub_cancel_left]
      rw [hsplit]
      refine Valuation.map_sum_le Valued.v fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rcases eq_or_lt_of_le hi1 with rfl | hi2
      · rw [pow_one, Nat.choose_one_right, mul_comm, map_mul]
        calc Valued.v (p : w.adicCompletion MyF) * Valued.v a
            ≤ WithZero.exp (-1) * WithZero.exp (-((m : ℤ) + 1)) := mul_le_mul' hp_le ha_le
          _ = WithZero.exp (-(((m + 1 : ℕ) : ℤ) + 1)) := by
              rw [← WithZero.exp_add]; congr 1; omega
      · have hchoose : Valued.v ((p.choose i : ℕ) : w.adicCompletion MyF) ≤ 1 := by
          have hcast : ((p.choose i : ℕ) : w.adicCompletion MyF) =
              algebraMap (𝓞 MyF) (w.adicCompletion MyF) ((p.choose i : ℕ) : 𝓞 MyF) := by
            rw [map_natCast]
          rw [hcast, adicCompletion_valued_algebraMap_O]
          exact w.intValuation_le_one ((p.choose i : ℕ) : 𝓞 MyF)
        rw [map_mul, map_pow]
        have hai : Valued.v a ^ i ≤ Valued.v a ^ 2 :=
          pow_le_pow_of_le_one zero_le ha_lt1.le hi2
        have ha2 : Valued.v a ^ 2 ≤ WithZero.exp (-(((m + 1 : ℕ) : ℤ) + 1)) := by
          calc Valued.v a ^ 2
              ≤ (WithZero.exp (-((m : ℤ) + 1))) ^ 2 := pow_le_pow_left' ha_le 2
            _ = WithZero.exp (-((m : ℤ) + 1) + -((m : ℤ) + 1)) := by
                rw [sq, ← WithZero.exp_add]
            _ ≤ WithZero.exp (-(((m + 1 : ℕ) : ℤ) + 1)) := by
                rw [WithZero.exp_le_exp]; omega
        calc Valued.v a ^ i * Valued.v ((p.choose i : ℕ) : w.adicCompletion MyF)
            ≤ Valued.v a ^ 2 * 1 := mul_le_mul' hai hchoose
          _ = Valued.v a ^ 2 := mul_one _
          _ ≤ WithZero.exp (-(((m + 1 : ℕ) : ℤ) + 1)) := ha2
  have htend_val : Filter.Tendsto (fun m : ℕ =>
      ((y1 ^ (p ^ m) : w.adicCompletionIntegers MyF) : w.adicCompletion MyF))
      Filter.atTop (nhds 1) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨γ, hγ⟩ := (Valued.mem_nhds).mp hs
    let γ0 : (MonoidWithZeroHom.ofClass (Valued.v : Valuation (w.adicCompletion MyF) (WithZero (Multiplicative ℤ)))).ValueGroup₀ := γ
    let γval : WithZero (Multiplicative ℤ) :=
      MonoidWithZeroHom.ValueGroup₀.embedding γ0
    have hγval_pos : 0 < γval := by
      dsimp [γval, γ0]
      rw [← map_zero (MonoidWithZeroHom.ValueGroup₀.embedding (f := MonoidWithZeroHom.ofClass (Valued.v : Valuation (w.adicCompletion MyF) (WithZero (Multiplicative ℤ)))))]
      exact MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr (Units.ne_zero γ))
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hγval_pos.ne'
    let K : ℤ := Multiplicative.toAdd g
    have hK : γval = WithZero.exp K := hg.symm
    have hM : ∃ M : ℕ, -((M : ℤ) + 1) < K := ⟨Int.toNat (-K), by omega⟩
    obtain ⟨M, hMK⟩ := hM
    rw [Filter.eventually_atTop]
    refine ⟨M, fun m hm => hγ ?_⟩
    have hlt_exp : Valued.v (x1 ^ (p ^ m) - 1) < γval := by
      rw [hK]
      calc Valued.v (x1 ^ (p ^ m) - 1)
          ≤ WithZero.exp (-((m : ℤ) + 1)) := hbound m
        _ ≤ WithZero.exp (-((M : ℤ) + 1)) := by rw [WithZero.exp_le_exp]; omega
        _ < WithZero.exp K := WithZero.exp_lt_exp.mpr hMK
    change Valued.v.restrict (x1 ^ (p ^ m) - 1) < γ0
    rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
      Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
    exact hlt_exp
  have htend_inv : Filter.Tendsto (fun m : ℕ =>
      (((y1 ^ (p ^ m))⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletion MyF))
      Filter.atTop (nhds 1) := by
    have hinv_c : Filter.Tendsto (fun m : ℕ =>
        (((y1 ^ (p ^ m) : w.adicCompletionIntegers MyF) : w.adicCompletion MyF)⁻¹))
        Filter.atTop (nhds (1⁻¹ : w.adicCompletion MyF)) :=
      (continuousAt_inv₀ (one_ne_zero : (1 : w.adicCompletion MyF) ≠ 0)).tendsto.comp htend_val
    convert hinv_c using 1
    · funext m
      let u : (w.adicCompletionIntegers MyF)ˣ := y1 ^ (p ^ m)
      have hmul : ((u : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) *
          (((u⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF) :
            w.adicCompletion MyF) = 1 := by
        exact_mod_cast Units.mul_inv u
      exact eq_inv_of_mul_eq_one_right hmul
    · simp
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  have htend_val_sub : Filter.Tendsto (fun m : ℕ => (y1 ^ (p ^ m) : w.adicCompletionIntegers MyF))
      Filter.atTop (nhds (1 : w.adicCompletionIntegers MyF)) :=
    tendsto_subtype_rng.mpr htend_val
  have htend_inv_sub : Filter.Tendsto
      (fun m : ℕ => (((y1 ^ (p ^ m))⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF))
      Filter.atTop (nhds (1 : w.adicCompletionIntegers MyF)) :=
    tendsto_subtype_rng.mpr htend_inv
  have htend_inv_op : Filter.Tendsto
      (fun m : ℕ => MulOpposite.op (((y1 ^ (p ^ m))⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF))
      Filter.atTop (nhds (MulOpposite.op (1 : w.adicCompletionIntegers MyF))) :=
    MulOpposite.continuous_op.continuousAt.tendsto.comp htend_inv_sub
  change Filter.Tendsto
      (fun m : ℕ => (((y1 ^ (p ^ m) : w.adicCompletionIntegers MyF),
        MulOpposite.op (((y1 ^ (p ^ m))⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletionIntegers MyF))))
      Filter.atTop (nhds (1, MulOpposite.op (1 : w.adicCompletionIntegers MyF)))
  rw [nhds_prod_eq]
  exact htend_val_sub.prodMk htend_inv_op

end LocalUnits

section Disproof

open Classical

noncomputable def Wset : Set (v3.adicCompletion MyF)ˣ :=
  {z : (v3.adicCompletion MyF)ˣ | Valued.v ((z : v3.adicCompletion MyF) - 1) < 1}

lemma Wset_isOpen : IsOpen Wset := by
  have hball : IsOpen {x : v3.adicCompletion MyF | Valued.v x < 1} := by
    simpa using Valued.isOpen_ball (v3.adicCompletion MyF) 1
  exact hball.preimage (Units.continuous_val.sub continuous_const)

lemma one_mem_Wset : (1 : (v3.adicCompletion MyF)ˣ) ∈ Wset := by
  simp [Wset]

lemma three_valued_v3 : Valued.v (3 : v3.adicCompletion MyF) = WithZero.exp (-1) := by
  have hcast : (3 : v3.adicCompletion MyF) =
      algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (3 : 𝓞 MyF) := by rw [map_ofNat]
  rw [hcast, adicCompletion_valued_algebraMap_O]
  exact v3.intValuation_singleton (by norm_num) v3_asIdeal

lemma nat_valued_v3_eq_one {b : ℕ} (hb : ¬ 3 ∣ b) :
    Valued.v (b : v3.adicCompletion MyF) = 1 := by
  have hcast : (b : v3.adicCompletion MyF) =
      algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (b : 𝓞 MyF) := by rw [map_natCast]
  have hnb : (b : 𝓞 MyF) ∉ v3.asIdeal := by
    intro hm
    rw [v3_asIdeal, Ideal.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    have htF : (t : MyF) = algebraMap ℚ MyF (b / 3 : ℚ) := by
      have ht' := congrArg (algebraMap (𝓞 MyF) MyF) ht
      rw [map_mul, map_natCast, map_ofNat] at ht'
      rw [map_div₀, map_natCast, map_ofNat]
      have h30 : (3 : MyF) ≠ 0 := by norm_num
      have ht'' : (t : MyF) * 3 = (b : MyF) := by
        calc (t : MyF) * 3 = 3 * (t : MyF) := mul_comm _ _
          _ = (b : MyF) := ht'.symm
      exact eq_div_of_mul_eq h30 ht''
    have hint : IsIntegral ℤ (b / 3 : ℚ) := by
      have hO : IsIntegral ℤ (t : MyF) := t.2
      rw [htF] at hO
      exact (isIntegral_algebraMap_iff (algebraMap ℚ MyF).injective).mp hO
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hq : (n : ℤ) * 3 = b := by
      have := congrArg (· * (3 : ℚ)) hn
      have hq' : (n : ℚ) * 3 = b := by simpa using this
      exact_mod_cast hq'
    exact hb ⟨n.natAbs, by omega⟩
  rw [hcast, adicCompletion_valued_algebraMap_O]
  exact v3.intValuation_eq_one_iff.mpr hnb

lemma Wset_pow_three {z : (v3.adicCompletion MyF)ˣ} (hz : z ∈ Wset) (hz1 : z ≠ 1) :
    z ^ 3 ∈ Wset ∧ z ^ 3 ≠ 1 := by
  set w : v3.adicCompletion MyF := (z : v3.adicCompletion MyF) - 1
  have hw0 : w ≠ 0 := fun h => hz1 (Units.ext (sub_eq_zero.mp h))
  have hw_lt : Valued.v w < 1 := hz
  have hw_le : Valued.v w ≤ WithZero.exp (-1) := withZero_lt_one_le_exp_neg_one hw_lt
  have hw_pos : 0 < Valued.v w := zero_lt_iff.mpr ((Valued.v.zero_iff).not.mpr hw0)
  have h3 : Valued.v (3 : v3.adicCompletion MyF) = WithZero.exp (-1) := three_valued_v3
  have hexp : ((z ^ 3 : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1 =
      3 * w + (3 * w ^ 2 + w ^ 3) := by
    have hz_eq : (z : v3.adicCompletion MyF) = 1 + w := by simp [w]
    push_cast
    rw [hz_eq]
    ring
  have h3w_eq : Valued.v (3 * w) = WithZero.exp (-1) * Valued.v w := by
    rw [map_mul, h3]
  have h3w2_lt : Valued.v (3 * w ^ 2) < Valued.v (3 * w) := by
    rw [map_mul, map_pow, h3, h3w_eq, sq, ← mul_assoc]
    have hw2_lt : Valued.v w * Valued.v w < Valued.v w := mul_lt_of_lt_one_left hw_pos hw_lt
    calc WithZero.exp (-1) * Valued.v w * Valued.v w
        = WithZero.exp (-1) * (Valued.v w * Valued.v w) := mul_assoc _ _ _
      _ < WithZero.exp (-1) * Valued.v w :=
          mul_lt_mul_of_pos_left hw2_lt (WithZero.zero_lt_coe _)
  have hw3_lt : Valued.v (w ^ 3) < Valued.v (3 * w) := by
    rw [map_pow, pow_succ, h3w_eq]
    have hw2_lt : Valued.v w ^ 2 < WithZero.exp (-1) := by
      calc Valued.v w ^ 2 ≤ WithZero.exp (-1) ^ 2 := pow_le_pow_left' hw_le 2
        _ = WithZero.exp (-2) := by rw [sq, ← WithZero.exp_add]; rfl
        _ < WithZero.exp (-1) := WithZero.exp_lt_exp.mpr (by omega)
    exact mul_lt_mul_of_pos_right hw2_lt hw_pos
  have hsum_lt : Valued.v (3 * w ^ 2 + w ^ 3) < Valued.v (3 * w) :=
    Valued.v.map_add_lt h3w2_lt hw3_lt
  have hval : Valued.v (((z ^ 3 : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) =
      Valued.v (3 * w) := by
    rw [hexp, add_comm]
    exact Valued.v.map_add_eq_of_lt_right hsum_lt
  refine ⟨?_, ?_⟩
  · change Valued.v (((z ^ 3 : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) < 1
    rw [hval, h3w_eq]
    exact withZero_mul_lt_one ((withZero_exp_lt_one_iff _).mpr (by omega)) hw_lt.le
  · intro h1
    have h0 : Valued.v (((z ^ 3 : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) = 0 := by
      rw [h1, Units.val_one, sub_self, map_zero]
    rw [hval, h3w_eq] at h0
    rcases mul_eq_zero.mp h0 with h30 | hw0'
    · exact WithZero.coe_ne_zero h30
    · exact hw_pos.ne' hw0'

lemma Wset_pow_coprime {b : ℕ} (hb : ¬ 3 ∣ b) {z : (v3.adicCompletion MyF)ˣ} (hz : z ∈ Wset) :
    z ^ b ∈ Wset ∧ Valued.v (((z ^ b : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) =
      Valued.v ((z : v3.adicCompletion MyF) - 1) := by
  set w : v3.adicCompletion MyF := (z : v3.adicCompletion MyF) - 1
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h0 => hb (h0 ▸ dvd_zero 3))
  by_cases hw0 : w = 0
  · have hz1 : z = 1 := Units.ext (sub_eq_zero.mp hw0)
    subst hz1
    simp [Wset, hw0]
  · have hw_lt : Valued.v w < 1 := hz
    have hw_pos : 0 < Valued.v w := zero_lt_iff.mpr ((Valued.v.zero_iff).not.mpr hw0)
    have hexp : ((z ^ b : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1 =
        (b : v3.adicCompletion MyF) * w +
          ∑ i ∈ Finset.Ico 2 (b + 1), (b.choose i : v3.adicCompletion MyF) * w ^ i := by
      have hz_eq : (z : v3.adicCompletion MyF) = 1 + w := by simp [w]
      push_cast
      rw [hz_eq, add_comm 1 w, add_pow]
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ b + 1)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_left]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < b + 1)]
      simp only [pow_one, Nat.choose_one_right, mul_comm w]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by ring)
    have hbw : Valued.v ((b : v3.adicCompletion MyF) * w) = Valued.v w := by
      rw [map_mul, nat_valued_v3_eq_one hb, one_mul]
    have htail_lt : Valued.v (∑ i ∈ Finset.Ico 2 (b + 1),
        (b.choose i : v3.adicCompletion MyF) * w ^ i) < Valued.v w := by
      refine Valuation.map_sum_lt Valued.v hw_pos.ne' fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hchoose : Valued.v ((b.choose i : ℕ) : v3.adicCompletion MyF) ≤ 1 := by
        have hcast : ((b.choose i : ℕ) : v3.adicCompletion MyF) =
            algebraMap (𝓞 MyF) (v3.adicCompletion MyF) ((b.choose i : ℕ) : 𝓞 MyF) := by
          rw [map_natCast]
        rw [hcast, adicCompletion_valued_algebraMap_O]
        exact v3.intValuation_le_one ((b.choose i : ℕ) : 𝓞 MyF)
      rw [map_mul, map_pow]
      have hwi : Valued.v w ^ i ≤ Valued.v w ^ 2 :=
        pow_le_pow_of_le_one zero_le hw_lt.le hi2
      have hw2 : Valued.v w ^ 2 < Valued.v w := by
        rw [sq]; exact mul_lt_of_lt_one_left hw_pos hw_lt
      calc Valued.v ((b.choose i : ℕ) : v3.adicCompletion MyF) * Valued.v w ^ i
          ≤ 1 * Valued.v w ^ 2 := mul_le_mul' hchoose hwi
        _ = Valued.v w ^ 2 := one_mul _
        _ < Valued.v w := hw2
    have hval : Valued.v (((z ^ b : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) =
        Valued.v w := by
      rw [hexp, add_comm]
      rw [← hbw] at htail_lt
      rw [Valued.v.map_add_eq_of_lt_right htail_lt, hbw]
    refine ⟨?_, hval⟩
    change Valued.v (((z ^ b : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) < 1
    rw [hval]
    exact hw_lt

lemma Wset_pow_pos {k : ℕ} (hk : 0 < k) :
    ∀ {z : (v3.adicCompletion MyF)ˣ}, z ∈ Wset → z ≠ 1 → z ^ k ∈ Wset ∧ z ^ k ≠ 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro z hz hz1
    by_cases h3 : 3 ∣ k
    · obtain ⟨k', rfl⟩ := h3
      have hk' : 0 < k' := Nat.pos_of_mul_pos_left hk
      have hk'lt : k' < 3 * k' := by omega
      obtain ⟨hz3, hz3_ne⟩ := Wset_pow_three hz hz1
      rw [pow_mul]
      exact ih k' hk'lt hk' hz3 hz3_ne
    · obtain ⟨hpow, hval⟩ := Wset_pow_coprime h3 hz
      refine ⟨hpow, fun h1 => hz1 (Units.ext (sub_eq_zero.mp ?_))⟩
      have h0 : Valued.v ((z : v3.adicCompletion MyF) - 1) = 0 := by
        rw [← hval, h1, Units.val_one, sub_self, map_zero]
      exact (Valued.v.zero_iff).mp h0

lemma eq_one_of_mem_Wset_of_tendsto {k ℓ : ℕ} (hk : 0 < k) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3)
    {z : (v3.adicCompletion MyF)ˣ} (hz : z ∈ Wset)
    (htend : Filter.Tendsto (fun m : ℕ => z ^ (k * ℓ ^ m)) Filter.atTop (nhds 1)) :
    z = 1 := by
  by_contra hz1
  obtain ⟨hzk_mem, hzk_ne⟩ := Wset_pow_pos hk hz hz1
  set z' := z ^ k
  have hz'w0 : (z' : v3.adicCompletion MyF) - 1 ≠ 0 :=
    fun h => hzk_ne (Units.ext (sub_eq_zero.mp h))
  let r := Valued.v ((z' : v3.adicCompletion MyF) - 1)
  have hr0 : r ≠ 0 := (Valued.v.zero_iff).not.mpr hz'w0
  let γ := Valued.v.restrict ((z' : v3.adicCompletion MyF) - 1)
  let B : Set (v3.adicCompletion MyF)ˣ :=
    {u : (v3.adicCompletion MyF)ˣ | Valued.v.restrict ((u : v3.adicCompletion MyF) - 1) < γ}
  have hB_open : IsOpen B :=
    (Valued.isOpen_ball (v3.adicCompletion MyF) γ).preimage (Units.continuous_val.sub continuous_const)
  have h1B : (1 : (v3.adicCompletion MyF)ˣ) ∈ B := by
    show Valued.v.restrict ((1 : v3.adicCompletion MyF) - 1) < Valued.v.restrict ((z' : v3.adicCompletion MyF) - 1)
    rw [sub_self, Valuation.restrict_lt_iff]
    simpa [r] using zero_lt_iff.mpr hr0
  have hev := (Filter.tendsto_iff_forall_eventually_mem.mp htend) B (hB_open.mem_nhds h1B)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  have hmem : Valued.v.restrict (((z ^ (k * ℓ ^ m) : (v3.adicCompletion MyF)ˣ) :
      v3.adicCompletion MyF) - 1) < Valued.v.restrict ((z' : v3.adicCompletion MyF) - 1) := hm m le_rfl
  rw [Valuation.restrict_lt_iff] at hmem
  have hndvd : ¬ 3 ∣ ℓ ^ m := by
    intro hdvd
    have h3dvd : 3 ∣ ℓ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
    exact hℓ3 ((hℓ.dvd_iff_eq Nat.prime_three.ne_one).mp h3dvd)
  have heqv := (Wset_pow_coprime hndvd hzk_mem).2
  change Valued.v (((z ^ (k * ℓ ^ m) : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) - 1) < r at hmem
  rw [pow_mul, heqv] at hmem
  exact lt_irrefl r hmem

lemma exists_bounded_valued_of_tendsto_one {k ℓ : ℕ} (hk : 0 < k) (hℓ : ℓ.Prime)
    {z : (v3.adicCompletion MyF)ˣ}
    (htend : Filter.Tendsto (fun m : ℕ => z ^ (k * ℓ ^ m)) Filter.atTop (nhds 1)) :
    Valued.v (z : v3.adicCompletion MyF) = 1 := by
  have helper : ∀ u : (v3.adicCompletion MyF)ˣ,
      Filter.Tendsto (fun m : ℕ => u ^ (k * ℓ ^ m)) Filter.atTop (nhds 1) →
      ¬ Valued.v (u : v3.adicCompletion MyF) < 1 := by
    intro u hut hlt
    have hev := (Filter.tendsto_iff_forall_eventually_mem.mp hut) Wset (Wset_isOpen.mem_nhds one_mem_Wset)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m, hm⟩ := hev
    have hW := hm m le_rfl
    change Valued.v (((u ^ (k * ℓ ^ m) : _) : v3.adicCompletion MyF) - 1) < 1 at hW
    have hpow_lt : Valued.v ((u : v3.adicCompletion MyF) ^ (k * ℓ ^ m)) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hlt (mul_pos hk (pow_pos hℓ.pos m)).ne'
    have h1_lt : Valued.v (1 : v3.adicCompletion MyF) < 1 := by
      have heq : (1 : v3.adicCompletion MyF) =
          (u : v3.adicCompletion MyF) ^ (k * ℓ ^ m) -
            (((u ^ (k * ℓ ^ m) : _) : v3.adicCompletion MyF) - 1) := by
        push_cast; ring
      rw [heq]
      exact Valued.v.map_sub_lt hpow_lt hW
    simp at h1_lt
  rcases lt_trichotomy (Valued.v (z : v3.adicCompletion MyF)) 1 with hlt | heq | hgt
  · exact False.elim (helper z htend hlt)
  · exact heq
  · exfalso
    have htend_inv : Filter.Tendsto (fun m : ℕ => (z⁻¹) ^ (k * ℓ ^ m)) Filter.atTop (nhds 1) := by
      have h := (continuous_inv.tendsto (1 : (v3.adicCompletion MyF)ˣ)).comp htend
      simpa [Function.comp_def, inv_pow] using h
    have hlt_inv : Valued.v ((z⁻¹ : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) < 1 := by
      have hmul : Valued.v (z : v3.adicCompletion MyF) *
          Valued.v ((z⁻¹ : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) = 1 := by
        rw [← map_mul]; simp
      by_contra hge
      rw [not_lt] at hge
      have h1 : 1 < Valued.v (z : v3.adicCompletion MyF) *
          Valued.v ((z⁻¹ : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) := by
        calc (1 : WithZero (Multiplicative ℤ))
            < Valued.v (z : v3.adicCompletion MyF) := hgt
          _ = Valued.v (z : v3.adicCompletion MyF) * 1 := (mul_one _).symm
          _ ≤ Valued.v (z : v3.adicCompletion MyF) *
              Valued.v ((z⁻¹ : (v3.adicCompletion MyF)ˣ) : v3.adicCompletion MyF) :=
              mul_le_mul_of_nonneg_left hge zero_le
      rw [hmul] at h1
      exact lt_irrefl 1 h1
    exact helper (z⁻¹) htend_inv hlt_inv

noncomputable def ringToAdicInt (w : HeightOneSpectrum (𝓞 MyF)) :
    𝓞 MyF →+* w.adicCompletionIntegers MyF where
  toFun r := ⟨algebraMap (𝓞 MyF) (w.adicCompletion MyF) r, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, adicCompletion_valued_algebraMap_O]
    exact w.intValuation_le_one r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

noncomputable def unitToAdicInt (w : HeightOneSpectrum (𝓞 MyF)) :
    (𝓞 MyF)ˣ →* (w.adicCompletionIntegers MyF)ˣ :=
  Units.map (ringToAdicInt w).toMonoidHom

abbrev OffV3Idx : Type := {w : HeightOneSpectrum (𝓞 MyF) // w ≠ v3}

noncomputable def offV3Top
    (f : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) :
    RestrictedProduct (fun w : HeightOneSpectrum (𝓞 MyF) => w.adicCompletion MyF)
      (fun w => (w.adicCompletionIntegers MyF : Set (w.adicCompletion MyF)))
      (Filter.principal Set.univ) :=
  ⟨fun w => if h : w = v3 then (1 : w.adicCompletion MyF)
      else ((f ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF),
   Filter.eventually_principal.mpr fun w _ => by
     by_cases h : w = v3
     · simp [h, one_mem]
     · simp only [dif_neg h]
       exact (f ⟨w, h⟩).1.2⟩

lemma continuous_offV3Top : Continuous offV3Top := by
  have hcoe : Continuous (fun f : (Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) =>
      (offV3Top f : ∀ w : HeightOneSpectrum (𝓞 MyF), w.adicCompletion MyF)) := by
    refine continuous_pi fun w => ?_
    by_cases hw : w = v3
    · have heq : (fun f : (Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ) =>
          (offV3Top f : ∀ w' : HeightOneSpectrum (𝓞 MyF), w'.adicCompletion MyF) w) =
          fun _ => (1 : w.adicCompletion MyF) := by
        funext f; simp [offV3Top, hw]
      change Continuous (fun f : (Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ) =>
          (offV3Top f : ∀ w' : HeightOneSpectrum (𝓞 MyF), w'.adicCompletion MyF) w)
      rw [heq]
      exact continuous_const
    · have hfn : Continuous (fun f : (Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ) =>
          ((f ⟨w, hw⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF)) :=
        (continuous_subtype_val.comp Units.continuous_val).comp
          (continuous_apply (⟨w, hw⟩ : OffV3Idx))
      have heq : (fun f : (Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ) =>
          (offV3Top f : ∀ w' : HeightOneSpectrum (𝓞 MyF), w'.adicCompletion MyF) w) =
          fun f => ((f ⟨w, hw⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) := by
        funext f; simp [offV3Top, hw]
      change Continuous (fun f : (Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ) =>
          (offV3Top f : ∀ w' : HeightOneSpectrum (𝓞 MyF), w'.adicCompletion MyF) w)
      rw [heq]
      exact hfn
  rw [continuous_def]
  intro s hs
  have hle : Filter.principal Set.univ ≤ Filter.principal (Set.univ : Set (HeightOneSpectrum (𝓞 MyF))) := le_rfl
  have hs' := isOpen_iSup_iff.mp (isOpen_iSup_iff.mp hs Set.univ) hle
  rw [isOpen_coinduced, isOpen_induced_iff] at hs'
  obtain ⟨t, ht, hts⟩ := hs'
  have heq : offV3Top ⁻¹' s = (fun f => (offV3Top f : ∀ w : HeightOneSpectrum (𝓞 MyF), w.adicCompletion MyF)) ⁻¹' t := by
    ext f
    change RestrictedProduct.inclusion _ _ hle (offV3Top f) ∈ s ↔
      (offV3Top f : ∀ w : HeightOneSpectrum (𝓞 MyF), w.adicCompletion MyF) ∈ t
    rw [← Set.mem_preimage, ← hts]
    rfl
  rw [heq]
  exact ht.preimage hcoe

lemma cofinite_le_principal_univ :
    (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 MyF))) ≤ Filter.principal Set.univ := by
  rw [Filter.principal_univ]
  exact le_top

noncomputable def offV3Fin (f : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) :
    FiniteAdeleRing (𝓞 MyF) MyF :=
  RestrictedProduct.inclusion (fun w : HeightOneSpectrum (𝓞 MyF) => w.adicCompletion MyF)
    (fun w => (w.adicCompletionIntegers MyF : Set (w.adicCompletion MyF)))
    cofinite_le_principal_univ (offV3Top f)

lemma continuous_offV3Fin : Continuous offV3Fin :=
  (RestrictedProduct.continuous_inclusion cofinite_le_principal_univ).comp continuous_offV3Top

lemma offV3Fin_apply (f : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ)
    (w : HeightOneSpectrum (𝓞 MyF)) :
    offV3Fin f w = if h : w = v3 then (1 : w.adicCompletion MyF)
      else ((f ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) :=
  rfl

noncomputable def offV3Idele :
    (Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) →* (AdeleRing (𝓞 MyF) MyF)ˣ where
  toFun f := MulEquiv.prodUnits.symm
    (1, Units.mk (offV3Fin f) (offV3Fin f⁻¹)
      (by
        ext w
        change (offV3Fin f w).toCompletion * (offV3Fin f⁻¹ w).toCompletion = (1 : w.adicCompletion MyF).toCompletion
        by_cases h : w = v3
        · simp [offV3Fin_apply, h]
        · rw [offV3Fin_apply, offV3Fin_apply, dif_neg h, dif_neg h, Pi.inv_apply]
          have hmul : ((f ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) *
              (((f ⟨w, h⟩)⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletion MyF) = 1 := by
            exact_mod_cast Units.mul_inv (f ⟨w, h⟩)
          exact congrArg HeightOneSpectrum.adicCompletion.toCompletion hmul)
      (by
        ext w
        change (offV3Fin f⁻¹ w).toCompletion * (offV3Fin f w).toCompletion = (1 : w.adicCompletion MyF).toCompletion
        by_cases h : w = v3
        · simp [offV3Fin_apply, h]
        · rw [offV3Fin_apply, offV3Fin_apply, dif_neg h, dif_neg h, Pi.inv_apply]
          have hmul : (((f ⟨w, h⟩)⁻¹ : (w.adicCompletionIntegers MyF)ˣ) : w.adicCompletion MyF) *
              ((f ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) = 1 := by
            exact_mod_cast Units.inv_mul (f ⟨w, h⟩)
          exact congrArg HeightOneSpectrum.adicCompletion.toCompletion hmul))
  map_one' := by
    apply Units.ext
    apply Prod.ext
    · rfl
    · ext w
      change (offV3Fin 1 w).toCompletion = (1 : w.adicCompletion MyF).toCompletion
      by_cases h : w = v3 <;> simp [offV3Fin_apply, h]
  map_mul' f g := by
    apply Units.ext
    apply Prod.ext
    · exact (mul_one (1 : InfiniteAdeleRing MyF)).symm
    · ext w
      change (offV3Fin (f * g) w).toCompletion = (offV3Fin f w * offV3Fin g w).toCompletion
      by_cases h : w = v3
      · simp [offV3Fin_apply, h]
      · rw [offV3Fin_apply, offV3Fin_apply, offV3Fin_apply, dif_neg h, dif_neg h, dif_neg h, Pi.mul_apply]
        have hmul : (((f ⟨w, h⟩ * g ⟨w, h⟩ : (w.adicCompletionIntegers MyF)ˣ) :
            w.adicCompletionIntegers MyF) : w.adicCompletion MyF) =
            ((f ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) *
            ((g ⟨w, h⟩ : w.adicCompletionIntegers MyF) : w.adicCompletion MyF) := by
          push_cast; rfl
        exact congrArg HeightOneSpectrum.adicCompletion.toCompletion hmul

lemma continuous_offV3Idele : Continuous offV3Idele := by
  rw [Units.continuous_iff]
  refine ⟨continuous_const.prodMk continuous_offV3Fin, ?_⟩
  refine continuous_const.prodMk (continuous_offV3Fin.comp continuous_inv)

theorem disproof_proof :
    ¬ (∀ (F : Type) [Field F] [NumberField F]
      (v : HeightOneSpectrum (𝓞 F))
      (E : Type) [Field E] [Algebra (v.adicCompletion F) E]
      [FiniteDimensional (v.adicCompletion F) E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (χ : (v.adicCompletionIntegers F)ˣ →* Eˣ),
      Continuous χ →
      ∃ ε : ((AdeleRing (𝓞 F) F)ˣ ⧸ OMA.S_mo_233885.closedGlobalSubgroup F) →* Eˣ,
        Continuous ε ∧
          ∀ u : (v.adicCompletionIntegers F)ˣ,
            ε (QuotientGroup.mk (OMA.S_mo_233885.localUnitToIdele F v u)) = χ u) := by
  intro hmain
  let E := v3.adicCompletion MyF
  let χ : (v3.adicCompletionIntegers MyF)ˣ →* Eˣ :=
    Units.map (v3.adicCompletionIntegers MyF).subtype.toMonoidHom
  have hχ_cont : Continuous χ := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val.comp Units.continuous_val, ?_⟩
    exact continuous_subtype_val.comp (Units.continuous_val.comp continuous_inv)
  obtain ⟨ε, hε_cont, hε_ext⟩ := hmain MyF v3 E χ hχ_cont
  let ψ : (Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) →* Eˣ :=
    ε.comp ((QuotientGroup.mk' (OMA.S_mo_233885.closedGlobalSubgroup MyF)).comp offV3Idele)
  have hψ_cont : Continuous ψ :=
    hε_cont.comp (continuous_quot_mk.comp continuous_offV3Idele)
  have h1_mem : (1 : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ) ∈ ψ ⁻¹' Wset := by
    simpa [Set.mem_preimage, map_one] using one_mem_Wset
  have hopen : IsOpen (ψ ⁻¹' Wset) := Wset_isOpen.preimage hψ_cont
  rw [isOpen_pi_iff] at hopen
  obtain ⟨S, T, hTU, hST⟩ := hopen 1 h1_mem
  have hS_triv : ∀ w : OffV3Idx, w ∉ S →
      ∀ y : (w.1.adicCompletionIntegers MyF)ˣ, ψ (Pi.mulSingle w y) = 1 := by
    intro w hwS y
    have hmem : Pi.mulSingle w y ∈ (S : Set OffV3Idx).pi T := by
      intro w' hw'S
      have hne : w' ≠ w := fun heq => hwS (heq ▸ hw'S)
      rw [Pi.mulSingle_eq_of_ne hne]
      exact (hTU w' hw'S).2
    have hW : ψ (Pi.mulSingle w y) ∈ Wset := hST hmem
    have htend : Filter.Tendsto (fun m : ℕ =>
        ψ (Pi.mulSingle w y) ^ (kExp w.1 * charPrime w.1 ^ m)) Filter.atTop (nhds 1) := by
      have ht := tendsto_pow_charPrime w.1 y
      have h1 : (fun m : ℕ => ψ (Pi.mulSingle w y) ^ (kExp w.1 * charPrime w.1 ^ m)) =
          (fun m : ℕ => ψ (Pi.mulSingle w ((y ^ kExp w.1) ^ (charPrime w.1 ^ m)))) := by
        funext m
        simp only [← map_pow, Pi.mulSingle_pow, pow_mul]
      rw [h1]
      have hcont_single : Continuous (fun u : (w.1.adicCompletionIntegers MyF)ˣ =>
          (Pi.mulSingle w u : Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ)) := by
        refine continuous_pi fun w' => ?_
        by_cases h : w' = w
        · subst h
          simp only [Pi.mulSingle_eq_same]
          exact continuous_id
        · simp only [Pi.mulSingle_eq_of_ne h]
          exact continuous_const
      simpa [Function.comp_def] using ((hψ_cont.comp hcont_single).tendsto 1).comp ht
    exact eq_one_of_mem_Wset_of_tendsto (kExp_pos w.1) (charPrime_prime w.1)
      (charPrime_ne_three w.2) hW htend
  have htail_triv : ∀ f : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ,
      (∀ w ∈ S, f w = 1) → ψ f = 1 := by
    intro f hfS
    have hclosed : IsClosed {g : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ | ψ g = 1} :=
      isClosed_singleton.preimage hψ_cont
    have hmem_cl : f ∈ closure {g : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ | ψ g = 1} := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨I, hIfin, V, hV, hIV⟩ := hU
      let g : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ := fun w => if w ∈ I then f w else 1
      refine ⟨g, hIV fun w hwI => by simp [g, hwI, mem_of_mem_nhds (hV w)], ?_⟩
      have hg_prod : g = ∏ w ∈ hIfin.toFinset, Pi.mulSingle w (g w) := by
        ext w
        rw [Finset.prod_apply]
        by_cases hwI : w ∈ I
        · have hwF : w ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hwI
          rw [Finset.prod_eq_single w (fun w' _ hne => by simp [hne]) (fun h => absurd hwF h)]
          simp [g, hwI]
        · have hwF : w ∉ hIfin.toFinset := fun h => hwI (hIfin.mem_toFinset.mp h)
          rw [Finset.prod_eq_one fun w' hw' => by
            have hne : w ≠ w' := fun heq => hwF (heq ▸ hw')
            simp [hne]]
          simp [g, hwI]
      change ψ g = 1
      rw [hg_prod, map_prod]
      refine Finset.prod_eq_one fun w _ => ?_
      by_cases hwS : w ∈ S
      · simp [g, hfS w hwS]
      · exact hS_triv w hwS (g w)
    rw [hclosed.closure_eq] at hmem_cl
    exact hmem_cl
  let D : ℕ := kExp v3 * ∏ w ∈ S, kExp w.1
  have hD_pos : 0 < D :=
    mul_pos (kExp_pos v3) (Finset.prod_pos fun w _ => kExp_pos w.1)
  let uD_O : (𝓞 MyF)ˣ := u0O ^ D
  let f_all : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ := fun w => unitToAdicInt w.1 uD_O
  let f_tail : Π w : OffV3Idx, (w.1.adicCompletionIntegers MyF)ˣ := fun w => if w ∈ S then 1 else f_all w
  have hf_split : f_all = (∏ w ∈ S, Pi.mulSingle w (f_all w)) * f_tail := by
    ext w
    rw [Pi.mul_apply, Finset.prod_apply]
    by_cases hwS : w ∈ S
    · rw [Finset.prod_eq_single w (fun w' _ hne => by simp [hne]) (fun h => absurd hwS h)]
      simp [f_tail, hwS]
    · rw [Finset.prod_eq_one fun w' hw' => by
        have hne : w ≠ w' := fun heq => hwS (heq ▸ hw')
        simp [hne]]
      simp [f_tail, hwS]
  have hS_kill : ∀ w ∈ S, ψ (Pi.mulSingle w (f_all w)) = 1 := by
    intro w hwS
    let u_w := unitToAdicInt w.1 u0O
    have hf_eq : f_all w = u_w ^ D := by simp [f_all, u_w, uD_O, map_pow]
    rw [hf_eq, Pi.mulSingle_pow, map_pow]
    let z : Eˣ := ψ (Pi.mulSingle w u_w)
    have htend : Filter.Tendsto (fun m : ℕ => z ^ (kExp w.1 * charPrime w.1 ^ m)) Filter.atTop (nhds 1) := by
      have ht := tendsto_pow_charPrime w.1 u_w
      have h1 : (fun m : ℕ => z ^ (kExp w.1 * charPrime w.1 ^ m)) =
          (fun m : ℕ => ψ (Pi.mulSingle w ((u_w ^ kExp w.1) ^ (charPrime w.1 ^ m)))) := by
        funext m
        simp only [z, ← map_pow, Pi.mulSingle_pow, pow_mul]
      rw [h1]
      have hcont_single : Continuous (fun u : (w.1.adicCompletionIntegers MyF)ˣ =>
          (Pi.mulSingle w u : Π w' : OffV3Idx, (w'.1.adicCompletionIntegers MyF)ˣ)) := by
        refine continuous_pi fun w' => ?_
        by_cases h : w' = w
        · subst h; simp only [Pi.mulSingle_eq_same]; exact continuous_id
        · simp only [Pi.mulSingle_eq_of_ne h]; exact continuous_const
      simpa [Function.comp_def] using ((hψ_cont.comp hcont_single).tendsto 1).comp ht
    have hz_val : Valued.v (z : E) = 1 :=
      exists_bounded_valued_of_tendsto_one (kExp_pos w.1) (charPrime_prime w.1) htend
    have hzinv_val : Valued.v ((z⁻¹ : Eˣ) : E) = 1 := by
      have hmul : Valued.v (z : E) * Valued.v ((z⁻¹ : Eˣ) : E) = 1 := by
        rw [← map_mul]; simp
      simpa [hz_val] using hmul
    let zO : (v3.adicCompletionIntegers MyF)ˣ :=
      ⟨⟨(z : E), (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 MyF) MyF v3).mpr hz_val.le⟩,
       ⟨((z⁻¹ : Eˣ) : E), (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 MyF) MyF v3).mpr hzinv_val.le⟩,
       Subtype.ext (Units.mul_inv z), Subtype.ext (Units.inv_mul z)⟩
    have hzO_eq : ((zO : v3.adicCompletionIntegers MyF) : E) = (z : E) := rfl
    have hzO_mem : z ^ kExp v3 ∈ Wset := by
      have hlt := completion_unit_pow_kExp_sub_one_lt v3 zO
      rw [hzO_eq] at hlt
      exact hlt
    have htend_k : Filter.Tendsto (fun m : ℕ => (z ^ kExp v3) ^ (kExp w.1 * charPrime w.1 ^ m))
        Filter.atTop (nhds 1) := by
      have hcont_pow : Continuous (fun u : Eˣ => u ^ kExp v3) := continuous_pow _
      have h1 := (hcont_pow.tendsto 1).comp htend
      convert h1 using 1
      · funext m
        simp only [Function.comp_def, ← pow_mul]
        congr 1
        ring
      · simp
    have hzk1 : z ^ kExp v3 = 1 :=
      eq_one_of_mem_Wset_of_tendsto (kExp_pos w.1) (charPrime_prime w.1)
        (charPrime_ne_three w.2) hzO_mem htend_k
    have hD_eq : D = kExp v3 * (∏ w' ∈ S, kExp w'.1) := rfl
    rw [hD_eq, pow_mul, hzk1, one_pow]
  have hψ_f_all : ψ f_all = 1 := by
    rw [hf_split, map_mul, map_prod]
    rw [Finset.prod_eq_one hS_kill, htail_triv f_tail (fun w hwS => by simp [f_tail, hwS]), one_mul]
  let diag_uD : (AdeleRing (𝓞 MyF) MyF)ˣ :=
    Units.map (algebraMap MyF (AdeleRing (𝓞 MyF) MyF)).toMonoidHom
      (Units.mk0 (uD_O : 𝓞 MyF) (Subtype.coe_injective.ne (Units.ne_zero uD_O)))
  let inf_uD : (InfiniteAdeleRing MyF)ˣ := u0Inf ^ D
  have hprod_eq : offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) =
      diag_uD * OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) := by
    apply Units.ext
    apply Prod.ext
    · have hinf1 : (inf_uD : InfiniteAdeleRing MyF) =
          algebraMap MyF (InfiniteAdeleRing MyF) (uD_O : 𝓞 MyF) := by
        simp [inf_uD, u0Inf, uD_O, u0F]
      have ho1 : (offV3Idele f_all : AdeleRing (𝓞 MyF) MyF).1 = 1 := rfl
      have hl1 : (OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) : AdeleRing (𝓞 MyF) MyF).1 = 1 := rfl
      have hinf_lhs : ((offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) :
          (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).1 = 1 := by
        change (offV3Idele f_all : AdeleRing (𝓞 MyF) MyF).1 *
            (OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) : AdeleRing (𝓞 MyF) MyF).1 = 1
        rw [ho1, hl1, mul_one]
      have hinf_rhs : ((diag_uD * OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) :
          (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).1 = 1 := by
        change (diag_uD : AdeleRing (𝓞 MyF) MyF).1 *
            (OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) : AdeleRing (𝓞 MyF) MyF).1 = 1
        have hd1 : (diag_uD : AdeleRing (𝓞 MyF) MyF).1 = (inf_uD : InfiniteAdeleRing MyF) := by
          rw [hinf1]; rfl
        have hi1 : (OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) : AdeleRing (𝓞 MyF) MyF).1 =
            ((inf_uD⁻¹ : (InfiniteAdeleRing MyF)ˣ) : InfiniteAdeleRing MyF) := rfl
        rw [hd1, hi1]
        exact_mod_cast Units.mul_inv inf_uD
      exact hinf_lhs.trans hinf_rhs.symm
    · ext w
      have hinf_2_one : ∀ w' : HeightOneSpectrum (𝓞 MyF),
          ((OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) : AdeleRing (𝓞 MyF) MyF).2 w') = 1 :=
        fun _ => rfl
      have hdiag_2 : ∀ w' : HeightOneSpectrum (𝓞 MyF),
          ((diag_uD : AdeleRing (𝓞 MyF) MyF).2 w') = algebraMap (𝓞 MyF) (w'.adicCompletion MyF) uD_O :=
        fun w' => (IsScalarTower.algebraMap_apply (𝓞 MyF) MyF (w'.adicCompletion MyF) uD_O).symm
      have hloc_v3 : ((OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) :
          AdeleRing (𝓞 MyF) MyF).2 v3) =
          algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (uD_O : 𝓞 MyF) := by
        let _ := Classical.decEq (HeightOneSpectrum (𝓞 MyF))
        change Pi.mulSingle v3 (algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (uD_O : 𝓞 MyF)) v3 = _
        exact Pi.mulSingle_eq_same v3 _
      have hloc_ne : ∀ w' : HeightOneSpectrum (𝓞 MyF), w' ≠ v3 →
          ((OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) :
            AdeleRing (𝓞 MyF) MyF).2 w') = 1 := by
        intro w' hw'
        let _ := Classical.decEq (HeightOneSpectrum (𝓞 MyF))
        change Pi.mulSingle v3 (algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (uD_O : 𝓞 MyF)) w' = 1
        exact Pi.mulSingle_eq_of_ne hw' _
      by_cases hw : w = v3
      · subst hw
        have hlhs : ((offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) :
            (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).2 v3 =
            algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (uD_O : 𝓞 MyF) := by
          change (offV3Fin f_all v3) *
              ((OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) : AdeleRing (𝓞 MyF) MyF).2 v3) = _
          rw [offV3Fin_apply, dif_pos rfl, one_mul, hloc_v3]
        have hrhs : ((diag_uD * OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) :
            (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).2 v3 =
            algebraMap (𝓞 MyF) (v3.adicCompletion MyF) (uD_O : 𝓞 MyF) := by
          change ((diag_uD : AdeleRing (𝓞 MyF) MyF).2 v3) *
              ((OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) : AdeleRing (𝓞 MyF) MyF).2 v3) = _
          rw [hdiag_2 v3, hinf_2_one v3, mul_one]
        exact congrArg HeightOneSpectrum.adicCompletion.toCompletion (hlhs.trans hrhs.symm)
      · have hlhs : ((offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) :
            (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).2 w =
            algebraMap (𝓞 MyF) (w.adicCompletion MyF) (uD_O : 𝓞 MyF) := by
          change (offV3Fin f_all w) *
              ((OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) : AdeleRing (𝓞 MyF) MyF).2 w) = _
          rw [offV3Fin_apply, dif_neg hw, hloc_ne w hw, mul_one]
          rfl
        have hrhs : ((diag_uD * OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) :
            (AdeleRing (𝓞 MyF) MyF)ˣ) : AdeleRing (𝓞 MyF) MyF).2 w =
            algebraMap (𝓞 MyF) (w.adicCompletion MyF) (uD_O : 𝓞 MyF) := by
          change ((diag_uD : AdeleRing (𝓞 MyF) MyF).2 w) *
              ((OMA.S_mo_233885.infToIdele MyF (inf_uD⁻¹) : AdeleRing (𝓞 MyF) MyF).2 w) = _
          rw [hdiag_2 w, hinf_2_one w, mul_one]
        exact congrArg HeightOneSpectrum.adicCompletion.toCompletion (hlhs.trans hrhs.symm)
  have hmem_closed : offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O) ∈
      OMA.S_mo_233885.closedGlobalSubgroup MyF := by
    rw [hprod_eq]
    apply Subgroup.le_topologicalClosure _
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ?_)
    refine ⟨inf_uD⁻¹, ?_, rfl⟩
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ u0Inf_mem_connectedComponentOfOne D)
  have hq1 : QuotientGroup.mk (offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O)) =
      (1 : (AdeleRing (𝓞 MyF) MyF)ˣ ⧸ OMA.S_mo_233885.closedGlobalSubgroup MyF) :=
    (QuotientGroup.eq_one_iff _).mpr hmem_closed
  have hε1 : ε (QuotientGroup.mk (offV3Idele f_all * OMA.S_mo_233885.localUnitToIdele MyF v3 (unitToAdicInt v3 uD_O))) = 1 := by
    rw [hq1, map_one]
  rw [QuotientGroup.mk_mul, map_mul, show ε (QuotientGroup.mk (offV3Idele f_all)) = ψ f_all from rfl,
    hψ_f_all, one_mul, hε_ext] at hε1
  have hval_eq : algebraMap MyF E (u0F ^ D) = 1 := by
    have h := congrArg (fun u : Eˣ => (u : E)) hε1
    have huD_eq : ((unitToAdicInt v3 uD_O : v3.adicCompletionIntegers MyF) : E) =
        algebraMap MyF E (u0F ^ D) := by
      change algebraMap (𝓞 MyF) E (uD_O : 𝓞 MyF) = algebraMap MyF E (u0F ^ D)
      rw [IsScalarTower.algebraMap_apply (𝓞 MyF) MyF E]
      congr 1
    have hχ_eq : (χ (unitToAdicInt v3 uD_O) : E) =
        ((unitToAdicInt v3 uD_O : v3.adicCompletionIntegers MyF) : E) := rfl
    rw [hχ_eq, huD_eq] at h
    exact h
  have hu1 : u0F ^ D = 1 := (RingHom.injective (algebraMap MyF E)).eq_iff.mp (hval_eq.trans (map_one _).symm)
  exact u0F_pow_ne_one hD_pos hu1

end Disproof

end OMA.P_mo_233885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233885.main) :=
  OMA.P_mo_233885.disproof_proof
