import OMAStatements.S_mo_179602


namespace OMA.P_mo_179602

open Polynomial NumberField

noncomputable def P_int : ℤ[X] := X ^ 4 + 229 * X ^ 2 + 229
noncomputable def P : ℚ[X] := X ^ 4 + 229 * X ^ 2 + 229

lemma P_int_map : P_int.map (Int.castRingHom ℚ) = P := by
  simp only [P_int, P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]

lemma P_int_monic : P_int.Monic := by
  unfold P_int
  monicity!

lemma P_int_natDegree : P_int.natDegree = 4 := by
  unfold P_int
  compute_degree!

lemma P_natDegree : P.natDegree = 4 := by
  unfold P
  compute_degree!

lemma P_monic : P.Monic := by
  unfold P
  monicity!

lemma P_irreducible : Irreducible P := by
  have hp : Nat.Prime 229 := by norm_num
  have hpi : Prime (229 : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hP_prime : (Ideal.span {(229 : ℤ)}).IsPrime :=
    Ideal.span_singleton_prime (by norm_num) |>.mpr hpi
  have h_eis : Irreducible P_int := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [P_int_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      have hdeg : P_int.degree = (4 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree P_int_monic.ne_zero, P_int_natDegree]
      rw [hdeg] at hn
      have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [P_int]
    · rw [Polynomial.degree_eq_natDegree P_int_monic.ne_zero, P_int_natDegree]
      norm_num
    · rw [pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
      simp only [P_int, coeff_add, coeff_X_pow]
      norm_num
    · exact P_int_monic.isPrimitive
  rw [← P_int_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    P_int_monic.isPrimitive).mp h_eis

instance : Fact (Irreducible P) := ⟨P_irreducible⟩

abbrev K : Type := AdjoinRoot P

noncomputable def θ : K := AdjoinRoot.root P

lemma hθ : θ ^ 4 + 229 * θ ^ 2 + 229 = 0 := by
  have h0 : aeval (AdjoinRoot.root P) P = AdjoinRoot.mk P P := AdjoinRoot.aeval_eq P
  rw [AdjoinRoot.mk_self] at h0
  change aeval θ P = 0 at h0
  simp only [P, map_add, map_pow, map_mul, aeval_X, map_ofNat] at h0
  exact h0

lemma K_finrank : Module.finrank ℚ K = 4 := by
  rw [(AdjoinRoot.powerBasis P_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim, P_natDegree]

instance : FiniteDimensional ℚ K :=
  Module.finite_of_finrank_pos (by rw [K_finrank]; norm_num)

instance : NumberField K where

noncomputable def s : K := -(2 * θ ^ 2 + 229) / 15

lemma hs2 : s ^ 2 = 229 := by
  unfold s
  linear_combination 4 / 225 * hθ

noncomputable def σ_val : K := (θ ^ 3 + 227 * θ) / 15

lemma hσ_val_root : P.aeval σ_val = 0 := by
  simp only [P, map_add, map_pow, map_mul, aeval_X, map_ofNat]
  unfold σ_val
  linear_combination (θ ^ 8 / 50625 + 679 * θ ^ 6 / 50625 + 153454 * θ ^ 4 / 50625 + 51304 * θ ^ 2 / 225 + 1) * hθ

lemma hσ_val_sq_sum : θ ^ 2 + σ_val ^ 2 = -229 := by
  unfold σ_val
  linear_combination (θ ^ 2 / 225 + 1) * hθ

lemma hσ_val_sq_mul : θ ^ 2 * σ_val ^ 2 = 229 := by
  unfold σ_val
  linear_combination (θ ^ 4 / 225 + θ ^ 2 - 1) * hθ

noncomputable def σ_hom : K →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ K) σ_val (by
    simpa [Polynomial.aeval_def] using hσ_val_root)

lemma σ_hom_θ : σ_hom θ = σ_val := AdjoinRoot.liftAlgHom_root _ _ _ _

lemma σ_hom_sq_θ : σ_hom (σ_hom θ) = -θ := by
  rw [σ_hom_θ]
  unfold σ_val
  simp only [map_div₀, map_add, map_pow, map_mul, map_ofNat, σ_hom_θ]
  unfold σ_val
  linear_combination (θ ^ 5 / 50625 + 452 * θ ^ 3 / 50625 + 226 * θ / 225) * hθ

lemma σ_hom_four_θ : σ_hom (σ_hom (σ_hom (σ_hom θ))) = θ := by
  calc σ_hom (σ_hom (σ_hom (σ_hom θ)))
      = σ_hom (σ_hom (-θ)) := by rw [σ_hom_sq_θ]
    _ = -(σ_hom (σ_hom θ)) := by rw [map_neg, map_neg]
    _ = -(-θ) := by rw [σ_hom_sq_θ]
    _ = θ := neg_neg θ

lemma σ_hom_four : σ_hom.comp (σ_hom.comp (σ_hom.comp σ_hom)) = AlgHom.id ℚ K := by
  apply AdjoinRoot.algHom_ext
  exact σ_hom_four_θ

noncomputable def σ : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom σ_hom (σ_hom.comp (σ_hom.comp σ_hom))
    σ_hom_four σ_hom_four

lemma σ_θ : σ θ = σ_val := σ_hom_θ
lemma σ_sq_θ : (σ ^ 2) θ = -θ := by
  change σ_hom (σ_hom θ) = -θ
  exact σ_hom_sq_θ

lemma P_splits_K : (P.map (algebraMap ℚ K)).Splits := by
  have hfac : P.map (algebraMap ℚ K) =
      (X - C θ) * (X + C θ) * (X - C σ_val) * (X + C σ_val) := by
    have h1 : (X - C θ) * (X + C θ) * (X - C σ_val) * (X + C σ_val) =
        X ^ 4 - C (θ ^ 2 + σ_val ^ 2) * X ^ 2 + C (θ ^ 2 * σ_val ^ 2) := by
      simp only [map_pow, map_add, map_mul]
      ring
    rw [h1, hσ_val_sq_sum, hσ_val_sq_mul]
    simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_ofNat, map_neg, Polynomial.C_ofNat]
    ring
  rw [hfac]
  exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_add_C _)).mul
    (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_add_C _)

lemma aeval_mem_adjoin_θ (p : ℚ[X]) : aeval θ p ∈ Algebra.adjoin ℚ {θ} := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ θ) n)

lemma K_isGalois : IsGalois ℚ K := by
  have hsplit : Polynomial.IsSplittingField ℚ K P := by
    refine ⟨P_splits_K, ?_⟩
    rw [eq_top_iff]
    intro x _
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : θ ∈ P.rootSet K := by
        rw [mem_rootSet_of_ne P_irreducible.ne_zero]
        simp only [P, map_add, map_pow, map_mul, aeval_X, map_ofNat]
        exact hθ
      have hsub : Algebra.adjoin ℚ (P.rootSet K) ≥ Algebra.adjoin ℚ {θ} :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem)
      apply hsub
      change (AdjoinRoot.mk P p) ∈ Algebra.adjoin ℚ {θ}
      rw [← AdjoinRoot.aeval_eq p]
      exact aeval_mem_adjoin_θ p
  exact IsGalois.of_separable_splitting_field (P_irreducible.separable)

lemma σ_generates : Subgroup.zpowers σ = ⊤ := by
  have := K_isGalois
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, K_finrank]
  have h4 : σ ^ 4 = 1 := by
    ext x
    change σ (σ (σ (σ x))) = x
    exact AlgHom.congr_fun σ_hom_four x
  have hθ_ne : θ ≠ 0 := by
    intro h0
    have := hθ
    rw [h0] at this
    norm_num at this
  have h2 : σ ^ 2 ≠ 1 := by
    intro h
    have hpt := AlgEquiv.congr_fun h θ
    rw [σ_sq_θ, AlgEquiv.one_apply] at hpt
    apply hθ_ne
    linear_combination -1 / 2 * hpt
  have h1 : σ ≠ 1 := by
    intro h
    apply h2
    rw [h, one_pow]
  have h3 : σ ^ 3 ≠ 1 := by
    intro h
    have hinv : σ = σ ^ 4 * (σ ^ 3)⁻¹ := by group
    rw [h4, h] at hinv
    simp only [mul_one, inv_one] at hinv
    exact h1 hinv
  have hord : orderOf σ = 4 := orderOf_eq_iff (by norm_num) |>.mpr ⟨h4, fun m hm0 hm4 => by
    interval_cases m
    · exact h1
    · exact h2
    · exact h3⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]

lemma K_isTotallyComplex : IsTotallyComplex K := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isComplex_iff]
  intro hreal
  set φ := v.embedding
  have hφs : (φ s) ^ 2 = 229 := by
    have := congr_arg φ hs2
    simpa [map_pow, map_ofNat] using this
  have hφθ : 2 * (φ θ) ^ 2 + 229 = -15 * φ s := by
    have h0 : 2 * θ ^ 2 + 229 = -15 * s := by
      unfold s
      ring
    have := congr_arg φ h0
    simpa [map_add, map_mul, map_pow, map_neg, map_ofNat] using this
  have hre : ∃ r : ℝ, φ θ = (r : ℂ) := by
    rw [NumberField.ComplexEmbedding.isReal_iff] at hreal
    refine ⟨(φ θ).re, ?_⟩
    have hconj : star (φ θ) = φ θ := DFunLike.congr_fun hreal θ
    have him0 : (star (φ θ)).im = (φ θ).im := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him0
    have him : (φ θ).im = 0 := by linarith
    exact Complex.ext rfl him
  rcases hre with ⟨r, hr⟩
  have hre_s : ∃ t : ℝ, φ s = (t : ℂ) := by
    have hs_eq : s = -(2 * θ ^ 2 + 229) / 15 := rfl
    rw [hs_eq]
    refine ⟨-(2 * r ^ 2 + 229) / 15, ?_⟩
    simp only [map_div₀, map_neg, map_add, map_mul, map_pow, map_ofNat, hr]
    push_cast
    ring
  rcases hre_s with ⟨t, ht⟩
  have ht2 : t ^ 2 = 229 := by
    have h := hφs
    rw [ht] at h
    exact_mod_cast h
  have hr2 : 2 * r ^ 2 + 229 = -15 * t := by
    have h := hφθ
    rw [hr, ht] at h
    exact_mod_cast h
  have hpos : (2 * r ^ 2 + 229) ^ 2 = (-15 * t) ^ 2 := by rw [hr2]
  nlinarith [sq_nonneg r]

noncomputable def K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ {s}

lemma hs_not_rat : s ∉ (algebraMap ℚ K).range := by
  rintro ⟨q, hq⟩
  have hq2 : q ^ 2 = 229 := by
    have h : (algebraMap ℚ K) (q ^ 2) = (algebraMap ℚ K) 229 := by
      simpa [map_pow, hq] using hs2
    exact (algebraMap ℚ K).injective h
  have hnum : (q.num : ℤ) ^ 2 = 229 * (q.den : ℤ) ^ 2 := by
    have : (q : ℚ) = q.num / q.den := (Rat.num_div_den q).symm
    rw [this] at hq2
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp at hq2
    rw [mul_comm] at hq2
    exact_mod_cast hq2
  have h229_dvd : (229 : ℤ) ∣ q.num ^ 2 := ⟨q.den ^ 2, hnum⟩
  have hp : Prime (229 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hd1 : (229 : ℤ) ∣ q.num := hp.dvd_of_dvd_pow h229_dvd
  rcases hd1 with ⟨k, hk⟩
  have hd2 : (229 : ℤ) ∣ (q.den : ℤ) ^ 2 := by
    rw [hk] at hnum
    have : (q.den : ℤ) ^ 2 = 229 * k ^ 2 := by linarith
    exact ⟨k ^ 2, this⟩
  have hd3 : (229 : ℤ) ∣ (q.den : ℤ) := hp.dvd_of_dvd_pow hd2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h229_n : 229 ∣ q.num.natAbs := by
    rw [← Int.natAbs_natCast 229]
    exact Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
  have h229_d : 229 ∣ q.den := Int.natCast_dvd.mp hd3
  have := Nat.dvd_gcd h229_n h229_d
  rw [hcop] at this
  norm_num at this

lemma K₀_basis (x : K) (hx : x ∈ K₀) : ∃ a b : ℚ, x = a + b * s := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx' hy' =>
    rcases hx' with ⟨a, b, rfl⟩
    rcases hy' with ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast; ring
  | mul x y _ _ hx' hy' =>
    rcases hx' with ⟨a, b, rfl⟩
    rcases hy' with ⟨c, d, rfl⟩
    refine ⟨a * c + 229 * b * d, a * d + b * c, ?_⟩
    push_cast
    linear_combination b * d * hs2
  | inv x _ hx' =>
    rcases hx' with ⟨a, b, rfl⟩
    by_cases h0 : (a : K) + (b : K) * s = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    · have hnorm : a ^ 2 - 229 * b ^ 2 ≠ 0 := by
        intro hn
        by_cases hb : b = 0
        · subst hb
          have ha : a = 0 := by nlinarith
          subst ha
          exact h0 (by simp)
        · have hsq : ((a / b : ℚ) : K) ^ 2 = s ^ 2 := by
            rw [hs2]
            have hq : (a / b) ^ 2 = 229 := by
              field_simp
              linarith
            exact_mod_cast hq
          have hfac : (s - (a / b : ℚ)) * (s + (a / b : ℚ)) = 0 := by
            linear_combination -hsq
          rcases mul_eq_zero.mp hfac with h | h
          · exact hs_not_rat ⟨a / b, (sub_eq_zero.mp h).symm⟩
          · exact hs_not_rat ⟨-(a / b), by
              rw [map_neg]
              exact (eq_neg_of_add_eq_zero_left h).symm⟩
      refine ⟨a / (a ^ 2 - 229 * b ^ 2), -b / (a ^ 2 - 229 * b ^ 2), ?_⟩
      apply inv_eq_of_mul_eq_one_left
      have hnormK : (a : K) ^ 2 - 229 * (b : K) ^ 2 ≠ 0 := by
        intro h
        apply hnorm
        apply (algebraMap ℚ K).injective
        push_cast
        simpa using h
      push_cast
      field_simp
      linear_combination -(b : K) ^ 2 * hs2

lemma K₀_minpoly : minpoly ℚ s = X ^ 2 - C 229 := by
  symm
  apply minpoly.unique' ℚ s (by monicity!)
  · simp [hs2]
  · intro q hqdeg
    have hnat : (X ^ 2 - C (229 : ℚ)).natDegree = 2 := by compute_degree!
    have hne : X ^ 2 - C (229 : ℚ) ≠ 0 := by
      intro h
      have := congr_arg natDegree h
      rw [hnat] at this
      simp at this
    rw [Polynomial.degree_eq_natDegree hne, hnat] at hqdeg
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      have hq_nat : q.natDegree ≤ 1 := by
        rw [Polynomial.degree_eq_natDegree hq0] at hqdeg
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hqdeg)
      have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
      intro haev
      rw [hq_eq] at haev
      have haev' : (q.coeff 0 : K) + (q.coeff 1 : K) * s = 0 := by
        simpa [map_add, map_mul, aeval_X, mul_comm s] using haev
      by_cases h1 : q.coeff 1 = 0
      · simp only [h1] at haev'
        have h0 : q.coeff 0 = 0 := (algebraMap ℚ K).injective (by simpa using haev')
        apply hq0
        rw [hq_eq, h0, h1]
        simp
      · apply hs_not_rat
        refine ⟨-q.coeff 0 / q.coeff 1, ?_⟩
        have h1K : ((q.coeff 1 : ℚ) : K) ≠ 0 := by
          intro h
          exact h1 (by simpa using h)
        rw [show (algebraMap ℚ K) (-q.coeff 0 / q.coeff 1) =
            -((q.coeff 0 : ℚ) : K) / ((q.coeff 1 : ℚ) : K) from by simp]
        symm
        apply eq_div_of_mul_eq h1K
        linear_combination haev'

lemma K₀_finrank : Module.finrank ℚ K₀ = 2 := by
  rw [K₀, IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ s), K₀_minpoly]
  compute_degree!

lemma K₀_isTotallyReal : IsTotallyReal K₀ := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  set φ := v.embedding
  let s₀ : K₀ := ⟨s, IntermediateField.subset_adjoin ℚ {s} rfl⟩
  have hs₀2 : s₀ ^ 2 = 229 := Subtype.ext hs2
  have hφs₀ : (φ s₀) ^ 2 = 229 := by
    have := congr_arg φ hs₀2
    simpa [map_pow, map_ofNat] using this
  have him_s₀ : (φ s₀).im = 0 := by
    have hfac : (φ s₀ - (Real.sqrt 229 : ℂ)) * (φ s₀ + (Real.sqrt 229 : ℂ)) = 0 := by
      have h229 : ((Real.sqrt 229 : ℝ) : ℂ) ^ 2 = 229 := by
        norm_cast
        exact Real.sq_sqrt (by norm_num)
      linear_combination hφs₀ - h229
    rcases mul_eq_zero.mp hfac with h | h
    · have : φ s₀ = (Real.sqrt 229 : ℂ) := sub_eq_zero.mp h
      simp [this]
    · have : φ s₀ = -(Real.sqrt 229 : ℂ) := eq_neg_of_add_eq_zero_left h
      simp [this]
  ext x
  change star (φ x) = φ x
  have him_x : (φ x).im = 0 := by
    rcases K₀_basis x.1 x.2 with ⟨a, b, hx⟩
    have hx₀ : x = algebraMap ℚ K₀ a + algebraMap ℚ K₀ b * s₀ := Subtype.ext hx
    rw [hx₀, map_add, map_mul, show algebraMap ℚ K₀ a = (a : K₀) from rfl,
      show algebraMap ℚ K₀ b = (b : K₀) from rfl, map_ratCast, map_ratCast]
    simp [him_s₀]
  exact Complex.conj_eq_iff_im.mpr him_x

/-! ### Part 3: Galois group action on `𝓞 K` and norms of ideals -/

noncomputable def τO (τ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K :=
  NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv

noncomputable def σO : 𝓞 K ≃+* 𝓞 K := τO σ

lemma τO_apply_coe (τ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    ((τO τ x : 𝓞 K) : K) = τ (x : K) :=
  NumberField.RingOfIntegers.mapRingEquiv_apply τ.toRingEquiv x

lemma σO_toRingHom : σO.toRingHom = RingOfIntegers.mapRingHom σ.toRingHom := by
  ext x
  change ((τO σ x : 𝓞 K) : K) = ((RingOfIntegers.mapRingHom σ.toRingHom x : 𝓞 K) : K)
  rw [τO_apply_coe]
  rfl

lemma τO_one (x : 𝓞 K) : τO 1 x = x := by
  ext
  simp [τO_apply_coe]

lemma τO_mul (τ₁ τ₂ : K ≃ₐ[ℚ] K) (x : 𝓞 K) : τO (τ₁ * τ₂) x = τO τ₁ (τO τ₂ x) := by
  ext
  simp [τO_apply_coe, AlgEquiv.mul_apply]

lemma τO_inv_mul (τ : K ≃ₐ[ℚ] K) (x : 𝓞 K) : τO τ⁻¹ (τO τ x) = x := by
  rw [← τO_mul, inv_mul_cancel, τO_one]

lemma τO_mul_inv (τ : K ≃ₐ[ℚ] K) (x : 𝓞 K) : τO τ (τO τ⁻¹ x) = x := by
  rw [← τO_mul, mul_inv_cancel, τO_one]

instance instIsGalois_K : IsGalois ℚ K := K_isGalois

lemma Ideal.map_τO_mul (τ₁ τ₂ : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    Ideal.map (τO (τ₁ * τ₂)).toRingHom I =
      Ideal.map (τO τ₁).toRingHom (Ideal.map (τO τ₂).toRingHom I) := by
  have hrh : (τO (τ₁ * τ₂)).toRingHom = (τO τ₁).toRingHom.comp (τO τ₂).toRingHom :=
    RingHom.ext (fun x => τO_mul τ₁ τ₂ x)
  rw [Ideal.map_map, hrh]

lemma Ideal.map_τO_one (I : Ideal (𝓞 K)) :
    Ideal.map (τO 1).toRingHom I = I := by
  have hid : (τO 1).toRingHom = RingHom.id (𝓞 K) := RingHom.ext τO_one
  rw [hid, Ideal.map_id]

lemma AdjoinRoot_mk_eq_aeval (q : ℚ[X]) : AdjoinRoot.mk P q = Polynomial.aeval θ q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
    rfl

lemma K_algEquiv_ext {f g : K ≃ₐ[ℚ] K} (h : f θ = g θ) : f = g := by
  ext x
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [AdjoinRoot_mk_eq_aeval q]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial]
      rw [map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, map_pow, map_pow, h]

lemma σ_four : σ ^ 4 = 1 := by
  apply K_algEquiv_ext
  have h2 : (σ ^ 2) θ = -θ := σ_sq_θ
  have hpow : σ ^ 4 = σ ^ 2 * σ ^ 2 := by rw [← pow_add]
  rw [hpow]
  change (σ ^ 2) ((σ ^ 2) θ) = θ
  rw [h2, map_neg, h2, neg_neg]

noncomputable def gal_equiv : Fin 4 ≃ (K ≃ₐ[ℚ] K) := by
  refine Equiv.ofBijective (fun i : Fin 4 => σ ^ (i : ℕ)) ?_
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · intro τ
    have hmem : τ ∈ Subgroup.zpowers σ := by rw [σ_generates]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, rfl⟩
    have hr0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    have hr4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
    refine ⟨⟨(n % 4).toNat, by omega⟩, ?_⟩
    have hn : 4 * (n / 4) + n % 4 = n := by omega
    have hnat : ((n % 4).toNat : ℤ) = n % 4 := Int.toNat_of_nonneg hr0
    calc
      σ ^ (n % 4).toNat = σ ^ ((n % 4).toNat : ℤ) := (zpow_natCast σ _).symm
      _ = σ ^ (n % 4) := by rw [hnat]
      _ = (σ ^ (4 : ℤ)) ^ (n / 4) * σ ^ (n % 4) := by
        have : σ ^ (4 : ℤ) = 1 := by simpa using σ_four
        rw [this, one_zpow, one_mul]
      _ = σ ^ (4 * (n / 4) + n % 4) := by rw [← zpow_mul, ← zpow_add]
      _ = σ ^ n := by rw [hn]
  · have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 4 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := K), K_finrank]
    simp [hcard]

lemma prod_gal {M : Type*} [CommMonoid M] (f : (K ≃ₐ[ℚ] K) → M) :
    (∏ τ : K ≃ₐ[ℚ] K, f τ) = f 1 * f σ * f (σ ^ 2) * f (σ ^ 3) := by
  rw [← Equiv.prod_comp gal_equiv, Fin.prod_univ_four]
  simp only [gal_equiv, Equiv.ofBijective_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, mul_assoc]
  rfl

lemma norm_int_cast_K (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : K) = ∏ τ : K ≃ₐ[ℚ] K, τ (x : K) := by
  have h1 : Algebra.norm ℚ (algebraMap (𝓞 K) K x) = algebraMap ℤ ℚ (Algebra.norm ℤ x) :=
    Algebra.norm_localization ℤ (nonZeroDivisors ℤ) x
  have h2 := congr_arg (algebraMap ℚ K) h1
  rw [Algebra.norm_eq_prod_automorphisms ℚ (algebraMap (𝓞 K) K x)] at h2
  calc
    ((Algebra.norm ℤ x : ℤ) : K) = (algebraMap ℚ K) ((algebraMap ℤ ℚ) (Algebra.norm ℤ x)) := by
      simp
    _ = ∏ τ : K ≃ₐ[ℚ] K, τ (x : K) := h2.symm

lemma norm_int_eq_prod_τO (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : 𝓞 K) = ∏ τ : K ≃ₐ[ℚ] K, τO τ x := by
  ext
  have hcast : ((((Algebra.norm ℤ x : ℤ) : 𝓞 K) : K)) = ((Algebra.norm ℤ x : ℤ) : K) := by simp
  rw [hcast, norm_int_cast_K]
  change (∏ τ : K ≃ₐ[ℚ] K, τ (x : K)) = algebraMap (𝓞 K) K (∏ τ : K ≃ₐ[ℚ] K, τO τ x)
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => (τO_apply_coe τ x).symm

lemma absNorm_map_τO (τ : K ≃ₐ[ℚ] K) (J : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map (τO τ).toRingHom J) = Ideal.absNorm J := by
  let J' := Ideal.map (τO τ).toRingHom J
  have fwd_ker : ∀ a ∈ J, (Ideal.Quotient.mk J') ((τO τ).toRingHom a) = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have bwd_ker : ∀ a ∈ J', (Ideal.Quotient.mk J) ((τO τ⁻¹).toRingHom a) = 0 := by
    intro a ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have ha' := (Ideal.mem_map_iff_of_surjective (τO τ).toRingHom (τO τ).surjective).mp ha
    rcases ha' with ⟨b, hb, rfl⟩
    simpa [τO_inv_mul] using hb
  let f : 𝓞 K ⧸ J → 𝓞 K ⧸ J' :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk J').comp (τO τ).toRingHom) fwd_ker
  let g : 𝓞 K ⧸ J' → 𝓞 K ⧸ J :=
    Ideal.Quotient.lift J' ((Ideal.Quotient.mk J).comp (τO τ⁻¹).toRingHom) bwd_ker
  have eqv : 𝓞 K ⧸ J ≃ 𝓞 K ⧸ J' :=
    { toFun := f
      invFun := g
      left_inv := fun x => Quotient.inductionOn x fun a => by
        change g (f (Ideal.Quotient.mk J a)) = Ideal.Quotient.mk J a
        simp only [f, g, Ideal.Quotient.lift_mk, RingHom.comp_apply]
        exact congr_arg _ (τO_inv_mul τ a)
      right_inv := fun x => Quotient.inductionOn x fun a => by
        change f (g (Ideal.Quotient.mk J' a)) = Ideal.Quotient.mk J' a
        simp only [f, g, Ideal.Quotient.lift_mk, RingHom.comp_apply]
        exact congr_arg _ (τO_mul_inv τ a) }
  change Nat.card (𝓞 K ⧸ J') = Nat.card (𝓞 K ⧸ J)
  exact (Nat.card_congr eqv).symm

lemma absNorm_ne_one_of_ne_top {J : Ideal (𝓞 K)} (hJ : J ≠ ⊤) :
    Ideal.absNorm J ≠ 1 := by
  intro h1
  change Nat.card (𝓞 K ⧸ J) = 1 at h1
  have : Subsingleton (𝓞 K ⧸ J) := (Nat.card_eq_one_iff_unique.mp h1).1
  have h01 : (Ideal.Quotient.mk J 1 : 𝓞 K ⧸ J) = 0 := Subsingleton.elim _ _
  exact hJ (Ideal.eq_top_iff_one J |>.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h01))

noncomputable def galProd (P : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ∏ τ : K ≃ₐ[ℚ] K, Ideal.map (τO τ).toRingHom P

lemma galProd_isPrincipal (P : Ideal (𝓞 K)) (hP0 : P ≠ ⊥) (hPp : P.IsPrime) :
    Submodule.IsPrincipal (galProd P) := by
  have hPmax : P.IsMaximal := hPp.isMaximal hP0
  let p : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 K)) P
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  have hp0 : p ≠ ⊥ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hP0 with ⟨a, haP, ha0⟩
    have haK : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hnormQ : Algebra.norm ℚ (a : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr haK
    have hnormZ : Algebra.norm ℤ a ≠ 0 := by
      intro h0
      apply hnormQ
      have hloc : Algebra.norm ℚ (algebraMap (𝓞 K) K a) = algebraMap ℤ ℚ (Algebra.norm ℤ a) :=
        Algebra.norm_localization ℤ (nonZeroDivisors ℤ) a
      rw [h0, map_zero] at hloc
      exact hloc
    have hmem : Algebra.norm ℤ a ∈ p := by
      change ((Algebra.norm ℤ a : ℤ) : 𝓞 K) ∈ P
      rw [norm_int_eq_prod_τO a, prod_gal]
      have h1 : τO 1 a = a := τO_one a
      rw [h1, mul_assoc, mul_assoc]
      exact P.mul_mem_right _ haP
    intro hpbot
    rw [hpbot] at hmem
    exact hnormZ (Ideal.mem_bot.mp hmem)
  obtain ⟨q_int, hq_gen⟩ := IsPrincipalIdealRing.principal p
  have hq_span : p = Ideal.span {q_int} := by simpa only [Ideal.submodule_span_eq] using hq_gen
  have hq_int0 : q_int ≠ 0 := by
    intro h0
    apply hp0
    rw [hq_span, h0, Ideal.span_singleton_zero]
  have hq_int_prime : Prime q_int := by
    rw [← Ideal.span_singleton_prime hq_int0, ← hq_span]
    exact hp_prime
  let q : ℕ := q_int.natAbs
  have hq_prime : Nat.Prime q := Int.prime_iff_natAbs_prime.mp hq_int_prime
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hp_span : p = Ideal.span {(q : ℤ)} := by
    rw [hq_span, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs q_int
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp0
  let I₀ : Ideal (𝓞 K) := Ideal.span {((q : ℤ) : 𝓞 K)}
  have hI₀_ne_bot : I₀ ≠ ⊥ := by
    intro h0
    have hqK : (((q : ℤ) : 𝓞 K) : K) = 0 := by
      have : ((q : ℤ) : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by rw [← h0]; exact Ideal.subset_span rfl
      exact congr_arg Subtype.val (Ideal.mem_bot.mp this)
    have hqQ : (q : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using hqK)
    have hq_eq0 : q = 0 := by exact_mod_cast hqQ
    exact hq_prime.ne_zero hq_eq0
  have hq_norm : Ideal.absNorm I₀ = q ^ 4 := by
    rw [Ideal.absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ ((q : ℤ) : 𝓞 K) = (q : ℤ) ^ 4 := by
      have hK : ((Algebra.norm ℤ ((q : ℤ) : 𝓞 K) : ℤ) : K) = (((q : ℤ) ^ 4 : ℤ) : K) := by
        rw [norm_int_cast_K, prod_gal]
        simp only [Int.cast_pow, Int.cast_natCast, map_natCast]
        ring
      have hQ : ((Algebra.norm ℤ ((q : ℤ) : 𝓞 K) : ℤ) : ℚ) = (((q : ℤ) ^ 4 : ℤ) : ℚ) :=
        (algebraMap ℚ K).injective (by simpa using hK)
      exact Int.cast_injective hQ
    rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast]
  let S_p : Finset (Ideal (𝓞 K)) := Finset.univ.image (fun τ : K ≃ₐ[ℚ] K => Ideal.map (τO τ).toRingHom P)
  have hS_props : ∀ M ∈ S_p, M ≠ ⊥ ∧ M.IsMaximal ∧ M.IsPrime ∧ Prime M ∧
      Ideal.comap (algebraMap ℤ (𝓞 K)) M = p ∧ I₀ ≤ M ∧ Ideal.absNorm M = Ideal.absNorm P := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨τ, _, rfl⟩
    have hM0 : Ideal.map (τO τ).toRingHom P ≠ ⊥ := by
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hP0 with ⟨a, haP, ha0⟩
      intro hbot
      have hmem : τO τ a ∈ (⊥ : Ideal (𝓞 K)) := by
        rw [← hbot]; exact Ideal.mem_map_of_mem _ haP
      exact ha0 ((τO τ).injective (by simpa using Ideal.mem_bot.mp hmem))
    have hMmax : (Ideal.map (τO τ).toRingHom P).IsMaximal :=
      Ideal.map_isMaximal_of_equiv (τO τ) (hp := hPmax)
    have hMp : (Ideal.map (τO τ).toRingHom P).IsPrime := hMmax.isPrime
    have hMprime : Prime (Ideal.map (τO τ).toRingHom P) := Ideal.prime_of_isPrime hM0 hMp
    have hMcomap : Ideal.comap (algebraMap ℤ (𝓞 K)) (Ideal.map (τO τ).toRingHom P) = p := by
      ext k
      change (k : 𝓞 K) ∈ Ideal.map (τO τ).toRingHom P ↔ (k : 𝓞 K) ∈ P
      rw [Ideal.mem_map_iff_of_surjective (τO τ).toRingHom (τO τ).surjective]
      constructor
      · rintro ⟨y, hyP, hyk⟩
        have hy : y = (k : 𝓞 K) := (τO τ).injective (by simpa using hyk)
        rwa [← hy]
      · intro hk
        exact ⟨(k : 𝓞 K), hk, by simp⟩
    have hI₀M : I₀ ≤ Ideal.map (τO τ).toRingHom P := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) (Ideal.map (τO τ).toRingHom P)
      rw [hMcomap, hp_span]
      exact Ideal.subset_span rfl
    exact ⟨hM0, hMmax, hMp, hMprime, hMcomap, hI₀M, absNorm_map_τO τ P⟩
  have hS_trans : ∀ Q : Ideal (𝓞 K), Q ≠ ⊥ → Q.IsPrime → I₀ ≤ Q → Q ∈ S_p := by
    intro Q hQ0 hQp hIQ
    have hQmax : Q.IsMaximal := hQp.isMaximal hQ0
    have hQcomap : Ideal.comap (algebraMap ℤ (𝓞 K)) Q = p := by
      have hle : p ≤ Ideal.comap (algebraMap ℤ (𝓞 K)) Q := by
        rw [hp_span, Ideal.span_le, Set.singleton_subset_iff]
        exact hIQ (Ideal.subset_span rfl)
      have hnt : Ideal.comap (algebraMap ℤ (𝓞 K)) Q ≠ ⊤ := by
        intro htop
        have h1 : (1 : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) Q := by rw [htop]; trivial
        exact hQmax.ne_top ((Ideal.eq_top_iff_one Q).mpr (by simpa using h1))
      exact hp_max.eq_of_le hnt hle |>.symm
    by_contra hQnS
    have havoid : ¬ (Q : Set (𝓞 K)) ⊆ ⋃ M ∈ (S_p : Set (Ideal (𝓞 K))), (M : Set (𝓞 K)) := by
      intro hsub
      rcases (Ideal.subset_union_prime (s := S_p) (f := id) Q Q
        (fun M hM _ _ => (hS_props M hM).2.2.1)).mp hsub with ⟨M, hM, hQM⟩
      apply hQnS
      have hMmax := (hS_props M hM).2.1
      rwa [hQmax.eq_of_le hMmax.ne_top hQM]
    rw [Set.not_subset] at havoid
    rcases havoid with ⟨x, hxQ, hxnot⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and] at hxnot
    have hnormQ : Algebra.norm ℤ x ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) Q := by
      change ((Algebra.norm ℤ x : ℤ) : 𝓞 K) ∈ Q
      rw [norm_int_eq_prod_τO x, prod_gal, τO_one, mul_assoc, mul_assoc]
      exact Q.mul_mem_right _ hxQ
    rw [hQcomap] at hnormQ
    change ((Algebra.norm ℤ x : ℤ) : 𝓞 K) ∈ P at hnormQ
    rw [norm_int_eq_prod_τO x] at hnormQ
    rcases hPp.prod_mem_iff.mp hnormQ with ⟨τ, _, hτx⟩
    have hxM : x ∈ Ideal.map (τO τ⁻¹).toRingHom P := by
      rw [Ideal.mem_map_iff_of_surjective (τO τ⁻¹).toRingHom (τO τ⁻¹).surjective]
      exact ⟨τO τ x, hτx, τO_inv_mul τ x⟩
    exact hxnot _ (Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ τ⁻¹)) hxM
  let M₁ := UniqueFactorizationMonoid.normalizedFactors I₀
  have hM₁_prod : M₁.prod = I₀ := Ideal.prod_normalizedFactors_eq_self hI₀_ne_bot
  have hnorm_id : ∀ J : Ideal (𝓞 K), normalize J = J := by
    intro J
    rcases Associated.symm (normalize_associated J) with ⟨u, hu⟩
    have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
    rw [← hu, hu1, Ideal.mul_top]
  have hcount_eq : ∀ τ : K ≃ₐ[ℚ] K, M₁.count (Ideal.map (τO τ).toRingHom P) = M₁.count P := by
    intro τ
    let Q := Ideal.map (τO τ).toRingHom P
    have hPQ : ∀ n : ℕ, P ^ n ∣ I₀ ↔ Q ^ n ∣ I₀ := by
      intro n
      rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
      have hI₀τ : Ideal.map (τO τ).toRingHom I₀ = I₀ := by
        simp only [I₀, Ideal.map_span, Set.image_singleton, map_intCast]
      have hI₀τ' : Ideal.map (τO τ⁻¹).toRingHom I₀ = I₀ := by
        simp only [I₀, Ideal.map_span, Set.image_singleton, map_intCast]
      have hPτ : Ideal.map (τO τ).toRingHom (P ^ n) = Q ^ n := by rw [Ideal.map_pow]
      have hQτ : Ideal.map (τO τ⁻¹).toRingHom (Q ^ n) = P ^ n := by
        rw [Ideal.map_pow]
        congr 1
        rw [← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one]
      constructor
      · intro h
        calc I₀ = Ideal.map (τO τ).toRingHom I₀ := hI₀τ.symm
          _ ≤ Ideal.map (τO τ).toRingHom (P ^ n) := Ideal.map_mono h
          _ = Q ^ n := hPτ
      · intro h
        calc I₀ = Ideal.map (τO τ⁻¹).toRingHom I₀ := hI₀τ'.symm
          _ ≤ Ideal.map (τO τ⁻¹).toRingHom (Q ^ n) := Ideal.map_mono h
          _ = P ^ n := hQτ
    have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
    have hQprime : Prime Q :=
      (hS_props Q (Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ τ))).2.2.2.1
    have hPn0 : ∀ n : ℕ, P ^ n ≠ 0 := fun n => pow_ne_zero n hP0
    have hQn0 : ∀ n : ℕ, Q ^ n ≠ 0 := fun n =>
      pow_ne_zero n (hS_props Q (Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ τ))).1
    have hleP : ∀ n : ℕ, n ≤ M₁.count P ↔ P ^ n ∣ I₀ := by
      intro n
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (hPn0 n) hI₀_ne_bot,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnorm_id P]
      constructor
      · intro h
        rw [Multiset.le_iff_count]
        intro R
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hR
        · simpa [hR] using h
        · simp
      · intro h
        have := Multiset.le_iff_count.mp h P
        simpa using this
    have hleQ : ∀ n : ℕ, n ≤ M₁.count Q ↔ Q ^ n ∣ I₀ := by
      intro n
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (hQn0 n) hI₀_ne_bot,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hQprime.irreducible, hnorm_id Q]
      constructor
      · intro h
        rw [Multiset.le_iff_count]
        intro R
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hR
        · simpa [hR] using h
        · simp
      · intro h
        have := Multiset.le_iff_count.mp h Q
        simpa using this
    apply le_antisymm
    · exact (hleP (M₁.count Q)).mpr ((hPQ (M₁.count Q)).mpr ((hleQ (M₁.count Q)).mp le_rfl))
    · exact (hleQ (M₁.count P)).mpr ((hPQ (M₁.count P)).mp ((hleP (M₁.count P)).mp le_rfl))
  let e : ℕ := M₁.count P
  have he_pos : 1 ≤ e := by
    have hP1 : P ^ 1 ∣ I₀ := by
      rw [pow_one, Ideal.dvd_iff_le]
      have hPmem : P ∈ S_p := by
        rw [← Ideal.map_τO_one P]
        exact Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ 1)
      exact (hS_props P hPmem).2.2.2.2.2.1
    have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 1 hP0) hI₀_ne_bot,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnorm_id P] at hP1
    have := Multiset.le_iff_count.mp hP1 P
    simpa [e] using this
  have hM₁_mem : ∀ Q ∈ M₁, Q ∈ S_p := by
    intro Q hQ
    have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQdvd : Q ∣ I₀ := by
      rw [← hM₁_prod]
      exact Multiset.dvd_prod hQ
    exact hS_trans Q hQp.ne_zero (Ideal.isPrime_of_prime hQp) (Ideal.dvd_iff_le.mp hQdvd)
  have hM₁_eq : M₁ = ∑ Q ∈ S_p, e • ({Q} : Multiset (Ideal (𝓞 K))) := by
    apply Multiset.ext.mpr
    intro Q
    rw [Multiset.count_sum']
    by_cases hQS : Q ∈ S_p
    · rcases Finset.mem_image.mp hQS with ⟨τ, _, rfl⟩
      rw [Finset.sum_eq_single (Ideal.map (τO τ).toRingHom P)]
      · simpa [e] using hcount_eq τ
      · intro R _ hRne
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with h
        · exact absurd h.symm hRne
        · simp
      · intro hnot; exact absurd hQS hnot
    · have h0 : M₁.count Q = 0 := Multiset.count_eq_zero.mpr (fun h => hQS (hM₁_mem Q h))
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro R hR
      have hne : R ≠ Q := fun h => hQS (h ▸ hR)
      rw [Multiset.count_nsmul, Multiset.count_singleton]
      split_ifs with h
      · exact absurd h hne.symm
      · simp
  have hI₀_pow : I₀ = (∏ Q ∈ S_p, Q) ^ e := by
    rw [← hM₁_prod, hM₁_eq, Multiset.prod_sum]
    simp only [Multiset.prod_nsmul, Multiset.prod_singleton, Finset.prod_pow]
  have hgalProd_pow : ∃ k : ℕ, 1 ≤ k ∧ galProd P = (∏ Q ∈ S_p, Q) ^ k := by
    let stab := Finset.univ.filter (fun τ : K ≃ₐ[ℚ] K => Ideal.map (τO τ).toRingHom P = P)
    refine ⟨stab.card, ?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Ideal.map_τO_one P⟩⟩
    · unfold galProd
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun τ => Ideal.map (τO τ).toRingHom P)
        (fun τ _ => Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ τ))]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun Q hQ => ?_
      have hfiber_prod :
          (∏ τ ∈ Finset.univ.filter (fun τ => Ideal.map (τO τ).toRingHom P = Q),
            Ideal.map (τO τ).toRingHom P) =
          ∏ _τ ∈ Finset.univ.filter (fun τ => Ideal.map (τO τ).toRingHom P = Q), Q :=
        Finset.prod_congr rfl fun τ hτ => (Finset.mem_filter.mp hτ).2
      rw [hfiber_prod, Finset.prod_const]
      congr 1
      rcases Finset.mem_image.mp hQ with ⟨τ₀, _, rfl⟩
      symm
      refine Finset.card_bij (fun τ _ => τ₀ * τ) ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Ideal.map_τO_mul, hτ.2]
      · intro τ₁ _ τ₂ _ h
        exact mul_left_cancel h
      · intro τ' hτ'
        rw [Finset.mem_filter] at hτ'
        refine ⟨τ₀⁻¹ * τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left τ₀ τ'⟩
        rw [Ideal.map_τO_mul, hτ'.2, ← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one]
  rcases hgalProd_pow with ⟨k, hk_pos, hgal_eq⟩
  have hPnorm_dvd : Ideal.absNorm P ∣ q ^ 4 := by
    rw [← hq_norm]
    have hPmem : P ∈ S_p := by
      rw [← Ideal.map_τO_one P]
      exact Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ 1)
    exact Ideal.absNorm_dvd_absNorm_of_le (hS_props P hPmem).2.2.2.2.2.1
  have hPnorm_ne1 : Ideal.absNorm P ≠ 1 := absNorm_ne_one_of_ne_top hPmax.ne_top
  rcases (Nat.dvd_prime_pow hq_prime).mp hPnorm_dvd with ⟨f, hf4, hPnorm⟩
  have hf_pos : 1 ≤ f := by
    by_contra hf0
    have hf_eq0 : f = 0 := by omega
    rw [hf_eq0, pow_zero] at hPnorm
    exact hPnorm_ne1 hPnorm
  have hSprod_norm : Ideal.absNorm (∏ Q ∈ S_p, Q) = q ^ (f * S_p.card) := by
    rw [map_prod]
    have hcongr : (∏ Q ∈ S_p, Ideal.absNorm Q) = ∏ _Q ∈ S_p, q ^ f :=
      Finset.prod_congr rfl fun Q hQ => by rw [(hS_props Q hQ).2.2.2.2.2.2, hPnorm]
    rw [hcongr, Finset.prod_const, ← pow_mul]
  have hS_pos : 1 ≤ S_p.card := by
    refine Finset.card_pos.mpr ⟨P, ?_⟩
    rw [← Ideal.map_τO_one P]
    exact Finset.mem_image_of_mem (fun σ' => Ideal.map (τO σ').toRingHom P) (Finset.mem_univ 1)
  have heq1 : q ^ 4 = q ^ (f * S_p.card * e) := by
    calc q ^ 4 = Ideal.absNorm I₀ := hq_norm.symm
      _ = Ideal.absNorm ((∏ Q ∈ S_p, Q) ^ e) := by rw [hI₀_pow]
      _ = (Ideal.absNorm (∏ Q ∈ S_p, Q)) ^ e := map_pow _ _ _
      _ = q ^ (f * S_p.card * e) := by rw [hSprod_norm, ← pow_mul]
  have hexp1 : 4 = f * S_p.card * e := Nat.pow_right_injective hq2 heq1
  have heq2 : q ^ (f * 4) = q ^ (f * S_p.card * k) := by
    calc q ^ (f * 4) = (q ^ f) ^ 4 := by rw [pow_mul]
      _ = (Ideal.absNorm P) ^ 4 := by rw [hPnorm]
      _ = Ideal.absNorm (galProd P) := by
        rw [galProd, map_prod]
        have : (∏ τ : K ≃ₐ[ℚ] K, Ideal.absNorm (Ideal.map (τO τ).toRingHom P)) =
            ∏ _τ : K ≃ₐ[ℚ] K, Ideal.absNorm P :=
          Finset.prod_congr rfl fun τ _ => absNorm_map_τO τ P
        rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_congr gal_equiv.symm, Fintype.card_fin]
      _ = Ideal.absNorm ((∏ Q ∈ S_p, Q) ^ k) := by rw [hgal_eq]
      _ = q ^ (f * S_p.card * k) := by rw [map_pow, hSprod_norm, ← pow_mul]
  have hexp2 : f * 4 = f * S_p.card * k := Nat.pow_right_injective hq2 heq2
  have hk_eq : k = e * f := by
    have hmul : f * S_p.card * k = f * S_p.card * (e * f) := by
      calc f * S_p.card * k = f * 4 := hexp2.symm
        _ = f * (f * S_p.card * e) := by rw [← hexp1]
        _ = f * S_p.card * (e * f) := by ring
    exact mul_left_cancel₀ (Nat.ne_of_gt (Nat.mul_pos hf_pos hS_pos)) hmul
  rw [hgal_eq, hk_eq, pow_mul, ← hI₀_pow, Ideal.span_singleton_pow]
  exact ⟨⟨((q : ℤ) : 𝓞 K) ^ f, rfl⟩⟩

/-! ### Part 4: Explicit counterexample arithmetic in `K₀` and `K` -/

lemma σ_s : σ s = -s := by
  have h1 : σ θ = (θ ^ 3 + 227 * θ) / 15 := σ_θ
  have hs_def : s = -(2 * θ ^ 2 + 229) / 15 := rfl
  have hσs : σ s = -(2 * (σ θ) ^ 2 + 229) / 15 := by
    rw [hs_def]
    simp only [map_div₀, map_neg, map_add, map_mul, map_pow, map_ofNat]
  rw [hσs, h1, hs_def]
  have hsum : 3375 * (-(2 * ((θ ^ 3 + 227 * θ) / 15) ^ 2 + 229) / 15 + -(2 * θ ^ 2 + 229) / 15) = 0 := by
    linear_combination (-2 * θ ^ 2 - 450) * hθ
  have h3375 : (3375 : K) ≠ 0 := by norm_num
  have h0 : -(2 * ((θ ^ 3 + 227 * θ) / 15) ^ 2 + 229) / 15 + -(2 * θ ^ 2 + 229) / 15 = 0 :=
    mul_eq_zero.mp hsum |>.resolve_left h3375
  exact eq_neg_of_add_eq_zero_left h0

lemma σ_sq_s : (σ ^ 2) s = s := by
  change σ (σ s) = s
  rw [σ_s, map_neg, σ_s, neg_neg]

lemma σ_sq_fixes_K0 (x : K₀) : (σ ^ 2) (x : K) = (x : K) := by
  rcases K₀_basis x.1 x.2 with ⟨a, b, hx⟩
  rw [hx, map_add, map_mul, map_ratCast, map_ratCast, σ_sq_s]

lemma fixed_σ2 (y : K) (hy : (σ ^ 2) y = y) : y ∈ K₀ := by
  let pb := AdjoinRoot.powerBasis P_irreducible.ne_zero
  let b := pb.basis
  have hdim : pb.dim = 4 := by
    rw [AdjoinRoot.powerBasis_dim]
    exact P_natDegree
  let c := b.repr y
  have hy_sum : y = ∑ i : Fin pb.dim, c i • b i := (b.sum_repr y).symm
  have hbi : ∀ i : Fin pb.dim, b i = θ ^ (i : ℕ) := fun i => by
    simp only [b, PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen]
    rfl
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  let i2 : Fin pb.dim := ⟨2, by omega⟩
  let i3 : Fin pb.dim := ⟨3, by omega⟩
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1, i2, i3} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3,
      true_iff]
    omega
  have hsum4 : y = algebraMap ℚ K (c i0) + algebraMap ℚ K (c i1) * θ +
      algebraMap ℚ K (c i2) * θ ^ 2 + algebraMap ℚ K (c i3) * θ ^ 3 := by
    rw [hy_sum, huniv]
    rw [Finset.sum_insert (by simp [i0, i1, i2, i3, Fin.ext_iff]),
      Finset.sum_insert (by simp [i1, i2, i3, Fin.ext_iff]),
      Finset.sum_insert (by simp [i2, i3, Fin.ext_iff]),
      Finset.sum_singleton, hbi, hbi, hbi, hbi]
    simp only [i0, i1, i2, i3, pow_zero, pow_one, Algebra.smul_def]
    change (algebraMap ℚ K) (c i0) * 1 + ((algebraMap ℚ K) (c i1) * θ +
        ((algebraMap ℚ K) (c i2) * θ ^ 2 + (algebraMap ℚ K) (c i3) * θ ^ 3)) =
      algebraMap ℚ K (c i0) + algebraMap ℚ K (c i1) * θ +
        algebraMap ℚ K (c i2) * θ ^ 2 + algebraMap ℚ K (c i3) * θ ^ 3
    ring
  have hσ2y : (σ ^ 2) y = algebraMap ℚ K (c i0) - algebraMap ℚ K (c i1) * θ +
      algebraMap ℚ K (c i2) * θ ^ 2 - algebraMap ℚ K (c i3) * θ ^ 3 := by
    conv_lhs => rw [hsum4]
    simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, σ_sq_θ]
    ring
  have hdiff : (c i1) • b i1 + (c i3) • b i3 = 0 := by
    rw [hbi, hbi]
    simp only [i1, i3, pow_one, Algebra.smul_def]
    have h2 : 2 * (algebraMap ℚ K (c i1) * θ + algebraMap ℚ K (c i3) * θ ^ 3) = 0 := by
      have heq : 2 * (algebraMap ℚ K (c i1) * θ + algebraMap ℚ K (c i3) * θ ^ 3) = y - (σ ^ 2) y := by
        rw [hσ2y, hsum4]; ring
      rw [heq, hy, sub_self]
    exact mul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  have hcomb : (∑ i : Fin pb.dim, (if i = i1 ∨ i = i3 then c i else 0) • b i) = 0 := by
    rw [huniv]
    rw [Finset.sum_insert (by simp [i0, i1, i2, i3]),
      Finset.sum_insert (by simp [i1, i2, i3]),
      Finset.sum_insert (by simp [i2, i3]),
      Finset.sum_singleton]
    have h0' : ¬ (i0 = i1 ∨ i0 = i3) := by simp [i0, i1, i3, Fin.ext_iff]
    have h1' : i1 = i1 ∨ i1 = i3 := Or.inl rfl
    have h2' : ¬ (i2 = i1 ∨ i2 = i3) := by simp [i2, i1, i3, Fin.ext_iff]
    have h3' : i3 = i1 ∨ i3 = i3 := Or.inr rfl
    rw [if_neg h0', if_pos h1', if_neg h2', if_pos h3']
    simpa [zero_smul, add_zero, zero_add] using hdiff
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent _ hcomb
  have hc1 : c i1 = 0 := by simpa [i1, i3] using hli i1
  have hc3 : c i3 = 0 := by simpa [i1, i3] using hli i3
  have hy2 : y = algebraMap ℚ K (c i0) + algebraMap ℚ K (c i2) * ((-229 - 15 * s) / 2) := by
    rw [hsum4, hc1, hc3]
    have hθ2 : θ ^ 2 = (-229 - 15 * s) / 2 := by
      change θ ^ 2 = (-229 - 15 * (-(2 * θ ^ 2 + 229) / 15)) / 2
      ring
    rw [hθ2]
    simp only [map_zero, zero_mul, add_zero]
  rw [hy2]
  have hsK0 : s ∈ K₀ := IntermediateField.subset_adjoin ℚ {s} rfl
  exact K₀.add_mem (K₀.algebraMap_mem _) (K₀.mul_mem (K₀.algebraMap_mem _)
    (K₀.div_mem (K₀.sub_mem (K₀.neg_mem (K₀.algebraMap_mem 229))
      (K₀.mul_mem (K₀.algebraMap_mem 15) hsK0)) (K₀.algebraMap_mem 2)))

noncomputable def s₀ : K₀ := ⟨s, IntermediateField.subset_adjoin ℚ {s} rfl⟩
noncomputable def w₀_K₀ : K₀ := (1 + s₀) / 2
noncomputable def w₀_K : K := (1 + s) / 2

lemma w₀_K₀_coe : (w₀_K₀ : K) = w₀_K := rfl

lemma hw₀_K₀_sq : w₀_K₀ ^ 2 - w₀_K₀ - 57 = 0 := by
  ext
  change w₀_K ^ 2 - w₀_K - 57 = 0
  rw [w₀_K]
  linear_combination hs2 / 4

lemma hw₀_K_sq : w₀_K ^ 2 - w₀_K - 57 = 0 := by
  rw [← w₀_K₀_coe]
  exact congr_arg Subtype.val hw₀_K₀_sq

lemma w₀_K₀_integral : IsIntegral ℤ w₀_K₀ := by
  refine ⟨X ^ 2 - X - C 57, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simpa using hw₀_K₀_sq

lemma w₀_K_integral : IsIntegral ℤ w₀_K := by
  refine ⟨X ^ 2 - X - C 57, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simpa using hw₀_K_sq

noncomputable def w₀ : 𝓞 K₀ := ⟨w₀_K₀, w₀_K₀_integral⟩
noncomputable def w₀_OK : 𝓞 K := ⟨w₀_K, w₀_K_integral⟩

noncomputable def ιO : 𝓞 K₀ →+* 𝓞 K where
  toFun x := ⟨(x.1 : K), by
    obtain ⟨q, hqm, hqa⟩ := NumberField.RingOfIntegers.isIntegral_coe x
    refine ⟨q, hqm, ?_⟩
    have hqa' : Polynomial.eval₂ (Int.castRingHom K₀) x.1 q = 0 := hqa
    have hK₀ := congr_arg K₀.val hqa'
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hK₀
    rw [Polynomial.eval₂_eq_sum_range]
    convert hK₀ using 2 with i _
    simp⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

lemma ιO_injective : Function.Injective ιO := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congr_arg (fun t : 𝓞 K => (t.1 : K)) h))

lemma ιO_w₀ : ιO w₀ = w₀_OK := Subtype.ext rfl

lemma τO_σ2_ιO (x : 𝓞 K₀) : τO (σ ^ 2) (ιO x) = ιO x := by
  ext
  rw [τO_apply_coe]
  exact σ_sq_fixes_K0 x.1

lemma O_K0_basis (x : 𝓞 K₀) :
    ∃ a b : ℤ, x = (a : 𝓞 K₀) + (b : 𝓞 K₀) * w₀ := by
  rcases K₀_basis x.1.1 x.1.2 with ⟨u, v, huv⟩
  let p : ℚ := u - v
  let q : ℚ := 2 * v
  have hxK : (x.1 : K) = (p : K) + (q : K) * w₀_K := by
    rw [huv, w₀_K]
    simp only [p, q, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    ring
  have hxK₀ : x.1 = (p : K₀) + (q : K₀) * w₀_K₀ := Subtype.ext hxK
  have hx_int : IsIntegral ℤ x.1 := NumberField.RingOfIntegers.isIntegral_coe x
  by_cases hq0 : q = 0
  · rw [hq0, Rat.cast_zero, zero_mul, add_zero] at hxK₀
    have hp_int : IsIntegral ℤ p := by
      have : IsIntegral ℤ (algebraMap ℚ K₀ p) := by
        simpa [hxK₀] using hx_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K₀).injective).mp this
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
    refine ⟨a, 0, ?_⟩
    apply Subtype.ext
    have hRHS : ((a : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀).1 = (a : K₀) := by
      rw [Int.cast_zero, zero_mul, add_zero]
      rfl
    rw [hxK₀, ← ha, hRHS, algebraMap_int_eq, Int.coe_castRingHom, Rat.cast_intCast]
  · let f : ℚ[X] := X ^ 2 - C (2 * p + q) * X + C (p ^ 2 + p * q - 57 * q ^ 2)
    have hf_monic : f.Monic := by
      unfold f
      monicity!
    have hf_deg : f.natDegree = 2 := by
      unfold f
      compute_degree!
    have hf_aeval : Polynomial.aeval x.1 f = 0 := by
      have hrat : ∀ r : ℚ, algebraMap ℚ K₀ r = (r : K₀) := fun _ => rfl
      simp only [f, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, hrat]
      rw [hxK₀]
      push_cast
      linear_combination ((q : K₀) ^ 2) * hw₀_K₀_sq
    have hx_not_rat : ∀ r : ℚ, x.1 ≠ (r : K₀) := by
      intro r hr
      apply hs_not_rat
      refine ⟨(2 * r - 2 * p - q) / q, ?_⟩
      have hqK : (q : K) ≠ 0 := by
        intro h
        exact hq0 ((algebraMap ℚ K).injective (by simpa using h))
      have hrK : (r : K) = (p : K) + (q : K) * ((1 + s) / 2) := by
        rw [← w₀_K, ← hxK]
        exact congr_arg Subtype.val hr.symm
      rw [map_div₀]
      change ((2 * r - 2 * p - q : ℚ) : K) / ((q : ℚ) : K) = s
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
      symm
      apply eq_div_of_mul_eq hqK
      linear_combination -2 * hrK
    have hmin : minpoly ℚ x.1 = f := by
      symm
      apply minpoly.unique' ℚ x.1 hf_monic hf_aeval
      intro g hgdeg
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · right
        intro hgaev
        have hf0 : f ≠ 0 := hf_monic.ne_zero
        rw [Polynomial.degree_eq_natDegree hf0, hf_deg, Polynomial.degree_eq_natDegree hg0] at hgdeg
        have hg_nat : g.natDegree ≤ 1 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hgdeg)
        have hg_eq : g = C (g.coeff 0) + C (g.coeff 1) * X := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]
        rw [hg_eq] at hgaev
        have hgaev' : ((g.coeff 0 : ℚ) : K₀) + ((g.coeff 1 : ℚ) : K₀) * x.1 = 0 := by
          simpa [map_add, map_mul, mul_comm x.1] using hgaev
        by_cases hg1 : g.coeff 1 = 0
        · simp only [hg1, Rat.cast_zero, zero_mul, add_zero] at hgaev'
          have hg0' : g.coeff 0 = 0 := (algebraMap ℚ K₀).injective (by simpa using hgaev')
          apply hg0
          rw [hg_eq, hg0', hg1]
          simp
        · apply hx_not_rat (-g.coeff 0 / g.coeff 1)
          have hg1K : ((g.coeff 1 : ℚ) : K₀) ≠ 0 := by
            intro h
            exact hg1 ((algebraMap ℚ K₀).injective (by simpa using h))
          rw [show ((-g.coeff 0 / g.coeff 1 : ℚ) : K₀) =
              -((g.coeff 0 : ℚ) : K₀) / ((g.coeff 1 : ℚ) : K₀) from by simp]
          apply eq_div_of_mul_eq hg1K
          linear_combination hgaev'
    have hminZ : minpoly ℚ x.1 = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ x.1) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx_int
    rw [hmin] at hminZ
    let m : ℤ := -(minpoly ℤ x.1).coeff 1
    let n : ℤ := (minpoly ℤ x.1).coeff 0
    have hm : (m : ℚ) = 2 * p + q := by
      have hc1 := congr_arg (fun t : ℚ[X] => t.coeff 1) hminZ
      simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C,
        Polynomial.coeff_map, algebraMap_int_eq, eq_intCast] at hc1
      norm_num at hc1
      dsimp [m]
      linarith
    have hn : (n : ℚ) = p ^ 2 + p * q - 57 * q ^ 2 := by
      have hc0 := congr_arg (fun t : ℚ[X] => t.coeff 0) hminZ
      simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C,
        Polynomial.coeff_map, algebraMap_int_eq, eq_intCast] at hc0
      norm_num at hc0
      dsimp [n]
      linarith
    have hdisc : ((m ^ 2 - 4 * n : ℤ) : ℚ) = 229 * q ^ 2 := by
      push_cast
      rw [hm, hn]
      ring
    have hq_rat : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [div_eq_iff hden0] at hq_rat
      exact hq_rat.symm
    have hdiscZ : (m ^ 2 - 4 * n) * (q.den : ℤ) ^ 2 = 229 * q.num ^ 2 := by
      have hQ : ((m ^ 2 - 4 * n : ℤ) : ℚ) * (q.den : ℚ) ^ 2 = 229 * (q.num : ℚ) ^ 2 := by
        calc ((m ^ 2 - 4 * n : ℤ) : ℚ) * (q.den : ℚ) ^ 2
            = (229 * q ^ 2) * (q.den : ℚ) ^ 2 := by rw [hdisc]
          _ = 229 * (q * (q.den : ℚ)) ^ 2 := by ring
          _ = 229 * (q.num : ℚ) ^ 2 := by rw [hq_mul]
      exact Int.cast_injective (by exact_mod_cast hQ)
    have hdvd : q.den ^ 2 ∣ 229 * q.num.natAbs ^ 2 := by
      have habs := congr_arg Int.natAbs hdiscZ
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_natCast, show (229 : ℤ).natAbs = 229 from rfl] at habs
      exact ⟨(m ^ 2 - 4 * n).natAbs, by linarith [habs]⟩
    have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
      q.reduced.symm.pow 2 2
    have hdvd229 : q.den ^ 2 ∣ 229 := hcop.dvd_of_dvd_mul_right hdvd
    have h229p : Nat.Prime 229 := by norm_num
    have hden_sq : q.den ^ 2 = 1 ∨ q.den ^ 2 = 229 := h229p.eq_one_or_self_of_dvd _ hdvd229
    have hden1 : q.den = 1 := by
      rcases hden_sq with h1 | h229
      · nlinarith
      · exfalso
        have h15 : q.den ≤ 15 → q.den ^ 2 ≤ 225 := fun h => by nlinarith
        have h16 : 16 ≤ q.den → 256 ≤ q.den ^ 2 := fun h => by nlinarith
        omega
    have hq_int : q = (q.num : ℚ) := by
      rw [← hq_rat, hden1]
      simp
    let b : ℤ := q.num
    let r : ℤ := m - b
    have hr : (r : ℚ) = 2 * p := by
      push_cast [r, b]
      rw [← hq_int, hm]
      ring
    have h4nZ : 4 * n = r ^ 2 + 2 * r * b - 228 * b ^ 2 := by
      have hQ : ((4 * n : ℤ) : ℚ) = ((r ^ 2 + 2 * r * b - 228 * b ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hn, hr, show (b : ℚ) = q from hq_int.symm]
        ring
      exact Int.cast_injective hQ
    have hr_even : r % 2 = 0 := by
      have hev : 2 ∣ r ^ 2 := ⟨2 * n - r * b + 114 * b ^ 2, by linarith [h4nZ]⟩
      rcases Int.emod_two_eq_zero_or_one r with h0 | h1
      · exact h0
      · exfalso
        rcases hev with ⟨k, hk⟩
        have hsq : r ^ 2 = 4 * (r / 2) ^ 2 + 4 * (r / 2) + 1 := by
          have : r = 2 * (r / 2) + 1 := by omega
          linear_combination (r + 2 * (r / 2) + 1) * this
        omega
    let a : ℤ := r / 2
    have ha : (a : ℚ) = p := by
      have ha2 : 2 * a = r := by omega
      have hQ : ((2 * a : ℤ) : ℚ) = 2 * p := by
        rw [ha2]; exact hr
      push_cast at hQ
      linarith
    refine ⟨a, b, ?_⟩
    apply Subtype.ext
    have hRHS : ((a : 𝓞 K₀) + (b : 𝓞 K₀) * w₀).1 = ((a : ℚ) : K₀) + ((b : ℚ) : K₀) * w₀_K₀ := by
      push_cast
      rfl
    rw [hxK₀, ← ha, hq_int, hRHS]

lemma norm_Z_cast_O_K0 (a b : ℤ) :
    (Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * w₀_OK)).natAbs = (a ^ 2 + a * b - 57 * b ^ 2).natAbs ^ 2 := by
  let z : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * w₀_OK
  have hσw : σ w₀_K = 1 - w₀_K := by
    rw [w₀_K, map_div₀, map_add, map_one, map_ofNat, σ_s]
    ring
  have hσ2w : (σ ^ 2) w₀_K = w₀_K := by
    change σ (σ w₀_K) = w₀_K
    rw [hσw, map_sub, map_one, hσw]
    ring
  have hσ3w : (σ ^ 3) w₀_K = 1 - w₀_K := by
    have hpow : σ ^ 3 = σ * σ ^ 2 := by rw [← pow_succ']
    rw [hpow]
    change σ ((σ ^ 2) w₀_K) = 1 - w₀_K
    rw [hσ2w, hσw]
  have hzK : (z : K) = (a : K) + (b : K) * w₀_K := by
    simp only [z, map_add, map_mul, map_intCast]
    rfl
  have hnormK : ((Algebra.norm ℤ z : ℤ) : K) = (((a ^ 2 + a * b - 57 * b ^ 2 : ℤ) ^ 2 : ℤ) : K) := by
    rw [norm_int_cast_K z, prod_gal]
    have h1 : (1 : K ≃ₐ[ℚ] K) (z : K) = (a : K) + (b : K) * w₀_K := by simpa using hzK
    have h2 : σ (z : K) = (a : K) + (b : K) * (1 - w₀_K) := by
      rw [hzK, map_add, map_mul, map_intCast, map_intCast, hσw]
    have h3 : (σ ^ 2) (z : K) = (a : K) + (b : K) * w₀_K := by
      rw [hzK, map_add, map_mul, map_intCast, map_intCast, hσ2w]
    have h4 : (σ ^ 3) (z : K) = (a : K) + (b : K) * (1 - w₀_K) := by
      rw [hzK, map_add, map_mul, map_intCast, map_intCast, hσ3w]
    have hfac : ((a : K) + (b : K) * w₀_K) * ((a : K) + (b : K) * (1 - w₀_K)) =
        (a : K) ^ 2 + (a : K) * (b : K) - 57 * (b : K) ^ 2 := by
      linear_combination -(b : K) ^ 2 * hw₀_K_sq
    rw [h1, h2, h3, h4]
    have hmul : ((a : K) + (b : K) * w₀_K) * ((a : K) + (b : K) * (1 - w₀_K)) *
          ((a : K) + (b : K) * w₀_K) * ((a : K) + (b : K) * (1 - w₀_K)) =
        (((a : K) + (b : K) * w₀_K) * ((a : K) + (b : K) * (1 - w₀_K))) ^ 2 := by ring
    rw [hmul, hfac]
    push_cast
    ring
  have hnormZ : Algebra.norm ℤ z = (a ^ 2 + a * b - 57 * b ^ 2) ^ 2 := by
    have hQ : ((Algebra.norm ℤ z : ℤ) : ℚ) = (((a ^ 2 + a * b - 57 * b ^ 2) ^ 2 : ℤ) : ℚ) :=
      (algebraMap ℚ K).injective (by simpa using hnormK)
    exact Int.cast_injective hQ
  rw [hnormZ, Int.natAbs_pow]

lemma pell_twelve_descent :
    ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x ^ 2 - 229 * y ^ 2 ≠ 12 ∧ x ^ 2 - 229 * y ^ 2 ≠ -12 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hy
    by_cases hn0 : n = 0
    · have hy0 : y = 0 := Int.natAbs_eq_zero.mp (hy.trans hn0)
      subst hy0
      constructor
      · intro h
        have hlo : -3 ≤ x := by nlinarith
        have hhi : x ≤ 3 := by nlinarith
        interval_cases x <;> norm_num at h
      · intro h
        nlinarith
    · by_cases hn1 : n = 1
      · have hy1 : y = 1 ∨ y = -1 := Int.natAbs_eq_iff.mp (by simpa using hy.trans hn1)
        have hysq : y ^ 2 = 1 := by rcases hy1 with rfl | rfl <;> norm_num
        rw [hysq]
        constructor
        · intro h
          have hlo : -16 ≤ x := by nlinarith
          have hhi : x ≤ 16 := by nlinarith
          interval_cases x <;> norm_num at h
        · intro h
          have hlo : -15 ≤ x := by nlinarith
          have hhi : x ≤ 15 := by nlinarith
          interval_cases x <;> norm_num at h
      · have hy2 : 2 ≤ y.natAbs := by omega
        have hy₀ : (2 : ℤ) ≤ |y| := by zify at hy2; exact hy2
        have hx₀ : 0 ≤ |x| := abs_nonneg x
        have hy_abs : |y| = (n : ℤ) := by zify [← hy]
        have step : ∀ t : ℤ, t = 12 ∨ t = -12 → x ^ 2 - 229 * y ^ 2 = t → False := by
          intro t ht hxy
          have hsq : |x| ^ 2 - 229 * |y| ^ 2 = t := by simpa [sq_abs] using hxy
          have hlt1 : 15 * |y| < |x| := by
            rcases ht with rfl | rfl <;> nlinarith
          have hlt2 : |x| < 17 * |y| := by
            rcases ht with rfl | rfl <;> nlinarith
          have hev : (|x| - |y|) % 2 = 0 := by
            rcases Int.emod_two_eq_zero_or_one (|x| - |y|) with h0 | h1
            · exact h0
            · exfalso
              let k := (|x| - |y|) / 2
              have hk : |x| - |y| = 2 * k + 1 := by omega
              have hx_eq : |x| = |y| + 2 * k + 1 := by omega
              have hprod : (|x| - |y|) * (|x| + |y|) = 228 * |y| ^ 2 + t := by linarith
              rw [hk, hx_eq] at hprod
              have heven_t : t = 2 * (t / 2) := by rcases ht with rfl | rfl <;> omega
              rw [heven_t] at hprod
              have hodd : (2 * k + 1) * (|y| + 2 * k + 1 + |y|) =
                  2 * (2 * k ^ 2 + 2 * k * |y| + 2 * k + |y|) + 1 := by ring
              omega
          let y' : ℤ := (|x| - 15 * |y|) / 2
          let x' : ℤ := (15 * |x| - 229 * |y|) / 2
          have hy'2 : 2 * y' = |x| - 15 * |y| := by omega
          have hx'2 : 2 * x' = 15 * |x| - 229 * |y| := by omega
          have hy'_pos : 0 < y' := by omega
          have hy'_lt_y : y' < |y| := by omega
          have hy'_lt : y'.natAbs < n := by
            zify
            rw [abs_of_pos hy'_pos, ← hy_abs]
            exact hy'_lt_y
          have hdesc : x' ^ 2 - 229 * y' ^ 2 = -t := by
            have h4 : 4 * (x' ^ 2 - 229 * y' ^ 2) = -4 * (|x| ^ 2 - 229 * |y| ^ 2) := by
              linear_combination (2 * x' + 15 * |x| - 229 * |y|) * hx'2 -
                229 * (2 * y' + |x| - 15 * |y|) * hy'2
            linarith
          rcases ht with rfl | rfl
          · exact (ih y'.natAbs hy'_lt x' y' rfl).2 hdesc
          · exact (ih y'.natAbs hy'_lt x' y' rfl).1 hdesc
        exact ⟨fun h => step 12 (Or.inl rfl) h, fun h => step (-12) (Or.inr rfl) h⟩

lemma no_norm_three (a b : ℤ) : (a ^ 2 + a * b - 57 * b ^ 2).natAbs ≠ 3 := by
  intro h
  have h3 : a ^ 2 + a * b - 57 * b ^ 2 = 3 ∨ a ^ 2 + a * b - 57 * b ^ 2 = -3 :=
    Int.natAbs_eq_iff.mp (by simpa using h)
  have h12 : (2 * a + b) ^ 2 - 229 * b ^ 2 = 12 ∨ (2 * a + b) ^ 2 - 229 * b ^ 2 = -12 := by
    rcases h3 with h3 | h3
    · left; linarith
    · right; linarith
  rcases h12 with h12 | h12
  · exact (pell_twelve_descent b.natAbs (2 * a + b) b rfl).1 h12
  · exact (pell_twelve_descent b.natAbs (2 * a + b) b rfl).2 h12

lemma O_K0_repr_unique {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : 𝓞 K₀) + (b₁ : 𝓞 K₀) * w₀ = (a₂ : 𝓞 K₀) + (b₂ : 𝓞 K₀) * w₀) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hK : ((a₁ : ℚ) : K) + ((b₁ : ℚ) : K) * w₀_K = ((a₂ : ℚ) : K) + ((b₂ : ℚ) : K) * w₀_K := by
    have hK₀ : ((a₁ : 𝓞 K₀) + (b₁ : 𝓞 K₀) * w₀).1 = ((a₂ : 𝓞 K₀) + (b₂ : 𝓞 K₀) * w₀).1 :=
      congr_arg Subtype.val h
    have hK₁ := congr_arg K₀.val hK₀
    simp only [w₀] at hK₁
    change ((a₁ : ℤ) : K) + ((b₁ : ℤ) : K) * w₀_K = ((a₂ : ℤ) : K) + ((b₂ : ℤ) : K) * w₀_K at hK₁
    simpa only [Rat.cast_intCast] using hK₁
  by_cases hb : b₁ = b₂
  · subst hb
    have haK : ((a₁ : ℚ) : K) = ((a₂ : ℚ) : K) := by linear_combination hK
    have haQ : (a₁ : ℚ) = (a₂ : ℚ) := (algebraMap ℚ K).injective (by simpa using haK)
    exact ⟨Int.cast_injective haQ, rfl⟩
  · exfalso
    apply hs_not_rat
    refine ⟨2 * ((a₂ - a₁ : ℚ) / (b₁ - b₂ : ℚ)) - 1, ?_⟩
    have hbK : ((b₁ - b₂ : ℚ) : K) ≠ 0 := by
      intro h0
      have : (b₁ : ℚ) = (b₂ : ℚ) := sub_eq_zero.mp ((algebraMap ℚ K).injective (by simpa using h0))
      exact hb (Int.cast_injective this)
    have hwK : w₀_K = ((a₂ - a₁ : ℚ) : K) / ((b₁ - b₂ : ℚ) : K) := by
      apply eq_div_of_mul_eq hbK
      simp only [Rat.cast_sub]
      linear_combination hK
    have hs_eq : s = 2 * w₀_K - 1 := by rw [w₀_K]; ring
    rw [hs_eq, hwK]
    simp

noncomputable def coeffA (x : 𝓞 K₀) : ℤ :=
  Classical.choose (O_K0_basis x)

noncomputable def coeffB (x : 𝓞 K₀) : ℤ :=
  Classical.choose (Classical.choose_spec (O_K0_basis x))

lemma eq_coeffA_add_coeffB (x : 𝓞 K₀) :
    x = (coeffA x : 𝓞 K₀) + (coeffB x : 𝓞 K₀) * w₀ :=
  Classical.choose_spec (Classical.choose_spec (O_K0_basis x))

lemma coeffAB_of_eq {x : 𝓞 K₀} {a b : ℤ} (h : x = (a : 𝓞 K₀) + (b : 𝓞 K₀) * w₀) :
    coeffA x = a ∧ coeffB x = b :=
  O_K0_repr_unique ((eq_coeffA_add_coeffB x).symm.trans h)

lemma hw₀_OK0 : w₀ ^ 2 = w₀ + 57 := by
  ext1
  ext1
  change w₀_K ^ 2 = w₀_K + 57
  linear_combination hw₀_K_sq

noncomputable def φ₃ : 𝓞 K₀ →+* ZMod 3 where
  toFun x := (coeffA x : ZMod 3)
  map_one' := by
    have h1 : (1 : 𝓞 K₀) = ((1 : ℤ) : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀ := by simp
    rw [(coeffAB_of_eq h1).1]
    simp
  map_mul' x y := by
    have hxy : x * y = ((coeffA x * coeffA y + 57 * (coeffB x * coeffB y) : ℤ) : 𝓞 K₀) +
        ((coeffA x * coeffB y + coeffB x * coeffA y + coeffB x * coeffB y : ℤ) : 𝓞 K₀) * w₀ := by
      conv_lhs => rw [eq_coeffA_add_coeffB x, eq_coeffA_add_coeffB y]
      push_cast
      linear_combination (coeffB x : 𝓞 K₀) * (coeffB y : 𝓞 K₀) * hw₀_OK0
    rw [(coeffAB_of_eq hxy).1]
    push_cast
    have h57 : (57 : ZMod 3) = 0 := by decide
    rw [h57]
    ring
  map_zero' := by
    have h0 : (0 : 𝓞 K₀) = ((0 : ℤ) : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀ := by simp
    rw [(coeffAB_of_eq h0).1]
    simp
  map_add' x y := by
    have hxy : x + y = ((coeffA x + coeffA y : ℤ) : 𝓞 K₀) +
        ((coeffB x + coeffB y : ℤ) : 𝓞 K₀) * w₀ := by
      conv_lhs => rw [eq_coeffA_add_coeffB x, eq_coeffA_add_coeffB y]
      push_cast
      ring
    rw [(coeffAB_of_eq hxy).1]
    push_cast
    rfl

noncomputable def q₁ : Ideal (𝓞 K₀) := Ideal.span {(3 : 𝓞 K₀), w₀}

lemma q₁_eq_ker : q₁ = RingHom.ker φ₃ := by
  apply le_antisymm
  · rw [q₁, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      have h3 : (3 : 𝓞 K₀) = ((3 : ℤ) : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀ := by norm_num
      change (coeffA (3 : 𝓞 K₀) : ZMod 3) = 0
      rw [(coeffAB_of_eq h3).1]
      decide
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      have hw : w₀ = ((0 : ℤ) : 𝓞 K₀) + ((1 : ℤ) : 𝓞 K₀) * w₀ := by simp
      change (coeffA w₀ : ZMod 3) = 0
      rw [(coeffAB_of_eq hw).1]
      simp
  · intro x hx
    rw [RingHom.mem_ker] at hx
    change (coeffA x : ZMod 3) = 0 at hx
    have hdvd : (3 : ℤ) ∣ coeffA x := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeffA x) 3).mp hx
    rcases hdvd with ⟨k, hk⟩
    rw [eq_coeffA_add_coeffB x, hk]
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_right (k : 𝓞 K₀) _ (Ideal.subset_span (Or.inl rfl)))
      (Ideal.mul_mem_left _ (coeffB x : 𝓞 K₀) (Ideal.subset_span (Or.inr rfl)))

lemma q₁_isMaximal : q₁.IsMaximal := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [q₁_eq_ker]
  refine RingHom.ker_isMaximal_of_surjective φ₃ ?_
  intro z
  rcases ZMod.intCast_surjective z with ⟨k, rfl⟩
  refine ⟨(k : 𝓞 K₀), ?_⟩
  have hk : (k : 𝓞 K₀) = (k : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀ := by simp
  change (coeffA (k : 𝓞 K₀) : ZMod 3) = (k : ZMod 3)
  rw [(coeffAB_of_eq hk).1]

lemma q₁_cube : q₁ ^ 3 = Ideal.span {-6 + w₀} := by
  let p : 𝓞 K₀ := -6 + w₀
  let J : Ideal (𝓞 K₀) := Ideal.span {p}
  let J₁ : Ideal (𝓞 K₀) := Ideal.span {9, 3 * w₀, w₀ ^ 2}
  have h12 : q₁ * q₁ ≤ J₁ := by
    rw [q₁, Ideal.mul_le]
    intro r hr s hs
    rcases Ideal.mem_span_pair.mp hr with ⟨a, b, rfl⟩
    rcases Ideal.mem_span_pair.mp hs with ⟨c, d, rfl⟩
    have hmul : (a * 3 + b * w₀) * (c * 3 + d * w₀) =
        (a * c) * 9 + (a * d + b * c) * (3 * w₀) + (b * d) * (w₀ ^ 2) := by ring
    rw [hmul]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr (Or.inr rfl))))
  have hle : q₁ ^ 3 ≤ J := by
    rw [show q₁ ^ 3 = q₁ * (q₁ * q₁) from by ring, Ideal.mul_le]
    have h3J : ∀ z ∈ J₁, (3 : 𝓞 K₀) * z ∈ J := by
      intro z hz
      change z ∈ J₁ at hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl | rfl | rfl
        · rw [Ideal.mem_span_singleton]; exact ⟨5 + w₀, by linear_combination -hw₀_OK0⟩
        · rw [Ideal.mem_span_singleton]; exact ⟨19 + 2 * w₀, by linear_combination -2 * hw₀_OK0⟩
        · rw [Ideal.mem_span_singleton]
          exact ⟨38 + 7 * w₀, by linear_combination -4 * hw₀_OK0⟩
      | zero => simp
      | add _ _ _ _ hz₁ hz₂ => rw [mul_add]; exact J.add_mem hz₁ hz₂
      | smul c _ _ hz => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c hz
    have hwJ : ∀ z ∈ J₁, w₀ * z ∈ J := by
      intro z hz
      change z ∈ J₁ at hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl | rfl | rfl
        · rw [Ideal.mem_span_singleton]; exact ⟨19 + 2 * w₀, by linear_combination -2 * hw₀_OK0⟩
        · rw [Ideal.mem_span_singleton]
          exact ⟨38 + 7 * w₀, by linear_combination -4 * hw₀_OK0⟩
        · rw [Ideal.mem_span_singleton]
          exact ⟨133 + 15 * w₀, by linear_combination (w₀ - 14) * hw₀_OK0⟩
      | zero => simp
      | add _ _ _ _ hz₁ hz₂ => rw [mul_add]; exact J.add_mem hz₁ hz₂
      | smul c _ _ hz => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c hz
    intro r hr y hy
    have hyJ₁ : y ∈ J₁ := h12 hy
    rcases Ideal.mem_span_pair.mp hr with ⟨a, b, rfl⟩
    rw [add_mul, mul_assoc, mul_assoc]
    exact J.add_mem (J.mul_mem_left a (h3J y hyJ₁)) (J.mul_mem_left b (hwJ y hyJ₁))
  have hge : J ≤ q₁ ^ 3 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have hp_eq : p = w₀ ^ 3 - 3 * w₀ ^ 2 - 6 * (9 * w₀) + 4 * 27 := by
      change -6 + w₀ = w₀ ^ 3 - 3 * w₀ ^ 2 - 6 * (9 * w₀) + 4 * 27
      linear_combination -(w₀ - 2) * hw₀_OK0
    rw [hp_eq, show q₁ ^ 3 = q₁ * q₁ * q₁ from by ring]
    have h3 : (3 : 𝓞 K₀) ∈ q₁ := Ideal.subset_span (Or.inl rfl)
    have hw : w₀ ∈ q₁ := Ideal.subset_span (Or.inr rfl)
    have hw3 : w₀ ^ 3 ∈ q₁ * q₁ * q₁ := by
      rw [show w₀ ^ 3 = w₀ * w₀ * w₀ from by ring]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hw hw) hw
    have h3w2 : 3 * w₀ ^ 2 ∈ q₁ * q₁ * q₁ := by
      rw [show 3 * w₀ ^ 2 = 3 * w₀ * w₀ from by ring]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 hw) hw
    have h9w : 9 * w₀ ∈ q₁ * q₁ * q₁ := by
      rw [show (9 : 𝓞 K₀) * w₀ = 3 * 3 * w₀ from by ring]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h3) hw
    have h27 : (27 : 𝓞 K₀) ∈ q₁ * q₁ * q₁ := by
      rw [show (27 : 𝓞 K₀) = 3 * 3 * 3 from by norm_num]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h3) h3
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ hw3 h3w2)
      (Ideal.mul_mem_left _ 6 h9w)) (Ideal.mul_mem_left _ 4 h27)
  exact le_antisymm hle hge

lemma exists_prime_P :
    ∃ 𝔓 : Ideal (𝓞 K), 𝔓 ≠ ⊥ ∧ 𝔓.IsPrime ∧ Ideal.absNorm 𝔓 = 3 ∧
      Ideal.map ιO q₁ = 𝔓 * Ideal.map (τO (σ ^ 2)).toRingHom 𝔓 := by
  let : Algebra (𝓞 K₀) (𝓞 K) := ιO.toAlgebra
  have : Algebra.IsIntegral (𝓞 K₀) (𝓞 K) := ⟨fun x => by
    obtain ⟨p, hpm, hpa⟩ := RingOfIntegers.isIntegral_coe x
    refine ⟨p.map (algebraMap ℤ (𝓞 K₀)), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    apply Subtype.ext
    change (algebraMap (𝓞 K) K)
      (Polynomial.eval₂ ((algebraMap (𝓞 K₀) (𝓞 K)).comp (algebraMap ℤ (𝓞 K₀))) x p) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap (𝓞 K) K).comp ((algebraMap (𝓞 K₀) (𝓞 K)).comp (algebraMap ℤ (𝓞 K₀))) =
        algebraMap ℤ K := by
      ext
      simp
    rw [hcomp]
    exact hpa⟩
  have hker : RingHom.ker (algebraMap (𝓞 K₀) (𝓞 K)) ≤ q₁ := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := ιO_injective (by simpa [RingHom.algebraMap_toAlgebra] using hx)
    rw [hx0]
    exact q₁.zero_mem
  have : q₁.IsMaximal := q₁_isMaximal
  obtain ⟨𝔓₀, h𝔓₀_max, h𝔓₀_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q₁ hker
  have h𝔓₀_over' : Ideal.comap ιO 𝔓₀ = q₁ := h𝔓₀_over
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨P_int, P_int_monic, ?_⟩
    simpa [P_int] using hθ
  let θO : 𝓞 K := ⟨θ, hθ_int⟩
  have hθO_sq : θO ^ 2 - 1 = ιO (-3 * (36 + 5 * w₀)) := by
    ext
    change θ ^ 2 - 1 = -3 * (36 + 5 * w₀_K)
    rw [w₀_K]
    change θ ^ 2 - 1 = -3 * (36 + 5 * ((1 + (-(2 * θ ^ 2 + 229) / 15)) / 2))
    ring
  let I : Ideal (𝓞 K) := Ideal.map ιO q₁
  have hI_def : I = Ideal.map ιO q₁ := rfl
  have hI_le_𝔓₀ : I ≤ 𝔓₀ := by
    rw [hI_def, Ideal.map_le_iff_le_comap]
    exact h𝔓₀_over'.symm.le
  have h3_mem_q₁ : (3 : 𝓞 K₀) ∈ q₁ := Ideal.subset_span (Or.inl rfl)
  have hθ_prod_mem : (θO - 1) * (θO + 1) ∈ 𝔓₀ := by
    have : (θO - 1) * (θO + 1) = ιO (-3 * (36 + 5 * w₀)) := by
      rw [← hθO_sq]; ring
    rw [this]
    apply hI_le_𝔓₀
    rw [hI_def]
    exact Ideal.mem_map_of_mem ιO (Ideal.mul_mem_right _ q₁ (q₁.neg_mem h3_mem_q₁))
  have hP_choice : ∃ 𝔓 : Ideal (𝓞 K), 𝔓.IsMaximal ∧ Ideal.comap ιO 𝔓 = q₁ ∧ θO - 1 ∈ 𝔓 := by
    rcases h𝔓₀_max.isPrime.mem_or_mem hθ_prod_mem with hminus | hplus
    · exact ⟨𝔓₀, h𝔓₀_max, h𝔓₀_over', hminus⟩
    · refine ⟨Ideal.map (τO (σ ^ 2)).toRingHom 𝔓₀,
        Ideal.map_isMaximal_of_equiv (τO (σ ^ 2)) (hp := h𝔓₀_max), ?_, ?_⟩
      · ext y
        change ιO y ∈ Ideal.map (τO (σ ^ 2)).toRingHom 𝔓₀ ↔ y ∈ q₁
        rw [Ideal.mem_map_iff_of_surjective (τO (σ ^ 2)).toRingHom (τO (σ ^ 2)).surjective]
        constructor
        · rintro ⟨z, hz, hzy⟩
          have hz1 : τO (σ ^ 2)⁻¹ ((τO (σ ^ 2)).toRingHom z) = τO (σ ^ 2)⁻¹ (ιO y) :=
            congr_arg (τO (σ ^ 2)⁻¹) hzy
          change τO (σ ^ 2)⁻¹ (τO (σ ^ 2) z) = τO (σ ^ 2)⁻¹ (ιO y) at hz1
          rw [τO_inv_mul] at hz1
          have hinv : τO (σ ^ 2)⁻¹ (ιO y) = ιO y := by
            calc τO (σ ^ 2)⁻¹ (ιO y)
                = τO (σ ^ 2)⁻¹ (τO (σ ^ 2) (ιO y)) := by rw [τO_σ2_ιO y]
              _ = ιO y := τO_inv_mul (σ ^ 2) (ιO y)
          have hz' : z = ιO y := hz1.trans hinv
          rw [hz'] at hz
          change y ∈ Ideal.comap ιO 𝔓₀ at hz
          rwa [h𝔓₀_over'] at hz
        · intro hy
          refine ⟨ιO y, ?_, τO_σ2_ιO y⟩
          change y ∈ Ideal.comap ιO 𝔓₀
          rw [h𝔓₀_over']
          exact hy
      · rw [Ideal.mem_map_iff_of_surjective (τO (σ ^ 2)).toRingHom (τO (σ ^ 2)).surjective]
        refine ⟨-(θO + 1), 𝔓₀.neg_mem hplus, ?_⟩
        ext
        change ((τO (σ ^ 2) (-(θO + 1)) : 𝓞 K) : K) = θ - 1
        rw [τO_apply_coe]
        change (σ ^ 2) (-(θ + 1)) = θ - 1
        rw [map_neg, map_add, map_one, σ_sq_θ]
        ring
  rcases hP_choice with ⟨𝔓, h𝔓_max, h𝔓_over, hθ_mem⟩
  let 𝔓' := Ideal.map (τO (σ ^ 2)).toRingHom 𝔓
  have h𝔓'_max : 𝔓'.IsMaximal := Ideal.map_isMaximal_of_equiv (τO (σ ^ 2)) (hp := h𝔓_max)
  have hI_le_𝔓 : I ≤ 𝔓 := by
    rw [hI_def, Ideal.map_le_iff_le_comap]
    exact h𝔓_over.symm.le
  have hI_le_𝔓' : I ≤ 𝔓' := by
    have hI_fix : Ideal.map (τO (σ ^ 2)).toRingHom I = I := by
      rw [hI_def, Ideal.map_map]
      congr 1
      exact RingHom.ext τO_σ2_ιO
    rw [← hI_fix]
    exact Ideal.map_mono hI_le_𝔓
  have hne : 𝔓 ≠ 𝔓' := by
    intro heq
    have h2 : (2 : 𝓞 K) ∈ 𝔓 := by
      have hmem1 : θO - 1 ∈ 𝔓 := hθ_mem
      have hmem2 : τO (σ ^ 2) (θO - 1) ∈ 𝔓' := Ideal.mem_map_of_mem _ hmem1
      rw [← heq] at hmem2
      have heq2 : (2 : 𝓞 K) = -(θO - 1) - τO (σ ^ 2) (θO - 1) := by
        ext
        change (2 : K) = (-(θO - 1) : K) - ((τO (σ ^ 2) (θO - 1) : 𝓞 K) : K)
        rw [τO_apply_coe]
        change (2 : K) = -(θ - 1) - (σ ^ 2) (θ - 1)
        rw [map_sub, map_one, σ_sq_θ]
        ring
      rw [heq2]
      exact 𝔓.sub_mem (𝔓.neg_mem hmem1) hmem2
    have h2K0 : (2 : 𝓞 K₀) ∈ q₁ := by
      rw [← h𝔓_over]
      exact h2
    rw [q₁_eq_ker, RingHom.mem_ker] at h2K0
    have h2eq : (2 : 𝓞 K₀) = ((2 : ℤ) : 𝓞 K₀) + ((0 : ℤ) : 𝓞 K₀) * w₀ := by norm_num
    change (coeffA (2 : 𝓞 K₀) : ZMod 3) = 0 at h2K0
    rw [(coeffAB_of_eq h2eq).1] at h2K0
    exact absurd h2K0 (by decide)
  have hI_cube : I ^ 3 = Ideal.span {ιO (-6 + w₀)} := by
    rw [hI_def, ← Ideal.map_pow, q₁_cube, Ideal.map_span, Set.image_singleton]
  have hI_cube_norm : Ideal.absNorm (I ^ 3) = 9 ^ 3 := by
    rw [hI_cube, Ideal.absNorm_span_singleton]
    have hcoe : ιO (-6 + w₀) = ((-6 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * w₀_OK := by
      rw [map_add, map_neg, map_ofNat, ιO_w₀]
      push_cast
      ring
    rw [hcoe, norm_Z_cast_O_K0 (-6) 1]
    norm_num
  have hI_norm : Ideal.absNorm I = 9 := by
    have hpow : (Ideal.absNorm I) ^ 3 = 9 ^ 3 := by
      rw [← map_pow, hI_cube_norm]
    exact Nat.pow_left_injective (by norm_num) hpow
  have hI_ne_bot : I ≠ ⊥ := by
    intro h0
    have h3 : (3 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by
      change ιO (3 : 𝓞 K₀) ∈ (⊥ : Ideal (𝓞 K))
      rw [← h0, hI_def]
      exact Ideal.mem_map_of_mem ιO h3_mem_q₁
    have h3O : (3 : 𝓞 K) = 0 := Ideal.mem_bot.mp h3
    have h3K : (3 : K) = 0 := by
      simpa only [map_ofNat, map_zero] using congr_arg (algebraMap (𝓞 K) K) h3O
    norm_num at h3K
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := fun h0 => hI_ne_bot (le_bot_iff.mp (h0 ▸ hI_le_𝔓))
  have hcop : 𝔓 ⊔ 𝔓' = ⊤ := h𝔓_max.coprime_of_ne h𝔓'_max hne
  have hI_le_mul : I ≤ 𝔓 * 𝔓' := by
    have hinf : 𝔓 ⊓ 𝔓' ≤ 𝔓 * 𝔓' := by
      have h1 : (1 : 𝓞 K) ∈ 𝔓 ⊔ 𝔓' := by rw [hcop]; trivial
      rcases Submodule.mem_sup.mp h1 with ⟨u, hu, v, hv, huv⟩
      intro x hx
      have hx_eq : x = u * x + x * v := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * (u + v) := by rw [huv]
          _ = u * x + x * v := by ring
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hu hx.2) (Ideal.mul_mem_mul hx.1 hv)
    exact le_trans (le_inf hI_le_𝔓 hI_le_𝔓') hinf
  have hdvd : 𝔓 * 𝔓' ∣ I := Ideal.dvd_iff_le.mpr hI_le_mul
  rcases hdvd with ⟨R, hIR⟩
  have hR_ne_bot : R ≠ ⊥ := by
    intro h0
    apply hI_ne_bot
    rw [hIR, h0, Ideal.mul_bot]
  have hR_norm_pos : 1 ≤ Ideal.absNorm R := by
    by_contra h0
    have hR0 : Ideal.absNorm R = 0 := by omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hR_ne_bot with ⟨a, haR, ha0⟩
    have haK : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hnormQ : Algebra.norm ℚ (a : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr haK
    have hnormZ : Algebra.norm ℤ a ≠ 0 := by
      intro hz
      apply hnormQ
      have hloc : Algebra.norm ℚ (algebraMap (𝓞 K) K a) = algebraMap ℤ ℚ (Algebra.norm ℤ a) :=
        Algebra.norm_localization ℤ (nonZeroDivisors ℤ) a
      rw [hz, map_zero] at hloc
      exact hloc
    have hspan_le : Ideal.span {a} ≤ R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haR)
    have hdvd_norm : Ideal.absNorm R ∣ (Algebra.norm ℤ a).natAbs := by
      rw [← Ideal.absNorm_span_singleton a]
      exact Ideal.absNorm_dvd_absNorm_of_le hspan_le
    rw [hR0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd_norm
    exact hnormZ hdvd_norm
  have h3_le_P : Ideal.span {(3 : 𝓞 K)} ≤ 𝔓 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ιO (3 : 𝓞 K₀) ∈ 𝔓
    apply hI_le_𝔓
    rw [hI_def]
    exact Ideal.mem_map_of_mem ιO h3_mem_q₁
  have h3_norm : Ideal.absNorm (Ideal.span {(3 : 𝓞 K)}) = 3 ^ 4 := by
    rw [Ideal.absNorm_span_singleton]
    have h3eq : (3 : 𝓞 K) = ((3 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * w₀_OK := by norm_num
    rw [h3eq, norm_Z_cast_O_K0 3 0]
    norm_num
  have hP_dvd81 : Ideal.absNorm 𝔓 ∣ 3 ^ 4 := by
    rw [← h3_norm]
    exact Ideal.absNorm_dvd_absNorm_of_le h3_le_P
  have hP_ne1 : Ideal.absNorm 𝔓 ≠ 1 := absNorm_ne_one_of_ne_top h𝔓_max.ne_top
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hP_dvd81 with ⟨k, _, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hk
    exact hP_ne1 hk
  have hP_ge3 : 3 ≤ Ideal.absNorm 𝔓 := by
    rw [hk]
    exact Nat.le_self_pow (by omega) 3
  have hP'_norm : Ideal.absNorm 𝔓' = Ideal.absNorm 𝔓 := absNorm_map_τO (σ ^ 2) 𝔓
  have hnorm_prod : 9 = Ideal.absNorm 𝔓 * Ideal.absNorm 𝔓 * Ideal.absNorm R := by
    calc 9 = Ideal.absNorm I := hI_norm.symm
      _ = Ideal.absNorm (𝔓 * 𝔓' * R) := by rw [hIR]
      _ = Ideal.absNorm 𝔓 * Ideal.absNorm 𝔓' * Ideal.absNorm R := by rw [map_mul, map_mul]
      _ = Ideal.absNorm 𝔓 * Ideal.absNorm 𝔓 * Ideal.absNorm R := by rw [hP'_norm]
  have hP_eq3 : Ideal.absNorm 𝔓 = 3 := by nlinarith
  have hR_eq1 : Ideal.absNorm R = 1 := by nlinarith
  have hR_top : R = ⊤ := by
    by_contra hnt
    exact absNorm_ne_one_of_ne_top hnt hR_eq1
  have hI_eq : I = 𝔓 * 𝔓' := by rw [hIR, hR_top, Ideal.mul_top]
  exact ⟨𝔓, h𝔓_ne_bot, h𝔓_max.isPrime, hP_eq3, hI_eq⟩

lemma ideal_ne_bot_mem_nzd {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) : J ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
  mem_nonZeroDivisors_of_ne_zero hJ

lemma norm_Z_cast_span (x : 𝓞 K₀) :
    Ideal.absNorm (Ideal.span {ιO x}) = (coeffA x ^ 2 + coeffA x * coeffB x - 57 * coeffB x ^ 2).natAbs ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hxeq : x = (coeffA x : 𝓞 K₀) + (coeffB x : 𝓞 K₀) * w₀ := eq_coeffA_add_coeffB x
  have hx : ιO x = (coeffA x : 𝓞 K) + (coeffB x : 𝓞 K) * w₀_OK := by
    rw [← ιO_w₀, ← map_intCast ιO (coeffA x), ← map_intCast ιO (coeffB x), ← map_mul, ← map_add, ← hxeq]
  rw [hx, norm_Z_cast_O_K0 (coeffA x) (coeffB x)]

lemma mk0_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {A B : Ideal R} (hA : A ∈ nonZeroDivisors (Ideal R)) (hB : B ∈ nonZeroDivisors (Ideal R)) :
    ClassGroup.mk0 ⟨A * B, mul_mem hA hB⟩ =
      ClassGroup.mk0 ⟨A, hA⟩ * ClassGroup.mk0 ⟨B, hB⟩ := by
  have heq : (⟨A * B, mul_mem hA hB⟩ : nonZeroDivisors (Ideal R)) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
  rw [heq, map_mul]

lemma mk0_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {A : Ideal R} (hA : A ∈ nonZeroDivisors (Ideal R)) :
    ClassGroup.mk0 ⟨A ^ 2, pow_mem hA 2⟩ = (ClassGroup.mk0 ⟨A, hA⟩) ^ 2 := by
  have heq : (⟨A ^ 2, pow_mem hA 2⟩ : nonZeroDivisors (Ideal R)) = ⟨A, hA⟩ * ⟨A, hA⟩ :=
    Subtype.ext (sq A)
  rw [heq, sq, map_mul]

end OMA.P_mo_179602

open OMA.P_mo_179602 NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179602.main) := by
  intro hmain
  obtain ⟨𝔓, h𝔓0, h𝔓p, h𝔓_norm, hI_eq⟩ := exists_prime_P
  let I : Ideal (𝓞 K) := Ideal.map ιO q₁
  have hI_def : I = Ideal.map ιO q₁ := rfl
  have hI_ne_bot : I ≠ ⊥ := by
    intro h0
    have hP_bot : 𝔓 * Ideal.map (τO (σ ^ 2)).toRingHom 𝔓 = ⊥ := by rw [← hI_eq, ← hI_def, h0]
    rcases mul_eq_zero.mp hP_bot with h | h
    · exact h𝔓0 h
    · apply h𝔓0
      have h1 := congr_arg (Ideal.map (τO (σ ^ 2)⁻¹).toRingHom) h
      rw [← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one] at h1
      change 𝔓 = Ideal.map (τO (σ ^ 2)⁻¹).toRingHom ⊥ at h1
      rw [Ideal.map_bot] at h1
      exact h1
  have h𝔓_nzd : 𝔓 ∈ nonZeroDivisors (Ideal (𝓞 K)) := ideal_ne_bot_mem_nzd h𝔓0
  have h3p : Nat.Prime (Ideal.absNorm 𝔓) := by rw [h𝔓_norm]; norm_num
  have hspec := hmain K K_finrank K_isTotallyComplex ⟨K₀, K₀_finrank, K₀_isTotallyReal⟩
    σ σ_generates (ClassGroup.mk0 ⟨𝔓, h𝔓_nzd⟩)
  rcases hspec with ⟨𝔭, h𝔭0, h𝔭p, _, hprod, hclass⟩
  have hσ_eq : Ideal.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) 𝔭 =
      Ideal.map (τO σ).toRingHom 𝔭 := by
    change Ideal.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) 𝔭 =
      Ideal.map σO.toRingHom 𝔭
    rw [σO_toRingHom]
  let D : Ideal (𝓞 K) :=
    Ideal.map (τO σ).toRingHom 𝔓 * Ideal.map (τO (σ ^ 2)).toRingHom 𝔓 *
      Ideal.map (τO (σ ^ 3)).toRingHom 𝔓
  have hD_ne_bot : D ≠ ⊥ := by
    have hmap0 : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (τO τ).toRingHom 𝔓 ≠ ⊥ := by
      intro τ h0
      apply h𝔓0
      have h1 := congr_arg (Ideal.map (τO τ⁻¹).toRingHom) h0
      rw [← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one] at h1
      change 𝔓 = Ideal.map (τO τ⁻¹).toRingHom ⊥ at h1
      rw [Ideal.map_bot] at h1
      exact h1
    exact mul_ne_zero (mul_ne_zero (hmap0 σ) (hmap0 (σ ^ 2))) (hmap0 (σ ^ 3))
  have h𝔓D_gal : 𝔓 * D = galProd 𝔓 := by
    rw [galProd, prod_gal, Ideal.map_τO_one]
    simp only [D, mul_assoc]
  obtain ⟨r₁, hr₁⟩ := galProd_isPrincipal 𝔓 h𝔓0 h𝔓p
  obtain ⟨r₂, hr₂⟩ := galProd_isPrincipal 𝔭 h𝔭0 h𝔭p
  have h𝔓D_span : 𝔓 * D = Ideal.span {r₁} := by
    rw [h𝔓D_gal]
    simpa only [Ideal.submodule_span_eq] using hr₁
  have h𝔓2_nzd : 𝔓 ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem h𝔓_nzd 2
  have hD_nzd : D ∈ nonZeroDivisors (Ideal (𝓞 K)) := ideal_ne_bot_mem_nzd hD_ne_bot
  have hD2_nzd : D ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hD_nzd 2
  have h𝔓D2_nzd : 𝔓 ^ 2 * D ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) := mul_mem h𝔓2_nzd hD2_nzd
  have h𝔓D2_one : ClassGroup.mk0 ⟨𝔓 ^ 2 * D ^ 2, h𝔓D2_nzd⟩ = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    have heq : 𝔓 ^ 2 * D ^ 2 = Ideal.span {r₁ ^ 2} := by
      calc 𝔓 ^ 2 * D ^ 2 = (𝔓 * D) ^ 2 := by ring
        _ = (Ideal.span {r₁}) ^ 2 := by rw [h𝔓D_span]
        _ = Ideal.span {r₁ ^ 2} := Ideal.span_singleton_pow r₁ 2
    rw [heq]
    exact ⟨⟨r₁ ^ 2, rfl⟩⟩
  have h𝔭_nzd : 𝔭 * Ideal.map (τO σ).toRingHom 𝔭 ∈ nonZeroDivisors (Ideal (𝓞 K)) := by
    simpa only [← hσ_eq] using hprod
  have h𝔭D2_nzd : (𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mul_mem h𝔭_nzd hD2_nzd
  have h𝔭D2_one : ClassGroup.mk0 ⟨(𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2, h𝔭D2_nzd⟩ = 1 := by
    have h1 : ClassGroup.mk0 ⟨𝔭 * Ideal.map (τO σ).toRingHom 𝔭, h𝔭_nzd⟩ =
        ClassGroup.mk0 ⟨𝔭 * Ideal.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) 𝔭, hprod⟩ := by
      have hsub : (⟨𝔭 * Ideal.map (τO σ).toRingHom 𝔭, h𝔭_nzd⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
          ⟨𝔭 * Ideal.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) 𝔭, hprod⟩ := by
        apply Subtype.ext
        change 𝔭 * Ideal.map (τO σ).toRingHom 𝔭 =
          𝔭 * Ideal.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) 𝔭
        rw [hσ_eq]
      rw [hsub]
    have hcl1 : ClassGroup.mk0 ⟨𝔭 * Ideal.map (τO σ).toRingHom 𝔭, h𝔭_nzd⟩ =
        ClassGroup.mk0 ⟨𝔓 ^ 2, h𝔓2_nzd⟩ := by
      rw [h1, hclass, ← mk0_sq h𝔓_nzd]
    calc ClassGroup.mk0 ⟨(𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2, h𝔭D2_nzd⟩
        = ClassGroup.mk0 ⟨𝔭 * Ideal.map (τO σ).toRingHom 𝔭, h𝔭_nzd⟩ * ClassGroup.mk0 ⟨D ^ 2, hD2_nzd⟩ :=
          mk0_mul h𝔭_nzd hD2_nzd
      _ = ClassGroup.mk0 ⟨𝔓 ^ 2, h𝔓2_nzd⟩ * ClassGroup.mk0 ⟨D ^ 2, hD2_nzd⟩ := by rw [hcl1]
      _ = ClassGroup.mk0 ⟨𝔓 ^ 2 * D ^ 2, h𝔓D2_nzd⟩ := (mk0_mul h𝔓2_nzd hD2_nzd).symm
      _ = 1 := h𝔓D2_one
  obtain ⟨c, hc⟩ := (ClassGroup.mk0_eq_one_iff h𝔭D2_nzd).mp h𝔭D2_one
  have hc_span : (𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2 = Ideal.span {c} := by
    simpa only [Ideal.submodule_span_eq] using hc
  have hc2_span : Ideal.map (τO (σ ^ 2)).toRingHom ((𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2) =
      Ideal.span {τO (σ ^ 2) c} := by
    rw [hc_span, Ideal.map_span, Set.image_singleton]
    rfl
  have hmap_𝔭 : Ideal.map (τO (σ ^ 2)).toRingHom ((𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2) =
      (Ideal.map (τO (σ ^ 2)).toRingHom 𝔭 * Ideal.map (τO (σ ^ 3)).toRingHom 𝔭) *
        (Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2 := by
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, ← Ideal.map_τO_mul,
      show σ ^ 2 * σ = σ ^ 3 from by rw [← pow_succ]]
  rw [hmap_𝔭] at hc2_span
  have hprod_gal𝔭 : (𝔭 * Ideal.map (τO σ).toRingHom 𝔭) *
      (Ideal.map (τO (σ ^ 2)).toRingHom 𝔭 * Ideal.map (τO (σ ^ 3)).toRingHom 𝔭) = galProd 𝔭 := by
    rw [galProd, prod_gal, Ideal.map_τO_one]
    ring
  have hDσ2_ne_bot : Ideal.map (τO (σ ^ 2)).toRingHom D ≠ ⊥ := by
    intro h0
    apply hD_ne_bot
    have h1 := congr_arg (Ideal.map (τO (σ ^ 2)⁻¹).toRingHom) h0
    rw [← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one] at h1
    change D = Ideal.map (τO (σ ^ 2)⁻¹).toRingHom ⊥ at h1
    rw [Ideal.map_bot] at h1
    exact h1
  have hDD_ne_bot : D * Ideal.map (τO (σ ^ 2)).toRingHom D ≠ ⊥ := mul_ne_zero hD_ne_bot hDσ2_ne_bot
  have hDD_nzd : D * Ideal.map (τO (σ ^ 2)).toRingHom D ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    ideal_ne_bot_mem_nzd hDD_ne_bot
  have hDD2_nzd : (D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    pow_mem hDD_nzd 2
  have hgal𝔭_nzd : galProd 𝔭 ∈ nonZeroDivisors (Ideal (𝓞 K)) := by
    apply ideal_ne_bot_mem_nzd
    rw [← hprod_gal𝔭]
    have hmap0 : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (τO τ).toRingHom 𝔭 ≠ ⊥ := by
      intro τ h0
      apply h𝔭0
      have h1 := congr_arg (Ideal.map (τO τ⁻¹).toRingHom) h0
      rw [← Ideal.map_τO_mul, inv_mul_cancel, Ideal.map_τO_one] at h1
      change 𝔭 = Ideal.map (τO τ⁻¹).toRingHom ⊥ at h1
      rw [Ideal.map_bot] at h1
      exact h1
    exact mul_ne_zero (mul_ne_zero h𝔭0 (hmap0 σ)) (mul_ne_zero (hmap0 (σ ^ 2)) (hmap0 (σ ^ 3)))
  have hDD2_one : (ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩) ^ 2 = 1 := by
    have hbig : galProd 𝔭 * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2 =
        Ideal.span {c * τO (σ ^ 2) c} := by
      calc galProd 𝔭 * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2
          = ((𝔭 * Ideal.map (τO σ).toRingHom 𝔭) * D ^ 2) *
              ((Ideal.map (τO (σ ^ 2)).toRingHom 𝔭 * Ideal.map (τO (σ ^ 3)).toRingHom 𝔭) *
                (Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2) := by
            rw [← hprod_gal𝔭]; ring
        _ = Ideal.span {c} * Ideal.span {τO (σ ^ 2) c} := by rw [hc_span, hc2_span]
        _ = Ideal.span {c * τO (σ ^ 2) c} := Ideal.span_singleton_mul_span_singleton c (τO (σ ^ 2) c)
    have hgal_one : ClassGroup.mk0 ⟨galProd 𝔭, hgal𝔭_nzd⟩ = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]
      exact ⟨r₂, hr₂⟩
    have hprod_one : ClassGroup.mk0 ⟨galProd 𝔭 * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2,
        mul_mem hgal𝔭_nzd hDD2_nzd⟩ = 1 := by
      rw [ClassGroup.mk0_eq_one_iff, hbig]
      exact ⟨⟨c * τO (σ ^ 2) c, rfl⟩⟩
    calc (ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩) ^ 2
        = 1 * (ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩) ^ 2 := (one_mul _).symm
      _ = ClassGroup.mk0 ⟨galProd 𝔭, hgal𝔭_nzd⟩ *
            ClassGroup.mk0 ⟨(D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2, hDD2_nzd⟩ := by
          rw [hgal_one, mk0_sq hDD_nzd]
      _ = ClassGroup.mk0 ⟨galProd 𝔭 * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) ^ 2,
            mul_mem hgal𝔭_nzd hDD2_nzd⟩ := (mk0_mul hgal𝔭_nzd hDD2_nzd).symm
      _ = 1 := hprod_one
  have hI_nzd : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := ideal_ne_bot_mem_nzd hI_ne_bot
  have hI_DD_one : ClassGroup.mk0 ⟨I, hI_nzd⟩ *
      ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩ = 1 := by
    have heq : I * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) = Ideal.span {r₁ * τO (σ ^ 2) r₁} := by
      calc I * (D * Ideal.map (τO (σ ^ 2)).toRingHom D)
          = (𝔓 * Ideal.map (τO (σ ^ 2)).toRingHom 𝔓) * (D * Ideal.map (τO (σ ^ 2)).toRingHom D) := by
            rw [hI_def, hI_eq]
        _ = (𝔓 * D) * (Ideal.map (τO (σ ^ 2)).toRingHom 𝔓 * Ideal.map (τO (σ ^ 2)).toRingHom D) := by
            ring
        _ = (𝔓 * D) * Ideal.map (τO (σ ^ 2)).toRingHom (𝔓 * D) := by
            rw [← Ideal.map_mul]
        _ = Ideal.span {r₁} * Ideal.span {τO (σ ^ 2) r₁} := by
            rw [h𝔓D_span, Ideal.map_span, Set.image_singleton]
            rfl
        _ = Ideal.span {r₁ * τO (σ ^ 2) r₁} :=
            Ideal.span_singleton_mul_span_singleton r₁ (τO (σ ^ 2) r₁)
    calc ClassGroup.mk0 ⟨I, hI_nzd⟩ *
          ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩
        = ClassGroup.mk0 ⟨I * (D * Ideal.map (τO (σ ^ 2)).toRingHom D), mul_mem hI_nzd hDD_nzd⟩ :=
          (mk0_mul hI_nzd hDD_nzd).symm
      _ = 1 := by
          rw [ClassGroup.mk0_eq_one_iff, heq]
          exact ⟨⟨r₁ * τO (σ ^ 2) r₁, rfl⟩⟩
  have hI2_nzd : I ^ 2 ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hI_nzd 2
  have hI2_one : ClassGroup.mk0 ⟨I ^ 2, hI2_nzd⟩ = 1 := by
    rw [mk0_sq hI_nzd]
    calc (ClassGroup.mk0 ⟨I, hI_nzd⟩) ^ 2
        = (ClassGroup.mk0 ⟨I, hI_nzd⟩) ^ 2 *
            (ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩) ^ 2 := by
          rw [hDD2_one, mul_one]
      _ = (ClassGroup.mk0 ⟨I, hI_nzd⟩ *
            ClassGroup.mk0 ⟨D * Ideal.map (τO (σ ^ 2)).toRingHom D, hDD_nzd⟩) ^ 2 := by
          rw [mul_pow]
      _ = 1 ^ 2 := by rw [hI_DD_one]
      _ = 1 := one_pow 2
  obtain ⟨α, hα_gen⟩ := (ClassGroup.mk0_eq_one_iff hI2_nzd).mp hI2_one
  have hα_span : I ^ 2 = Ideal.span {α} := by
    simpa only [Ideal.submodule_span_eq] using hα_gen
  have hy_fixed : (σ ^ 2) ((α : K) * (σ ^ 2) (α : K)) = (α : K) * (σ ^ 2) (α : K) := by
    rw [map_mul]
    have h4 : (σ ^ 2) ((σ ^ 2) (α : K)) = (α : K) := by
      have hpow : (σ ^ 2) ((σ ^ 2) (α : K)) = (σ ^ 4) (α : K) := by
        rw [show (σ ^ 4 : K ≃ₐ[ℚ] K) = σ ^ 2 * σ ^ 2 from by rw [← pow_add]]
        rfl
      rw [hpow, σ_four]
      rfl
    rw [h4, mul_comm]
  have hy_K₀ : (α : K) * (σ ^ 2) (α : K) ∈ K₀ := fixed_σ2 _ hy_fixed
  have hy_int : IsIntegral ℤ (⟨(α : K) * (σ ^ 2) (α : K), hy_K₀⟩ : K₀) := by
    have hOK : IsIntegral ℤ ((α * τO (σ ^ 2) α : 𝓞 K) : K) :=
      NumberField.RingOfIntegers.isIntegral_coe _
    have hcoe : ((α * τO (σ ^ 2) α : 𝓞 K) : K) = (α : K) * (σ ^ 2) (α : K) := by
      change (α : K) * ((τO (σ ^ 2) α : 𝓞 K) : K) = (α : K) * (σ ^ 2) (α : K)
      rw [τO_apply_coe]
    rw [hcoe] at hOK
    exact (isIntegral_algebraMap_iff K₀.val.injective).mp hOK
  let β : 𝓞 K₀ := ⟨⟨(α : K) * (σ ^ 2) (α : K), hy_K₀⟩, hy_int⟩
  have hβ_eq : ιO β = α * τO (σ ^ 2) α := by
    ext
    change (α : K) * (σ ^ 2) (α : K) = (α : K) * ((τO (σ ^ 2) α : 𝓞 K) : K)
    rw [τO_apply_coe]
  have hI_fix : Ideal.map (τO (σ ^ 2)).toRingHom I = I := by
    rw [hI_def, Ideal.map_map]
    congr 1
    exact RingHom.ext τO_σ2_ιO
  have hβ_span : Ideal.span {ιO β} = I ^ 4 := by
    calc Ideal.span {ιO β} = Ideal.span {α * τO (σ ^ 2) α} := by rw [hβ_eq]
      _ = Ideal.span {α} * Ideal.span {τO (σ ^ 2) α} :=
          (Ideal.span_singleton_mul_span_singleton α (τO (σ ^ 2) α)).symm
      _ = I ^ 2 * Ideal.map (τO (σ ^ 2)).toRingHom (I ^ 2) := by
          conv_rhs => rw [hα_span, Ideal.map_span, Set.image_singleton]
          rfl
      _ = I ^ 2 * (Ideal.map (τO (σ ^ 2)).toRingHom I) ^ 2 := by rw [Ideal.map_pow]
      _ = I ^ 2 * I ^ 2 := by rw [hI_fix]
      _ = I ^ 4 := by ring
  have hI_cube : I ^ 3 = Ideal.span {ιO (-6 + w₀)} := by
    rw [hI_def, ← Ideal.map_pow, q₁_cube, Ideal.map_span, Set.image_singleton]
  have hI4_le : Ideal.span {ιO β} ≤ Ideal.span {ιO (-6 + w₀)} := by
    rw [hβ_span, show I ^ 4 = I ^ 3 * I from by ring, hI_cube]
    exact Ideal.mul_le_left
  rw [Ideal.span_singleton_le_span_singleton] at hI4_le
  rcases hI4_le with ⟨δ_K, hδ_K⟩
  have h6w_ne0 : (-6 + w₀_K : K) ≠ 0 := by
    intro h0
    have h6 : w₀_K = 6 := by linear_combination h0
    have hsq : w₀_K ^ 2 - w₀_K - 57 = 0 := hw₀_K_sq
    rw [h6] at hsq
    norm_num at hsq
  have h6w_K_eq : (ιO (-6 + w₀) : 𝓞 K).1 = -6 + w₀_K := by
    change ((-6 + w₀ : 𝓞 K₀).1 : K) = -6 + w₀_K
    rw [show ((-6 + w₀ : 𝓞 K₀).1 : K) = (ιO (-6 + w₀) : 𝓞 K).1 from rfl,
      map_add, map_neg, map_ofNat, ιO_w₀]
    change ((-6 : 𝓞 K) : K) + (w₀_OK : K) = -6 + w₀_K
    push_cast
    rfl
  have hδ_K0 : (δ_K : K) ∈ K₀ := by
    have hmulK : (β.1 : K) = (-6 + w₀_K) * (δ_K : K) := by
      have := congr_arg Subtype.val hδ_K
      change (ιO β : 𝓞 K).1 = (ιO (-6 + w₀) : 𝓞 K).1 * (δ_K : K) at this
      rw [h6w_K_eq] at this
      exact this
    have hdiv : (δ_K : K) = (β.1 : K) / (-6 + w₀_K) := by
      rw [eq_div_iff h6w_ne0, mul_comm, hmulK]
    rw [hdiv]
    have hw_K0 : (-6 + w₀_K : K) ∈ K₀ := by
      rw [← w₀_K₀_coe]
      exact K₀.add_mem (K₀.neg_mem (K₀.algebraMap_mem 6)) w₀_K₀.2
    exact K₀.div_mem β.1.2 hw_K0
  have hδ_int : IsIntegral ℤ (⟨(δ_K : K), hδ_K0⟩ : K₀) := by
    have hOK : IsIntegral ℤ (δ_K : K) := NumberField.RingOfIntegers.isIntegral_coe δ_K
    exact (isIntegral_algebraMap_iff K₀.val.injective).mp hOK
  let δ : 𝓞 K₀ := ⟨⟨(δ_K : K), hδ_K0⟩, hδ_int⟩
  have hδ_eq : ιO δ = δ_K := Subtype.ext rfl
  have hI_norm : Ideal.absNorm I = 9 := by
    have hI_cube_norm : Ideal.absNorm (I ^ 3) = 9 ^ 3 := by
      rw [hI_cube, norm_Z_cast_span]
      have h6 : coeffA (-6 + w₀) = -6 ∧ coeffB (-6 + w₀) = 1 := by
        apply coeffAB_of_eq
        push_cast
        ring
      rw [h6.1, h6.2]
      norm_num
    have hpow : (Ideal.absNorm I) ^ 3 = 9 ^ 3 := by rw [← map_pow, hI_cube_norm]
    exact Nat.pow_left_injective (by norm_num) hpow
  have hδ_norm : Ideal.absNorm (Ideal.span {ιO δ}) = 9 := by
    have hmul_norm : Ideal.absNorm (Ideal.span {ιO β}) =
        Ideal.absNorm (Ideal.span {ιO (-6 + w₀)}) * Ideal.absNorm (Ideal.span {ιO δ}) := by
      rw [hδ_K, ← hδ_eq, ← Ideal.span_singleton_mul_span_singleton, map_mul]
    have hβ_norm : Ideal.absNorm (Ideal.span {ιO β}) = 9 ^ 4 := by
      rw [hβ_span, map_pow, hI_norm]
    have h6_norm : Ideal.absNorm (Ideal.span {ιO (-6 + w₀)}) = 9 ^ 3 := by
      rw [← hI_cube, map_pow, hI_norm]
    rw [hβ_norm, h6_norm] at hmul_norm
    nlinarith
  rw [norm_Z_cast_span] at hδ_norm
  have habs3 : (coeffA δ ^ 2 + coeffA δ * coeffB δ - 57 * coeffB δ ^ 2).natAbs = 3 :=
    Nat.pow_left_injective (by norm_num) (hδ_norm.trans (by norm_num : 9 = 3 ^ 2))
  exact no_norm_three (coeffA δ) (coeffB δ) habs3
