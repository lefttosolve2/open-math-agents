import OMAStatements.S_mo_420181

open Polynomial Module MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped IntermediateField NNReal ENNReal BigOperators

namespace OMA.S_mo_420181

/-- The splitting field of the minimal polynomial of a primitive element is the normal closure. -/
private lemma normalClosure_eq_adjoin_roots (K : Type*) [Field K] [NumberField K]
    (x : K) (hx : ℚ⟮x⟯ = ⊤) :
    IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ) =
      IntermediateField.adjoin ℚ ((minpoly ℚ x).rootSet (AlgebraicClosure ℚ)) := by
  apply le_antisymm
  · rw [normalClosure_le_iff]
    rintro φ z ⟨y, rfl⟩
    have hy : y ∈ ℚ⟮x⟯ := by rw [hx]; exact IntermediateField.mem_top
    suffices h : ℚ⟮x⟯ ≤
        (IntermediateField.adjoin ℚ ((minpoly ℚ x).rootSet (AlgebraicClosure ℚ))).comap φ from h hy
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    change φ x ∈ IntermediateField.adjoin ℚ ((minpoly ℚ x).rootSet (AlgebraicClosure ℚ))
    exact IntermediateField.subset_adjoin ℚ _
      (Polynomial.rootSet_mapsTo φ (Polynomial.mem_rootSet.mpr
        ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval ℚ x⟩))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun w : K => ⟨Algebra.IsIntegral.isIntegral w, IsAlgClosed.splits _⟩)
      (Polynomial.mem_rootSet.mp hz).2
    exact φ.fieldRange_le_normalClosure ⟨x, hφ⟩

/-- The Mahler measure groups conjugates according to their infinite places. -/
private lemma mahlerMeasure_minpoly (K : Type*) [Field K] [NumberField K]
    (x : K) (hx : ℚ⟮x⟯ = ⊤) :
    ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure =
      ∏ w : InfinitePlace K, max 1 (w x) ^ mult w := by
  classical
  let q := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hmonic : q.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hsep : (minpoly ℚ x).Separable := Algebra.IsSeparable.isSeparable ℚ x
  have hnodup : q.roots.Nodup := nodup_roots (Separable.map hsep)
  have hinj : Function.Injective (fun φ : K →+* ℂ => φ x) := by
    intro φ ψ he
    apply (RingHom.equivRatAlgHom K ℂ).injective
    apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun _ => IsAlgClosed.splits _) x).mp hx
    exact he
  have hroots : Finset.univ.image (fun φ : K →+* ℂ => φ x) = q.roots.toFinset := by
    ext z
    have h := Set.ext_iff.mp (Embeddings.range_eval_eq_rootSet_minpoly K ℂ x) z
    simpa [q, rootSet_def, aroots_def] using h
  have hprod : (q.roots.map (fun a => max 1 ‖a‖)).prod =
      ∏ a ∈ q.roots.toFinset, max 1 ‖a‖ := by
    rw [Finset.prod_eq_multiset_prod]
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  change q.mahlerMeasure = _
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmonic.leadingCoeff, norm_one, one_mul,
    hprod, ← hroots,
    Finset.prod_image (fun _ _ _ _ h => hinj h),
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => max 1 ‖φ x‖)]
  have hfiber (w : InfinitePlace K) (φ : K →+* ℂ)
      (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ))) : max 1 ‖φ x‖ = max 1 (w x) := by
    rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  simp_rw [Finset.prod_congr rfl (hfiber _), Finset.prod_const, card_filter_mk_eq]

/-- A Minkowski body yields a primitive integer with all but one infinite place
strictly inside the unit disk. In degree five the exceptional place can be real. -/
private lemma bounded_generator (K : Type*) [Field K] [NumberField K]
    {n H : ℕ} (hn : finrank ℚ K = n) (hH : (discr K).natAbs ≤ H ^ 2) :
    ∃ y : 𝓞 K, ℚ⟮(y : K)⟯ = ⊤ ∧
      ∀ i, |(minpoly ℤ (y : K)).coeff i| ≤
        (((2 ^ n * H + 2) ^ (if n = 5 then 1 else 2) * n.choose (n / 2) : ℕ) : ℤ) := by
  classical
  let B : ℝ≥0 := (2 : ℝ≥0) ^ n * H + 1
  have hsqrt : (NNReal.sqrt ‖discr K‖₊ : ℝ≥0) ≤ H := by
    have hcast : ‖discr K‖₊ ≤ (H : ℝ≥0) ^ 2 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, ← Int.cast_abs]
      have hH' : |discr K| ≤ ((H ^ 2 : ℕ) : ℤ) := by
        rwa [← Int.natCast_natAbs, Nat.cast_le]
      rw [NNReal.coe_pow, NNReal.coe_natCast, ← Nat.cast_pow, ← Int.cast_natCast, Int.cast_le]
      exact hH'
    exact (NNReal.sqrt_le_iff_le_sq).2 hcast
  have hB : minkowskiBound K ↑1 < B := by
    have hle : minkowskiBound K ↑1 ≤ ((2 : ℝ≥0∞) ^ n * (H : ℝ≥0∞)) := by
      rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
        ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, hn,
        volume_fundamentalDomain_latticeBasis]
      calc
        _ = (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K *
              NNReal.sqrt ‖discr K‖₊) := mul_comm _ _
        _ ≤ (2 : ℝ≥0∞) ^ n * (1 * (H : ℝ≥0∞)) := by
          gcongr
          · exact pow_le_one₀ (by positivity) (by norm_num)
          · exact_mod_cast hsqrt
        _ = _ := by rw [one_mul]
    refine hle.trans_lt ?_
    rw [show (B : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ n * (H : ℝ≥0∞)) + 1 by
      simp [B]]
    exact ENNReal.lt_add_right (by finiteness) one_ne_zero
  have hexists : ∃ w : InfinitePlace K, n = 5 → IsReal w := by
    by_cases hfive : n = 5
    · by_contra! h
      have hs := sum_mult_eq (K := K)
      simp only [mult, if_neg (h _).2, Finset.sum_const, nsmul_eq_mul, hn, hfive] at hs
      omega
    · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      exact ⟨w, fun h => (hfive h).elim⟩
  obtain ⟨w₀, hw₅⟩ := hexists
  let T : ℕ := 2 ^ n * H + 2
  have hT : 1 ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by dsimp [T]; omega)
  have hTB : (B : ℝ) + 1 = (T : ℝ) := by
    simp [B, T, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  have hgen : ∃ y : 𝓞 K, ℚ⟮(y : K)⟯ = ⊤ ∧
      (∀ w : InfinitePlace K, w ≠ w₀ → w y < 1) ∧ w₀ y ≤ T := by
    by_cases hw₀ : IsReal w₀
    · have h : minkowskiBound K ↑1 < (convexBodyLTFactor K : ℝ≥0∞) * (B : ℝ≥0∞) :=
        hB.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K))
      have hbody : minkowskiBound K ↑1 <
          volume (convexBodyLT K (fun w => if w = w₀ then B else 1)) := by
        rw [convexBodyLT_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
        simp_rw [ite_pow, one_pow]
        rw [Finset.prod_ite_eq']
        simp_rw [Finset.notMem_erase, ite_false, mult, hw₀, ite_true, one_mul, pow_one]
        exact h
      obtain ⟨y, hy, hnorm⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hbody
      have hsmall (w : InfinitePlace K) (hw : w ≠ w₀) : w y < 1 := by
        simpa [hw] using hnorm w
      refine ⟨y, is_primitive_element_of_infinitePlace_lt hy (fun {w} hw => hsmall w hw)
        (Or.inl hw₀), hsmall, ?_⟩
      have hw : w₀ y < B := by simpa using hnorm w₀
      rw [← hTB]
      linarith
    · have hc := not_isReal_iff_isComplex.mp hw₀
      have h : minkowskiBound K ↑1 < (convexBodyLT'Factor K : ℝ≥0∞) * (B : ℝ≥0∞) :=
        hB.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K))
      have hbody : minkowskiBound K ↑1 <
          volume (convexBodyLT' K (fun w => if w = w₀ then NNReal.sqrt B else 1) ⟨w₀, hc⟩) := by
        rw [convexBodyLT'_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
        simp_rw [ite_pow, one_pow]
        rw [Finset.prod_ite_eq']
        simpa only [Finset.notMem_erase, ite_false, mult, hw₀, ite_true, one_mul,
          NNReal.sq_sqrt] using h
      obtain ⟨y, hy, hnorm, hre, him⟩ :=
        exists_ne_zero_mem_ringOfIntegers_lt' K ⟨w₀, hc⟩ hbody
      have hsmall (w : InfinitePlace K) (hw : w ≠ w₀) : w y < 1 := by
        simpa [hw] using hnorm w hw
      have him' : |(w₀.embedding y).im| < B := by
        simpa [← NNReal.coe_pow, NNReal.sq_sqrt] using him
      refine ⟨y, is_primitive_element_of_infinitePlace_lt hy (fun {w} hw => hsmall w hw)
        (Or.inr hre), hsmall, ?_⟩
      have hsq (t b : ℝ) (hb : 0 ≤ b) (ht : |t| < b) : t ^ 2 < b ^ 2 := by
        rw [← sq_abs t]
        exact (pow_lt_pow_iff_left₀ (abs_nonneg t) hb (by decide)).2 ht
      have hBnonneg : 0 ≤ (B : ℝ) := by positivity
      rw [← hTB, ← norm_embedding_eq]
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ (B : ℝ) + 1)
        (show 2 ≠ 0 by decide)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hsq _ 1 zero_le_one hre, hsq _ (B : ℝ) hBnonneg him']
  obtain ⟨y, hy, hsmall, hy₀⟩ := hgen
  have hmult : mult w₀ ≤ (if n = 5 then 1 else 2) := by
    by_cases hfive : n = 5
    · simp [hfive, (hw₅ hfive).mult_eq_one]
    · simp [hfive, mult]
      split_ifs <;> decide
  have hM : ((minpoly ℚ (y : K)).map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      (T : ℝ) ^ (if n = 5 then 1 else 2) := by
    rw [mahlerMeasure_minpoly K (y : K) hy]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
    have he : ∏ w ∈ Finset.univ.erase w₀, max 1 (w (y : K)) ^ mult w = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      rw [max_eq_left (hsmall w (Finset.ne_of_mem_erase hw)).le, one_pow]
    rw [he, one_mul]
    exact (pow_le_pow_left₀ (by positivity) (max_le hT hy₀) _).trans
      (pow_le_pow_right₀ hT hmult)
  refine ⟨y, hy, fun i => ?_⟩
  rw [← @Int.cast_le ℝ, Int.cast_abs]
  have hdegree : (minpoly ℚ (y : K)).natDegree = n :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).mp hy).trans hn
  calc
    _ = ‖(((minpoly ℚ (y : K)).map (algebraMap ℚ ℂ)).coeff i)‖ := by
      rw [coeff_map, norm_algebraMap', minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
        y.isIntegral_coe, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs]
    _ ≤ ((minpoly ℚ (y : K)).map (algebraMap ℚ ℂ)).natDegree.choose i *
        ((minpoly ℚ (y : K)).map (algebraMap ℚ ℂ)).mahlerMeasure :=
      norm_coeff_le_choose_mul_mahlerMeasure _ _
    _ ≤ (n.choose (n / 2) : ℝ) * (T : ℝ) ^ (if n = 5 then 1 else 2) := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hdegree]
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_middle i n) hM
        (mahlerMeasure_nonneg _) (by positivity)
    _ = _ := by simp [T, mul_comm]

/-- Pass to a root field, bound its discriminant in the tower, and recover the
original splitting field from the small integral generator. -/
private lemma encoding (n : ℕ) (D : ℤ) (hn : n = 5 ∨ n = 6)
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (hE : E ∈ fields n D) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree = n ∧
      (∀ i, |p.coeff i| ≤ (coeffBound n D : ℤ)) ∧
      E = IntermediateField.adjoin ℚ
        ((p.map (algebraMap ℤ ℚ)).rootSet (AlgebraicClosure ℚ)) := by
  classical
  obtain ⟨hNF, hdisc, ⟨f, hf, hdeg, hsplit⟩, ⟨hgal⟩⟩ := hE
  have : NumberField E := hNF
  have : f.IsSplittingField ℚ E := hsplit
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hf.separable
  have hEdegree : finrank ℚ E = n.factorial := by
    rw [← IsGalois.card_aut_eq_finrank]
    calc
      _ = Nat.card (Equiv.Perm (Fin n)) := Nat.card_congr hgal.toEquiv
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hroots : ((f.map (algebraMap ℚ E)).roots).card ≠ 0 := by
    rw [← (IsSplittingField.splits E f).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ E).injective, hdeg]
    omega
  have hroots' : (f.map (algebraMap ℚ E)).roots ≠ 0 := fun he => hroots (by simp [he])
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hroots'
  have hx' : aeval x f = 0 := by
    have hx'' := (mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℚ E).injective).2 hf.ne_zero)).mp hx
    simpa [Polynomial.IsRoot, eval_map_algebraMap] using hx''
  let K := ℚ⟮x⟯
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hgen : ℚ⟮xK⟯ = ⊤ := by
    apply IntermediateField.lift_injective K
    erw [IntermediateField.lift_adjoin, Set.image_singleton, IntermediateField.lift_top]
  have hfζ : f * C f.leadingCoeff⁻¹ = minpoly ℚ xK := by
    apply minpoly.eq_of_irreducible hf
    apply K.val.injective
    change K.val (aeval xK f) = K.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hx'
  have hKdegree : finrank ℚ K = n := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, ← hfζ] at hgen
    rw [mul_comm, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)), hdeg] at hgen
    exact hgen.symm
  have hrelative : finrank K E = n.factorial / n := by
    have hmul := finrank_mul_finrank ℚ K E
    rw [hKdegree, hEdegree] at hmul
    rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hdiv : (discr K).natAbs ^ (n.factorial / n) ∣ D.natAbs := by
    rw [← hdisc, ← hrelative, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      K (𝓞 K) E (𝓞 E)]
    exact dvd_mul_left _ _
  have hheight : D.natAbs < height n D ^ (2 * (n.factorial / n)) := by
    unfold height
    exact Nat.lt_pow_nthRoot_add_one
      (show 2 * (n.factorial / n) ≠ 0 by rcases hn with rfl | rfl <;> decide) D.natAbs
  have hroot : (discr K).natAbs ≤ height n D ^ 2 := by
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (hdisc ▸ discr_ne_zero E)) hdiv
    have hr : n.factorial / n ≠ 0 := by rcases hn with rfl | rfl <;> decide
    rw [pow_mul] at hheight
    exact ((pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hr).mp
      (hl.trans_lt hheight)).le
  obtain ⟨y, hy, hcoeff⟩ := bounded_generator K hKdegree hroot
  have hydegree : (minpoly ℤ (y : K)).natDegree = n := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hKdegree,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ y.isIntegral_coe,
      (minpoly.monic y.isIntegral_coe).natDegree_map] at hy
    exact hy
  refine ⟨minpoly ℤ (y : K), minpoly.monic y.isIntegral_coe, hydegree, hcoeff, ?_⟩
  erw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ y.isIntegral_coe]
  rw [← normalClosure_eq_adjoin_roots K (y : K) hy, normalClosure_eq_adjoin_roots K xK hgen,
    ← hfζ, IntermediateField.isSplittingField_iff.mp hsplit |>.2]
  rw [mul_comm f, rootSet_def, rootSet_def,
    aroots_C_mul f (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))]

private lemma iso_iff_eq {n : ℕ} {D : ℤ}
    {E₁ E₂ : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h₁ : E₁ ∈ fields n D) : Nonempty (E₁ ≃ₐ[ℚ] E₂) ↔ E₁ = E₂ := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨_, _, ⟨f, _, _, hsplit⟩, _⟩ := h₁
    have : f.IsSplittingField ℚ E₁ := hsplit
    exact (IntermediateField.isSplittingField_iff.mp hsplit).2.trans
      (IntermediateField.isSplittingField_iff.mp
        (IsSplittingField.of_algEquiv E₂ f e)).2.symm
  · rintro rfl
    exact ⟨AlgEquiv.refl⟩

end OMA.S_mo_420181

open OMA.S_mo_420181

theorem OMA.solution : type_of% @OMA.S_mo_420181.main := by
  intro n D hn
  classical
  choose p hpMonic hpDegree hpBound hpField using
    fun E : fields n D => encoding n D hn E.1 E.2
  let codes : fields n D → Fin n → Set.Icc (-(coeffBound n D : ℤ)) (coeffBound n D : ℤ) :=
    fun E i => ⟨(p E).coeff i, abs_le.mp (hpBound E i)⟩
  have hinj : Function.Injective codes := by
    intro E₁ E₂ he
    have hp : p E₁ = p E₂ := by
      ext i
      by_cases hi : i < n
      · exact congrArg Subtype.val (congrFun he ⟨i, hi⟩)
      · rcases eq_or_lt_of_le (Nat.le_of_not_gt hi) with rfl | hi
        · exact ((hpDegree E₁) ▸ (hpMonic E₁).coeff_natDegree).trans
            (((hpDegree E₂) ▸ (hpMonic E₂).coeff_natDegree).symm)
        · rw [coeff_eq_zero_of_natDegree_lt ((hpDegree E₁).trans_lt hi),
            coeff_eq_zero_of_natDegree_lt ((hpDegree E₂).trans_lt hi)]
    apply Subtype.ext
    rw [hpField E₁, hpField E₂, hp]
  have : Finite (fields n D) := Finite.of_injective codes hinj
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_, fun _ h₁ _ _ => iso_iff_eq h₁, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    refine (Nat.card_le_card_of_injective codes hinj).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    have hcard : Fintype.card ↥(Set.Icc (-(coeffBound n D : ℤ)) (coeffBound n D : ℤ)) =
        (Finset.Icc (-(coeffBound n D : ℤ)) (coeffBound n D : ℤ)).card := by
      let e : ↥(Set.Icc (-(coeffBound n D : ℤ)) (coeffBound n D : ℤ)) ≃
          ↥(Finset.Icc (-(coeffBound n D : ℤ)) (coeffBound n D : ℤ)) :=
        Equiv.subtypeEquivRight fun _ => Finset.mem_Icc.symm
      exact (Fintype.card_congr e).trans (Fintype.card_coe _)
    rw [hcard, Int.card_Icc]
    congr 1
    omega
  · intro L _ _ hD hf hgal
    let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let e := φ.equivFieldRange
    have hNF : NumberField φ.fieldRange := @NumberField.mk _ _ inferInstance
      (FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective)
    obtain ⟨f, hf, hdeg, hsplit⟩ := hf
    obtain ⟨g⟩ := hgal
    have : f.IsSplittingField ℚ L := hsplit
    refine ⟨φ.fieldRange, ⟨hNF, ?_, ⟨f, hf, hdeg, ?_⟩,
      ⟨e.autCongr.symm.trans g⟩⟩, ⟨e⟩⟩
    · exact (discr_eq_discr_of_algEquiv L e).symm.trans hD
    · exact IsSplittingField.of_algEquiv _ f e
