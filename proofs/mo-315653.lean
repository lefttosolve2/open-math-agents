import OMAStatements.S_mo_315653

namespace RadicalChains

open OMA.S_mo_315653
open scoped HahnSeries

set_option maxHeartbeats 500000 in
lemma finite_of_dcc_of_finiteDim (R : Type*) [CommRing R] [FiniteRingKrullDim R]
    (hd : WellFoundedLT (RadicalIdeals R)) : Finite (RadicalIdeals R) := by
  classical
  let N := (LTSeries.longestOf (PrimeSpectrum R)).length
  have hdim : ringKrullDim R = N := Order.krullDim_eq_length_of_finiteDimensionalOrder
  have hbound (p : PrimeSpectrum R) : p.asIdeal.height ≤ (N : ℕ∞) := by
    have hh := Ideal.height_le_ringKrullDim_of_ne_top p.isPrime.ne_top
    rw [hdim] at hh
    exact WithBot.coe_le_coe.mp hh
  have : Finite (PrimeSpectrum R) := by
    by_contra hn
    have : Infinite (PrimeSpectrum R) := not_finite_iff_infinite.mp hn
    let height : PrimeSpectrum R → Fin (N + 1) :=
      fun p => ⟨p.asIdeal.height.toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast (hbound p))⟩
    obtain ⟨n, hn⟩ := Finite.exists_infinite_fiber height
    let _ : Infinite { p : PrimeSpectrum R // height p = n } := hn
    let e := Infinite.natEmbedding { p : PrimeSpectrum R // height p = n }
    let q (i : ℕ) := (e i).val.asIdeal
    have hp (i : ℕ) : (q i).IsPrime := (e i).val.isPrime
    have hanti (i j : ℕ) (hij : i ≠ j) : ¬ q i ≤ q j := by
      intro h
      have hne : q i ≠ q j := by
        intro eq
        apply hij
        apply e.injective
        apply Subtype.ext
        exact PrimeSpectrum.ext eq
      have := hp i
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne h hne)
      have hfin (k : ℕ) : (q k).height ≠ ⊤ := (lt_of_le_of_lt (hbound (e k).val) (ENat.natCast_lt_top N)).ne
      have ht : (q i).height.toNat = (q j).height.toNat :=
        congrArg Fin.val ((e i).property.trans (e j).property.symm)
      rw [← ENat.natCast_toNat (hfin i), ← ENat.natCast_toNat (hfin j), ht] at hlt
      exact lt_irrefl _ hlt
    let I (i : ℕ) := (Finset.range i).inf q
    have hr (i : ℕ) : (I i).IsRadical := by
      induction i with
      | zero => simp [I, Ideal.IsRadical]
      | succ i hi =>
        rw [show I (i+1) = q i ⊓ I i by simp [I, Finset.range_add_one]]
        exact (hp i).isRadical.inf hi
    have hd' (i : ℕ) : I (i + 1) < I i := by
      rw [show I (i+1) = q i ⊓ I i by simp [I, Finset.range_add_one]]
      refine lt_of_le_of_ne inf_le_right fun eq => ?_
      have hqi : I i ≤ q i := eq ▸ inf_le_left
      obtain ⟨j, hj, hjq⟩ := (hp i).inf_le'.mp hqi
      exact hanti j i (Nat.ne_of_lt (Finset.mem_range.mp hj)) hjq
    exact not_strictAnti_of_wellFoundedLT (fun i => (⟨I i, hr i⟩ : RadicalIdeals R))
      (strictAnti_nat_of_succ_lt hd')
  refine Finite.of_injective (fun I : RadicalIdeals R => {p : PrimeSpectrum R | I.val ≤ p.asIdeal}) ?_
  intro I J h
  apply Subtype.ext
  have hmem (p : PrimeSpectrum R) : I.val ≤ p.asIdeal ↔ J.val ≤ p.asIdeal :=
    Set.ext_iff.mp h p
  have h' : { p : Ideal R | I.val ≤ p ∧ p.IsPrime } =
      { p : Ideal R | J.val ≤ p ∧ p.IsPrime } := by
    ext p
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨(hmem ⟨p, hprime⟩).mp hp, hprime⟩
    · rintro ⟨hp, hprime⟩
      exact ⟨(hmem ⟨p, hprime⟩).mpr hp, hprime⟩
  rw [← I.property.radical, ← J.property.radical, Ideal.radical_eq_sInf,
    Ideal.radical_eq_sInf, h']

abbrev ValueGroup := Lex (HahnSeries ℕ ℤ)
abbrev HahnField := HahnSeries ValueGroup ℚ

noncomputable def valuationRing : ValuationSubring HahnField :=
  (AddValuation.toValuation (HahnSeries.addVal ValueGroup ℚ)).valuationSubring

lemma order_nonneg_iff {x : HahnField} (hx : x ≠ 0) :
    x ∈ valuationRing ↔ 0 ≤ x.order := by
  change (0 : WithTop ValueGroup) ≤ x.orderTop ↔ _
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_le_coe]

lemma ord_nonneg (x : valuationRing) (hx : (x : HahnField) ≠ 0) :
    0 ≤ (x : HahnField).order := (order_nonneg_iff hx).mp x.property

noncomputable def valueRank (x : valuationRing) : WithTop ℕ :=
  (ofLex (x : HahnField).order).orderTop

lemma dvd_iff_order {x y : valuationRing}
    (hx : (x : HahnField) ≠ 0) (hy : (y : HahnField) ≠ 0) :
    x ∣ y ↔ (x : HahnField).order ≤ (y : HahnField).order := by
  constructor
  · rintro ⟨s, rfl⟩
    have hs : (s : HahnField) ≠ 0 := by
      intro h
      exact hy (by simp [h])
    change (x : HahnField).order ≤ ((x : HahnField) * (s : HahnField)).order
    rw [HahnSeries.order_mul hx hs]
    exact le_add_of_nonneg_right (ord_nonneg s hs)
  · intro h
    let t : HahnField := (y : HahnField) / (x : HahnField)
    have ht : t ≠ 0 := div_ne_zero hy hx
    have he : t * (x : HahnField) = y := div_mul_cancel₀ _ hx
    have hnn : 0 ≤ t.order := by
      rw [← add_le_add_iff_right (x : HahnField).order, zero_add,
        ← HahnSeries.order_mul ht hx, he]
      exact h
    refine ⟨⟨t, (order_nonneg_iff ht).mpr hnn⟩, Subtype.ext ?_⟩
    change (y : HahnField) = (x : HahnField) * t
    rw [mul_comm, he]

lemma mem_radical_span_iff_rank {x y : valuationRing}
    (hx : (x : HahnField) ≠ 0) (hy : (y : HahnField) ≠ 0) :
    y ∈ (Ideal.span {x}).radical ↔ valueRank y ≤ valueRank x := by
  simp only [Ideal.mem_radical_iff, Ideal.mem_span_singleton]
  have hpow (n : ℕ) : ((y ^ n : valuationRing) : HahnField) ≠ 0 := pow_ne_zero n hy
  simp only [dvd_iff_order hx (hpow _)]
  change (∃ n : ℕ, (x : HahnField).order ≤ ((y : HahnField)^n).order) ↔ _
  simp only [HahnSeries.order_pow]
  rw [valueRank, valueRank, ← HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    ← HahnSeries.archimedeanClassOrderIsoWithTop_apply, OrderIso.le_iff_le,
    ArchimedeanClass.mk_le_mk, abs_of_nonneg (ord_nonneg x hx), abs_of_nonneg (ord_nonneg y hy)]

noncomputable def rankCut (I : RadicalIdeals valuationRing) : Set (WithTop ℕ) :=
  { k | ∃ x : valuationRing, (x : HahnField) ≠ 0 ∧ x ∈ I.val ∧ k ≤ valueRank x }

lemma rankCutLower (I : RadicalIdeals valuationRing) : IsLowerSet (rankCut I) := by
  intro a b hab
  rintro ⟨x, hx, hI, hax⟩
  exact ⟨x, hx, hI, hab.trans hax⟩

lemma rankCut_le_iff (I J : RadicalIdeals valuationRing) :
    rankCut I ⊆ rankCut J ↔ I ≤ J := by
  constructor
  · intro h y hy
    by_cases hzero : (y : HahnField) = 0
    · have : y = 0 := Subtype.ext hzero
      exact this.symm ▸ J.val.zero_mem
    · obtain ⟨x, hx, hxJ, hxy⟩ := h (a := valueRank y) ⟨y, hzero, hy, le_rfl⟩
      have hsub : (Ideal.span {x}).radical ≤ J.val :=
        J.property.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hxJ)
      exact hsub ((mem_radical_span_iff_rank hx hzero).mpr hxy)
  · intro h k
    rintro ⟨x, hx, hi, hle⟩
    exact ⟨x, hx, h hi, hle⟩

lemma valuationDCC : WellFoundedLT (RadicalIdeals valuationRing) := by
  classical
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f, hf⟩
  have hs (n : ℕ) : rankCut (f (n + 1)) ⊂ rankCut (f n) :=
    lt_of_le_not_ge ((rankCut_le_iff _ _).mpr (hf n).le)
      (fun h => (hf n).not_ge ((rankCut_le_iff _ _).mp h))
  have hc (n : ℕ) : ∃ a, rankCut (f (n+1)) = Set.Iio a := by
    rcases (rankCutLower (f (n+1))).eq_univ_or_Iio with h | h
    · exact False.elim ((hs n).not_ge (h ▸ Set.subset_univ _))
    · exact h
  choose cut hcut using hc
  apply not_strictAnti_of_wellFoundedLT cut
  apply strictAnti_nat_of_succ_lt
  intro n
  have hsub := hs (n+1)
  rw [hcut (n+1), hcut n] at hsub
  exact lt_of_not_ge fun h => hsub.not_ge (Set.Iio_subset_Iio h)

noncomputable def exponent (n : ℕ) : ValueGroup := toLex (HahnSeries.single n (1 : ℤ))

lemma exponent_pos (n : ℕ) : 0 < exponent n := by
  apply HahnSeries.leadingCoeff_pos_iff.mp
  simp [exponent]

noncomputable def mono (n : ℕ) : valuationRing :=
  ⟨HahnSeries.single (exponent n) 1,
    (order_nonneg_iff (HahnSeries.single_ne_zero one_ne_zero)).mpr
      (by rw [HahnSeries.order_single one_ne_zero]; exact (exponent_pos n).le)⟩

lemma mono_ne_zero (n : ℕ) : (mono n : HahnField) ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

lemma rank_mono (n : ℕ) : valueRank (mono n) = n := by
  change (ofLex (HahnSeries.single (exponent n) (1:ℚ)).order).orderTop = n
  rw [HahnSeries.order_single one_ne_zero]
  exact HahnSeries.orderTop_single one_ne_zero

lemma valuationNotACC : ¬ WellFoundedGT (RadicalIdeals valuationRing) := by
  intro h
  let I (n : ℕ) : RadicalIdeals valuationRing :=
    ⟨(Ideal.span {mono n}).radical, Ideal.radical_isRadical _⟩
  have hsub (n : ℕ) : I n < I (n+1) := by
    have hle : I n ≤ I (n+1) :=
      (I (n+1)).property.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        ((mem_radical_span_iff_rank (mono_ne_zero (n+1)) (mono_ne_zero n)).mpr (by
          rw [rank_mono, rank_mono]
          exact WithTop.coe_le_coe.mpr (Nat.le_succ n))))
    refine lt_of_le_not_ge hle fun hge => ?_
    have hn : mono (n+1) ∈ (I (n+1)).val :=
      Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
    have ha := (mem_radical_span_iff_rank (mono_ne_zero n) (mono_ne_zero (n+1))).mp (hge hn)
    simp only [rank_mono] at ha
    exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp ha)
  exact not_strictMono_of_wellFoundedGT I (strictMono_nat_of_lt_succ hsub)

end RadicalChains

namespace RadicalChains

open OMA.S_mo_315653

universe u

lemma acc_of_dcc_of_boundedDim (R : Type u) [CommRing R]
    (hb : ∃ n, Ring.KrullDimLE n R)
    (hd : WellFoundedLT (RadicalIdeals R)) : WellFoundedGT (RadicalIdeals R) := by
  by_cases hR : Subsingleton R
  · have : Subsingleton (Ideal R) := inferInstance
    infer_instance
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    have hnb : ringKrullDim R ≠ ⊥ :=
      ne_bot_of_le_ne_bot (by simp : (0 : WithBot ℕ∞) ≠ ⊥) ringKrullDim_nonneg_of_nontrivial
    obtain ⟨n, hn⟩ := hb
    have hnt : ringKrullDim R ≠ ⊤ :=
      ne_top_of_le_ne_top
        (fun h => ENat.natCast_ne_top n (WithBot.coe_inj.mp h)) (Ring.krullDimLE_iff.mp hn)
    have : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr ⟨hnb, hnt⟩
    have := finite_of_dcc_of_finiteDim R hd
    infer_instance

end RadicalChains

open RadicalChains

theorem OMA.solution : type_of% @OMA.S_mo_315653.main := by
  exact ⟨⟨valuationRing, inferInstance, valuationDCC, valuationNotACC⟩,
    ⟨valuationRing, inferInstance, inferInstance, inferInstance, valuationDCC, valuationNotACC⟩,
    acc_of_dcc_of_boundedDim, fun R _ _ _ => acc_of_dcc_of_boundedDim R⟩
