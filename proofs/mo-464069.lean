import OMAStatements.S_mo_464069
-- Problem: Proof of: No rapid filter is Lebesgue measurable
-- Proof originally by @kent234535 (closed PR #249009, rejected only for filing order); recovered and re-checked.

open MeasureTheory Filter Set OMA.S_mo_464069

namespace MokobodzkiProof

private instance instIsProbFairCoin : IsProbabilityMeasure fairCoin := by
  unfold fairCoin; infer_instance

private instance instIsProbCantorMeasure : IsProbabilityMeasure cantorMeasure := by
  unfold cantorMeasure; infer_instance

private instance instRegularCantorMeasure : cantorMeasure.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace (ℕ → Bool) := inferInstance
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure cantorMeasure

private abbrev cyl (I : Finset ℕ) (S : Set (I → Bool)) : Set (ℕ → Bool) :=
  cylinder (α := fun _ : ℕ => Bool) I S

private lemma ennreal_pow_inv_two_anti {a b : ℕ} (h : a ≤ b) :
    (2 : ENNReal)⁻¹ ^ b ≤ (2 : ENNReal)⁻¹ ^ a :=
  pow_le_pow_of_le_one zero_le (by norm_num) h

private lemma ennreal_mul_le_cancel_left {c a b : ENNReal} (hc0 : c ≠ 0) (hcT : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  calc a = c⁻¹ * (c * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
    _ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h zero_le
    _ = b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]

private lemma ennreal_mul_lt_left {c a b : ENNReal} (hc0 : c ≠ 0) (hcT : c ≠ ⊤)
    (h : a < b) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact ENNReal.mul_lt_mul_left hc0 hcT h

/-! ### Section 1: Cylinder measures on Cantor space -/

private lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ENNReal)⁻¹ := by
  rw [fairCoin, PMF.toMeasure_apply_singleton _ b (MeasurableSet.of_discrete)]
  simp [PMF.uniformOfFintype_apply]

private lemma cyl_biUnion_finset (I : Finset ℕ) (S : Finset (I → Bool)) :
    cyl I (S : Set (I → Bool)) = ⋃ s ∈ S, cyl I ({s} : Set (I → Bool)) := by
  ext x; simp [cyl, mem_cylinder]

private lemma measurableSet_cyl (I : Finset ℕ) (S : Set (I → Bool)) :
    MeasurableSet (cyl I S) := by
  rw [cyl, cylinder]
  exact MeasurableSet.of_discrete.preimage (measurable_pi_lambda _ fun k => measurable_pi_apply k.1)

private lemma cantorMeasure_cyl_singleton (I : Finset ℕ) (s : I → Bool) :
    cantorMeasure (cyl I ({s} : Set (I → Bool))) = (2 : ENNReal)⁻¹ ^ I.card := by
  rw [cantorMeasure, cyl, Measure.infinitePi_cylinder _ (MeasurableSet.of_discrete),
    Measure.pi_singleton]
  simp [fairCoin_singleton]

private lemma cantorMeasure_cyl_finset (I : Finset ℕ) (S : Finset (I → Bool)) :
    cantorMeasure (cyl I (S : Set (I → Bool))) =
      (S.card : ENNReal) * (2 : ENNReal)⁻¹ ^ I.card := by
  rw [cyl_biUnion_finset, measure_biUnion_finset]
  · simp [cantorMeasure_cyl_singleton]
  · intro s _ t _ hst
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxs hxt
    simp only [cyl, mem_cylinder, Set.mem_singleton_iff] at hxs hxt
    exact hst (hxs.symm.trans hxt)
  · intro s _
    exact measurableSet_cyl I {s}

/-! ### Section 2: Coordinatewise XOR and measure preservation -/

private def xorMap (P : ℕ → Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => xor (P i) (x i)

private lemma xorMap_involutive (P : ℕ → Bool) : Function.Involutive (xorMap P) := by
  intro x; funext i; dsimp only [xorMap]; cases P i <;> cases x i <;> rfl

private lemma xorMap_comp (P Q : ℕ → Bool) (x : ℕ → Bool) :
    xorMap P (xorMap Q x) = xorMap (fun i => xor (P i) (Q i)) x := by
  funext i; dsimp only [xorMap]; cases P i <;> cases Q i <;> cases x i <;> rfl

private lemma xorMap_continuous (P : ℕ → Bool) : Continuous (xorMap P) :=
  continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i)

private lemma xorMap_measurable (P : ℕ → Bool) : Measurable (xorMap P) :=
  (xorMap_continuous P).measurable

private lemma fairCoin_map_xor (b : Bool) : Measure.map (xor b) fairCoin = fairCoin := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_finite (xor b)) (MeasurableSet.of_discrete)]
  have h1 : fairCoin (xor b ⁻¹' s) =
      ∑ a ∈ Finset.univ.filter (fun a => xor b a ∈ s), fairCoin {a} := by
    have hset : xor b ⁻¹' s =
        ⋃ a ∈ Finset.univ.filter (fun a => xor b a ∈ s), ({a} : Set Bool) := by
      ext a; simp
    rw [hset, measure_biUnion_finset]
    · intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
    · intro _ _; exact MeasurableSet.of_discrete
  have h2 : fairCoin s = ∑ a ∈ Finset.univ.filter (fun a => a ∈ s), fairCoin {a} := by
    have hset : s = ⋃ a ∈ Finset.univ.filter (fun a => a ∈ s), ({a} : Set Bool) := by
      ext a; simp
    conv_lhs => rw [hset]
    rw [measure_biUnion_finset]
    · intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
    · intro _ _; exact MeasurableSet.of_discrete
  rw [h1, h2]
  simp only [fairCoin_singleton, Finset.sum_const, nsmul_eq_mul]
  congr 1
  refine congrArg Nat.cast ?_
  refine Finset.card_bij (fun a _ => xor b a) ?_ ?_ ?_
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro a₁ _ a₂ _ h; cases b <;> cases a₁ <;> cases a₂ <;> simp_all
  · intro a ha; refine ⟨xor b a, ?_, ?_⟩
    · simp at ha ⊢; cases b <;> cases a <;> simp_all
    · cases b <;> cases a <;> rfl

private lemma cantorMeasure_map_xor (P : ℕ → Bool) :
    Measure.map (xorMap P) cantorMeasure = cantorMeasure := by
  change Measure.map (fun x i => xor (P i) (x i)) (Measure.infinitePi (fun _ : ℕ => fairCoin)) =
    Measure.infinitePi (fun _ : ℕ => fairCoin)
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairCoin)
    (f := fun i => xor (P i)) (fun i => measurable_of_finite (xor (P i)))]
  congr 1
  funext i
  exact fairCoin_map_xor (P i)

private lemma cantorMeasure_preimage_xor (P : ℕ → Bool) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    cantorMeasure (xorMap P ⁻¹' E) = cantorMeasure E := by
  conv_rhs => rw [← cantorMeasure_map_xor P]
  rw [Measure.map_apply (xorMap_measurable P) hE]

/-! ### Section 3: Prefix closures, finite flips, and the zero-one law -/

private def prefixClose (S : Set (ℕ → Bool)) (m : ℕ) : Set (ℕ → Bool) :=
  {y : ℕ → Bool | ∃ x ∈ S, ∀ i < m, x i = y i}

private def finFlip (S : Set (ℕ → Bool)) (n : ℕ) : Set (ℕ → Bool) :=
  {y : ℕ → Bool | ∃ x ∈ S, ∀ i ≥ n, x i = y i}

private lemma subset_prefixClose (S : Set (ℕ → Bool)) (m : ℕ) : S ⊆ prefixClose S m :=
  fun x hx => ⟨x, hx, fun _ _ => rfl⟩

private lemma prefixClose_antitone (S : Set (ℕ → Bool)) : Antitone (prefixClose S) := by
  intro m₁ m₂ hle y ⟨x, hx, hxy⟩
  exact ⟨x, hx, fun i hi => hxy i (lt_of_lt_of_le hi hle)⟩

private lemma prefixClose_eq_cyl (S : Set (ℕ → Bool)) (m : ℕ) :
    prefixClose S m =
      cyl (Finset.range m) {s : Finset.range m → Bool | ∃ x ∈ S, ∀ i : Finset.range m, x i = s i} := by
  ext y
  simp only [prefixClose, cyl, mem_ofPred_eq, mem_cylinder]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, fun i => hxy i.1 (Finset.mem_range.mp i.2)⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, fun i hi => hxy ⟨i, Finset.mem_range.mpr hi⟩⟩

private lemma measurableSet_prefixClose (S : Set (ℕ → Bool)) (m : ℕ) :
    MeasurableSet (prefixClose S m) := by
  rw [prefixClose_eq_cyl]
  exact measurableSet_cyl _ _

private lemma finFlip_monotone (S : Set (ℕ → Bool)) : Monotone (finFlip S) := by
  intro n₁ n₂ hle y ⟨x, hx, hxy⟩
  exact ⟨x, hx, fun i hi => hxy i (le_trans hle hi)⟩

private lemma subset_finFlip (S : Set (ℕ → Bool)) (n : ℕ) : S ⊆ finFlip S n :=
  fun x hx => ⟨x, hx, fun _ _ => rfl⟩

private lemma finFlip_eq_biUnion_xor (S : Set (ℕ → Bool)) (n : ℕ) :
    finFlip S n =
      ⋃ (P : Finset.range n → Bool),
        xorMap (fun i => if h : i < n then P ⟨i, Finset.mem_range.mpr h⟩ else false) '' S := by
  ext y
  simp only [finFlip, mem_ofPred_eq, mem_iUnion, mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨fun i => xor (x i.1) (y i.1), x, hx, ?_⟩
    funext i
    by_cases hi : i < n
    · simp only [xorMap, hi, dite_true]
      cases x i <;> cases y i <;> rfl
    · simp only [xorMap, hi, dite_false, Bool.false_xor]
      exact hxy i (Nat.not_lt.mp hi)
  · rintro ⟨P, x, hx, rfl⟩
    refine ⟨x, hx, fun i hi => ?_⟩
    have hlt : ¬ i < n := Nat.not_lt.mpr hi
    simp [xorMap, hlt]

private lemma isCompact_finFlip {K : Set (ℕ → Bool)} (hK : IsCompact K) (n : ℕ) :
    IsCompact (finFlip K n) := by
  rw [finFlip_eq_biUnion_xor]
  exact isCompact_iUnion fun _ => hK.image (xorMap_continuous _)

private lemma iInter_prefixClose_eq {K : Set (ℕ → Bool)} (hK : IsCompact K) :
    (⋂ m : ℕ, prefixClose K m) = K := by
  apply Subset.antisymm
  · intro y hy
    simp only [mem_iInter, prefixClose, mem_ofPred_eq] at hy
    choose x hx hxy using hy
    have htend : Tendsto x atTop (nhds y) := by
      rw [tendsto_pi_nhds]
      intro i
      refine tendsto_atTop_of_eventually_const (i₀ := i + 1) ?_
      intro m hm
      exact hxy m i (Nat.lt_of_succ_le hm)
    exact hK.isClosed.mem_of_tendsto htend (Eventually.of_forall hx)
  · intro x hx
    simp only [mem_iInter]
    exact fun m => subset_prefixClose K m hx

private lemma tendsto_cantorMeasure_prefixClose {K : Set (ℕ → Bool)} (hK : IsCompact K) :
    Tendsto (fun m => cantorMeasure (prefixClose K m)) atTop (nhds (cantorMeasure K)) := by
  have h := tendsto_measure_iInter_atTop (μ := cantorMeasure)
    (fun m => (measurableSet_prefixClose K m).nullMeasurableSet)
    (prefixClose_antitone K)
    ⟨0, measure_ne_top cantorMeasure _⟩
  rwa [iInter_prefixClose_eq hK] at h

private lemma tendsto_cantorMeasure_prefixClose_diff {K : Set (ℕ → Bool)} (hK : IsCompact K) :
    Tendsto (fun m => cantorMeasure (prefixClose K m \ K)) atTop (nhds 0) := by
  have h1 := tendsto_cantorMeasure_prefixClose hK
  have hsub : ∀ m, cantorMeasure (prefixClose K m \ K) =
      cantorMeasure (prefixClose K m) - cantorMeasure K := fun m =>
    measure_sdiff (subset_prefixClose K m) hK.measurableSet.nullMeasurableSet
      (measure_ne_top cantorMeasure K)
  simp_rw [hsub]
  have h0 : cantorMeasure K - cantorMeasure K = 0 := tsub_self _
  rw [← h0]
  exact ENNReal.Tendsto.sub h1 tendsto_const_nhds (Or.inr (measure_ne_top cantorMeasure K))

private lemma prefixClose_finFlip_self {K : Set (ℕ → Bool)} (hne : K.Nonempty) (n : ℕ) :
    prefixClose (finFlip K n) n = Set.univ := by
  ext y
  simp only [prefixClose, finFlip, mem_ofPred_eq, mem_univ, iff_true]
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun i => if i < n then y i else x₀ i, ?_, fun i hi => by simp [hi]⟩
  exact ⟨x₀, hx₀, fun i hi => by simp [Nat.not_lt.mpr hi]⟩

private lemma zero_one_law {E : Set (ℕ → Bool)} (hEm : MeasurableSet E)
    (hEinv : ∀ (S : Finset ℕ) (x : ℕ → Bool),
      xorMap (fun i => decide (i ∈ S)) x ∈ E ↔ x ∈ E) :
    cantorMeasure E = 0 ∨ cantorMeasure E = 1 := by
  by_cases h0 : cantorMeasure E = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < cantorMeasure E := pos_iff_ne_zero.mpr h0
    have hcyl_eq : ∀ (m : ℕ) (s t : Finset.range m → Bool),
        cantorMeasure (E ∩ cyl (Finset.range m) {s}) =
        cantorMeasure (E ∩ cyl (Finset.range m) {t}) := by
      intro m s t
      let S : Finset ℕ := (Finset.range m).filter (fun i =>
        if h : i < m then xor (s ⟨i, Finset.mem_range.mpr h⟩) (t ⟨i, Finset.mem_range.mpr h⟩)
        else false)
      let P : ℕ → Bool := fun i => decide (i ∈ S)
      have hpre : xorMap P ⁻¹' (E ∩ cyl (Finset.range m) {t}) =
          E ∩ cyl (Finset.range m) {s} := by
        ext x
        simp only [mem_preimage, mem_inter_iff, cyl, mem_cylinder, mem_singleton_iff]
        refine and_congr (hEinv S x) ?_
        constructor
        · intro h
          funext i
          have hi : i.1 < m := Finset.mem_range.mp i.2
          have h1 := congr_fun h i
          change xorMap P x i.1 = t i at h1
          change x i.1 = s i
          simp only [xorMap, P, S, Finset.mem_filter, Finset.mem_range, hi, true_and,
            dite_true] at h1
          cases hs : s i <;> cases ht : t i <;> cases hx : x i.1 <;> simp_all
        · intro h
          funext i
          have hi : i.1 < m := Finset.mem_range.mp i.2
          have h1 := congr_fun h i
          change x i.1 = s i at h1
          change xorMap P x i.1 = t i
          simp only [xorMap, P, S, Finset.mem_filter, Finset.mem_range, hi, true_and, dite_true]
          cases hs : s i <;> cases ht : t i <;> cases hx : x i.1 <;> simp_all
      rw [← hpre, cantorMeasure_preimage_xor P (hEm.inter (measurableSet_cyl _ _))]
    have hcyl_prod : ∀ (m : ℕ) (s : Finset.range m → Bool),
        cantorMeasure (E ∩ cyl (Finset.range m) {s}) =
        cantorMeasure (cyl (Finset.range m) {s}) * cantorMeasure E := by
      intro m s
      have hunion : E = ⋃ t ∈ (Finset.univ : Finset (Finset.range m → Bool)),
          (E ∩ cyl (Finset.range m) {t}) := by
        ext x
        simp only [mem_iUnion, Finset.mem_univ, mem_inter_iff, cyl, mem_cylinder,
          mem_singleton_iff]
        constructor
        · intro hx; exact ⟨(Finset.range m).restrict x, trivial, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      have hsum : cantorMeasure E =
          ∑ t : Finset.range m → Bool, cantorMeasure (E ∩ cyl (Finset.range m) {t}) := by
        conv_lhs => rw [hunion]
        rw [measure_biUnion_finset]
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          simp only [mem_inter_iff, cyl, mem_cylinder, mem_singleton_iff] at hx₁ hx₂
          exact hne (hx₁.2.symm.trans hx₂.2)
        · intro _ _; exact hEm.inter (measurableSet_cyl _ _)
      have hconst : ∑ t : Finset.range m → Bool,
          cantorMeasure (E ∩ cyl (Finset.range m) {t}) =
          ((2 : ENNReal) ^ m) * cantorMeasure (E ∩ cyl (Finset.range m) {s}) := by
        simp_rw [hcyl_eq m _ s]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hconst] at hsum
      rw [cantorMeasure_cyl_singleton, Finset.card_range, hsum, ← mul_assoc, ← mul_pow]
      have h2 : (2 : ENNReal)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [h2, one_pow, one_mul]
    have hfin_union : ∀ (m : ℕ) (T : Finset (Finset.range m → Bool)),
        cantorMeasure (E ∩ cyl (Finset.range m) (T : Set (Finset.range m → Bool))) =
        cantorMeasure (cyl (Finset.range m) (T : Set (Finset.range m → Bool))) *
          cantorMeasure E := by
      intro m T
      rw [cyl_biUnion_finset, Set.inter_iUnion₂, measure_biUnion_finset, measure_biUnion_finset]
      · simp_rw [hcyl_prod, Finset.sum_mul]
      · intro s _ t _ hst
        change Disjoint _ _
        rw [Set.disjoint_left]; intro x hx hy
        simp only [cyl, mem_cylinder, mem_singleton_iff] at hx hy
        exact hst (hx.symm.trans hy)
      · intro _ _; exact measurableSet_cyl _ _
      · intro s _ t _ hst
        change Disjoint _ _
        rw [Set.disjoint_left]; intro x hx hy
        simp only [mem_inter_iff, cyl, mem_cylinder, mem_singleton_iff] at hx hy
        exact hst (hx.2.symm.trans hy.2)
      · intro _ _; exact hEm.inter (measurableSet_cyl _ _)
    obtain ⟨K, hKE, hKcomp, hKpos⟩ :=
      hEm.exists_lt_isCompact_of_ne_top (measure_ne_top cantorMeasure E) hpos
    have hK_le : ∀ m : ℕ, cantorMeasure K ≤ cantorMeasure (prefixClose K m) * cantorMeasure E := by
      intro m
      classical
      let T : Finset (Finset.range m → Bool) :=
        Finset.univ.filter (fun s => ∃ x ∈ K, ∀ i : Finset.range m, x i = s i)
      have hpre : prefixClose K m = cyl (Finset.range m) (T : Set (Finset.range m → Bool)) := by
        rw [prefixClose_eq_cyl]
        congr 1; ext s; simp [T]
      calc cantorMeasure K
          ≤ cantorMeasure (E ∩ prefixClose K m) :=
            measure_mono (Set.subset_inter hKE (subset_prefixClose K m))
        _ = cantorMeasure (prefixClose K m) * cantorMeasure E := by
            rw [hpre]; exact hfin_union m T
    have htend : Tendsto (fun m => cantorMeasure (prefixClose K m) * cantorMeasure E) atTop
        (nhds (cantorMeasure K * cantorMeasure E)) :=
      ENNReal.Tendsto.mul_const (tendsto_cantorMeasure_prefixClose hKcomp)
        (Or.inr (measure_ne_top cantorMeasure E))
    have hlim : cantorMeasure K ≤ cantorMeasure K * cantorMeasure E :=
      ge_of_tendsto htend (Eventually.of_forall hK_le)
    have hE_le1 : cantorMeasure E ≤ 1 := by
      calc cantorMeasure E ≤ cantorMeasure Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have h1_le : 1 ≤ cantorMeasure E := by
      by_contra hlt
      push Not at hlt
      have hstrict : cantorMeasure K * cantorMeasure E < cantorMeasure K * 1 :=
        ennreal_mul_lt_left hKpos.ne' (measure_ne_top cantorMeasure K) hlt
      rw [mul_one] at hstrict
      exact not_lt_of_ge hlim hstrict
    exact le_antisymm hE_le1 h1_le

private lemma tendsto_cantorMeasure_compl_finFlip {K : Set (ℕ → Bool)}
    (hK : IsCompact K) (hKpos : 0 < cantorMeasure K) :
    Tendsto (fun n => cantorMeasure ((finFlip K n)ᶜ)) atTop (nhds 0) := by
  let U : Set (ℕ → Bool) := ⋃ n : ℕ, finFlip K n
  have hUm : MeasurableSet U :=
    MeasurableSet.iUnion fun n => (isCompact_finFlip hK n).measurableSet
  have hUinv : ∀ (S : Finset ℕ) (x : ℕ → Bool),
      xorMap (fun i => decide (i ∈ S)) x ∈ U ↔ x ∈ U := by
    have hdir : ∀ (S : Finset ℕ) (x : ℕ → Bool),
        x ∈ U → xorMap (fun i => decide (i ∈ S)) x ∈ U := by
      intro S x hx
      simp only [U, mem_iUnion] at hx ⊢
      obtain ⟨n, y, hy, hxy⟩ := hx
      let m := max n (S.sup id + 1)
      refine ⟨m, y, hy, fun i hi => ?_⟩
      have hi1 : i ≥ n := le_trans (le_max_left _ _) hi
      have hi2 : i ∉ S := by
        intro hmem
        have hle : i ≤ S.sup id := Finset.le_sup (f := id) hmem
        have : S.sup id + 1 ≤ i := le_trans (le_max_right _ _) hi
        omega
      simp only [xorMap, hi2, decide_false, Bool.false_xor]
      exact hxy i hi1
    intro S x
    constructor
    · intro h
      have h2 := hdir S _ h
      rwa [xorMap_involutive] at h2
    · exact hdir S x
  have hUpos : 0 < cantorMeasure U :=
    lt_of_lt_of_le hKpos (measure_mono ((subset_finFlip K 0).trans (subset_iUnion _ 0)))
  have hU1 : cantorMeasure U = 1 :=
    (zero_one_law hUm hUinv).resolve_left hUpos.ne'
  have htendU : Tendsto (fun n => cantorMeasure (finFlip K n)) atTop (nhds 1) := by
    rw [← hU1]
    exact tendsto_measure_iUnion_atTop (finFlip_monotone K)
  have hcompl : ∀ n, cantorMeasure ((finFlip K n)ᶜ) = 1 - cantorMeasure (finFlip K n) := by
    intro n
    rw [measure_compl (isCompact_finFlip hK n).measurableSet (measure_ne_top cantorMeasure _),
      measure_univ]
  simp_rw [hcompl]
  rw [← tsub_self (1 : ENNReal)]
  exact ENNReal.Tendsto.sub tendsto_const_nhds htendU (Or.inr ENNReal.one_ne_top)

/-! ### Section 4: Compact positive-measure subset outside `filterSet F` -/

private lemma filterSet_xor_finset {F : Filter ℕ} (hF : F ≤ Filter.cofinite)
    (S : Finset ℕ) (x : ℕ → Bool) :
    xorMap (fun i => decide (i ∈ S)) x ∈ filterSet F ↔ x ∈ filterSet F := by
  have hdir : ∀ y : ℕ → Bool, y ∈ filterSet F →
      xorMap (fun i => decide (i ∈ S)) y ∈ filterSet F := by
    intro y hy
    have hcof : (S : Set ℕ)ᶜ ∈ F := by
      refine hF ?_
      rw [Filter.mem_cofinite, compl_compl]
      exact S.finite_toSet
    have hinter : {k : ℕ | y k = true} ∩ (S : Set ℕ)ᶜ ∈ F := F.inter_sets hy hcof
    refine F.sets_of_superset hinter ?_
    intro k ⟨hyk, hkS⟩
    have hnot : k ∉ S := hkS
    simp only [mem_ofPred_eq, xorMap, hnot, decide_false, Bool.false_xor]
    exact hyk
  constructor
  · intro h; have h2 := hdir _ h; rwa [xorMap_involutive] at h2
  · exact hdir x

private lemma exists_compact_disjoint_filterSet {F : Filter ℕ} (hFne : F.NeBot)
    (hFcof : F ≤ Filter.cofinite) (hmeas : NullMeasurableSet (filterSet F) cantorMeasure) :
    ∃ K : Set (ℕ → Bool), IsCompact K ∧ 0 < cantorMeasure K ∧ Disjoint K (filterSet F) := by
  obtain ⟨E, hEm, hEae⟩ := hmeas
  let E' : Set (ℕ → Bool) :=
    ⋂ (S : Finset ℕ), xorMap (fun i => decide (i ∈ S)) ⁻¹' E
  have hE'm : MeasurableSet E' :=
    MeasurableSet.iInter fun S => hEm.preimage (xorMap_measurable _)
  have hE'inv : ∀ (S : Finset ℕ) (x : ℕ → Bool),
      xorMap (fun i => decide (i ∈ S)) x ∈ E' ↔ x ∈ E' := by
    have hdir : ∀ (S : Finset ℕ) (x : ℕ → Bool),
        x ∈ E' → xorMap (fun i => decide (i ∈ S)) x ∈ E' := by
      intro S x hx
      simp only [E', mem_iInter, mem_preimage] at hx ⊢
      intro T
      rw [xorMap_comp]
      have hT : (fun i => xor (decide (i ∈ T)) (decide (i ∈ S))) =
          (fun i => decide (i ∈ symmDiff T S)) := by
        funext i
        by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S <;> simp [Finset.mem_symmDiff, h1, h2]
      rw [hT]
      exact hx (symmDiff T S)
    intro S x
    constructor
    · intro h; have h2 := hdir S _ h; rwa [xorMap_involutive] at h2
    · exact hdir S x
  have hE'ae : (filterSet F : Set (ℕ → Bool)) =ᵐ[cantorMeasure] E' := by
    have hS : ∀ S : Finset ℕ,
        (filterSet F : Set (ℕ → Bool)) =ᵐ[cantorMeasure]
          (xorMap (fun i => decide (i ∈ S)) ⁻¹' E) := by
      intro S
      have hmp : MeasurePreserving (xorMap (fun i => decide (i ∈ S))) cantorMeasure cantorMeasure :=
        ⟨xorMap_measurable _, cantorMeasure_map_xor _⟩
      have hpre_eq : xorMap (fun i => decide (i ∈ S)) ⁻¹' filterSet F = filterSet F := by
        ext x; exact filterSet_xor_finset hFcof S x
      rw [← hpre_eq]
      exact hmp.quasiMeasurePreserving.preimage_ae_eq hEae
    have hall : ∀ᵐ x ∂cantorMeasure, ∀ S : Finset ℕ,
        (x ∈ filterSet F) = (x ∈ xorMap (fun i => decide (i ∈ S)) ⁻¹' E) :=
      ae_all_iff.mpr hS
    filter_upwards [hall] with x hx
    exact propext ⟨fun h => mem_iInter.mpr fun S => (hx S).mp h,
      fun h => (hx ∅).mpr (mem_iInter.mp h ∅)⟩
  have hE'0 : cantorMeasure E' = 0 := by
    rcases zero_one_law hE'm hE'inv with h0 | h1
    · exact h0
    · exfalso
      let neg : (ℕ → Bool) → (ℕ → Bool) := xorMap (fun _ => true)
      have hmp : MeasurePreserving neg cantorMeasure cantorMeasure :=
        ⟨xorMap_measurable _, cantorMeasure_map_xor _⟩
      have hneg_ae : neg ⁻¹' filterSet F =ᵐ[cantorMeasure] neg ⁻¹' E' :=
        hmp.quasiMeasurePreserving.preimage_ae_eq hE'ae
      have hdisj : filterSet F ∩ neg ⁻¹' filterSet F = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, filterSet, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hx hnx
        have hinter := F.inter_sets hx hnx
        have hempty : {k : ℕ | x k = true} ∩ {k : ℕ | neg x k = true} = ∅ := by
          ext k
          simp only [mem_inter_iff, mem_ofPred_eq, neg, xorMap, Bool.true_xor,
            mem_empty_iff_false, iff_false, not_and]
          intro h1; simp [h1]
        rw [hempty] at hinter
        exact hFne.ne (Filter.empty_mem_iff_bot.mp hinter)
      have hinter_ae : ((E' ∩ neg ⁻¹' E') : Set (ℕ → Bool)) =ᵐ[cantorMeasure] (∅ : Set (ℕ → Bool)) := by
        filter_upwards [hE'ae, hneg_ae] with x hx1 hx2
        have hmem_empty : x ∉ filterSet F ∩ neg ⁻¹' filterSet F := by rw [hdisj]; exact id
        exact propext ⟨fun ⟨h1x, h2x⟩ => hmem_empty ⟨hx1.mpr h1x, hx2.mpr h2x⟩, False.elim⟩
      have hmeas_inter0 : cantorMeasure (E' ∩ neg ⁻¹' E') = 0 := by
        rw [measure_congr hinter_ae, measure_empty]
      have hneg1 : cantorMeasure (neg ⁻¹' E') = 1 := by
        rw [cantorMeasure_preimage_xor _ hE'm, h1]
      have hcompl0 : cantorMeasure (E'ᶜ) = 0 := by
        rw [measure_compl hE'm (measure_ne_top cantorMeasure _), measure_univ, h1, tsub_self]
      have hneg_compl0 : cantorMeasure ((neg ⁻¹' E')ᶜ) = 0 := by
        rw [measure_compl (hE'm.preimage (xorMap_measurable _)) (measure_ne_top cantorMeasure _),
          measure_univ, hneg1, tsub_self]
      have huniv_le : cantorMeasure (Set.univ : Set (ℕ → Bool)) ≤ 0 := by
        calc cantorMeasure Set.univ
            ≤ cantorMeasure ((E' ∩ neg ⁻¹' E') ∪ (E'ᶜ ∪ (neg ⁻¹' E')ᶜ)) := by
              refine measure_mono fun x _ => ?_
              by_cases h1x : x ∈ E' <;> by_cases h2x : x ∈ neg ⁻¹' E' <;> simp [h1x, h2x]
          _ ≤ cantorMeasure (E' ∩ neg ⁻¹' E') +
                (cantorMeasure (E'ᶜ) + cantorMeasure ((neg ⁻¹' E')ᶜ)) :=
              (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
          _ = 0 := by rw [hmeas_inter0, hcompl0, hneg_compl0]; simp
      rw [measure_univ] at huniv_le
      exact one_ne_zero (le_antisymm huniv_le zero_le)
  have hF0 : cantorMeasure (filterSet F) = 0 := by
    rw [measure_congr hE'ae, hE'0]
  let N := toMeasurable cantorMeasure (filterSet F)
  have hNm : MeasurableSet N := measurableSet_toMeasurable cantorMeasure (filterSet F)
  have hFN : filterSet F ⊆ N := subset_toMeasurable cantorMeasure (filterSet F)
  have hN0 : cantorMeasure N = 0 := by rw [measure_toMeasurable]; exact hF0
  have hNc1 : cantorMeasure Nᶜ = 1 := by
    rw [measure_compl hNm (measure_ne_top cantorMeasure _), measure_univ, hN0, tsub_zero]
  obtain ⟨K, hKNc, hKcomp, hKpos⟩ :=
    hNm.compl.exists_lt_isCompact_of_ne_top (measure_ne_top cantorMeasure _)
      (r := 0) (by rw [hNc1]; norm_num)
  refine ⟨K, hKcomp, hKpos, ?_⟩
  rw [Set.disjoint_left]
  intro x hxK hxF
  exact hKNc hxK (hFN hxF)

/-! ### Section 5: Bartoszyński–Talagrand smallness theorem (Part 2) -/

private def cylOf (I : Finset ℕ) (x : ℕ → Bool) : Set (ℕ → Bool) :=
  cyl I ({(fun k : I => x k)} : Set (I → Bool))

private lemma mem_cylOf_iff (I : Finset ℕ) (x y : ℕ → Bool) :
    y ∈ cylOf I x ↔ ∀ k ∈ I, y k = x k := by
  simp only [cylOf, cyl, mem_cylinder, mem_singleton_iff, funext_iff, Subtype.forall]
  rfl

private lemma cantorMeasure_cylOf (I : Finset ℕ) (x : ℕ → Bool) :
    cantorMeasure (cylOf I x) = (2 : ENNReal)⁻¹ ^ I.card :=
  cantorMeasure_cyl_singleton I (fun k : I => x k)

private def dependsOnPrefix (m : ℕ) (E : Set (ℕ → Bool)) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < m, x i = y i) → (x ∈ E ↔ y ∈ E)

private lemma dependsOnPrefix_prefixClose (S : Set (ℕ → Bool)) (m : ℕ) :
    dependsOnPrefix m (prefixClose S m) := by
  intro x y hxy
  simp only [prefixClose, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, hzx⟩; exact ⟨z, hz, fun i hi => (hzx i hi).trans (hxy i hi)⟩
  · rintro ⟨z, hz, hzy⟩; exact ⟨z, hz, fun i hi => (hzy i hi).trans (hxy i hi).symm⟩

private lemma dependsOnPrefix_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {E : Set (ℕ → Bool)}
    (hE : dependsOnPrefix m₁ E) : dependsOnPrefix m₂ E :=
  fun x y hxy => hE x y fun i hi => hxy i (lt_of_lt_of_le hi hle)

private lemma dependsOnPrefix_diff {m : ℕ} {E₁ E₂ : Set (ℕ → Bool)}
    (h₁ : dependsOnPrefix m E₁) (h₂ : dependsOnPrefix m E₂) :
    dependsOnPrefix m (E₁ \ E₂) :=
  fun x y hxy => and_congr (h₁ x y hxy) (not_congr (h₂ x y hxy))

private lemma dependsOnPrefix_iUnion {m : ℕ} {ι : Type*} {E : ι → Set (ℕ → Bool)}
    (hE : ∀ i, dependsOnPrefix m (E i)) : dependsOnPrefix m (⋃ i, E i) := by
  intro x y hxy
  simp only [mem_iUnion]
  exact exists_congr fun i => hE i x y hxy

private lemma dependsOnPrefix_cylOf {I : Finset ℕ} {m : ℕ} (hI : ∀ k ∈ I, k < m) (x : ℕ → Bool) :
    dependsOnPrefix m (cylOf I x) := by
  intro y z hyz
  simp only [mem_cylOf_iff]
  exact forall₂_congr fun k hk => by rw [hyz k (hI k hk)]

private lemma dependsOnPrefix_cyl_singleton {I : Finset ℕ} {m : ℕ} (hI : ∀ k ∈ I, k < m)
    (s : I → Bool) : dependsOnPrefix m (cyl I {s}) := by
  intro y z hyz
  simp only [cyl, mem_cylinder, mem_singleton_iff, funext_iff, Subtype.forall]
  exact forall₂_congr fun k hk => by
    change y k = s ⟨k, hk⟩ ↔ z k = s ⟨k, hk⟩
    rw [hyz k (hI k hk)]

private lemma dependsOnPrefix_inter {m : ℕ} {E₁ E₂ : Set (ℕ → Bool)}
    (h₁ : dependsOnPrefix m E₁) (h₂ : dependsOnPrefix m E₂) :
    dependsOnPrefix m (E₁ ∩ E₂) :=
  fun x y hxy => and_congr (h₁ x y hxy) (h₂ x y hxy)

private lemma cantorMeasure_ge_of_nonempty_prefix {m : ℕ} {E : Set (ℕ → Bool)}
    (hE : dependsOnPrefix m E) (hne : E.Nonempty) :
    (2 : ENNReal)⁻¹ ^ m ≤ cantorMeasure E := by
  obtain ⟨x, hx⟩ := hne
  have hsub : cylOf (Finset.range m) x ⊆ E := by
    intro y hy
    rw [mem_cylOf_iff] at hy
    exact (hE x y fun i hi => (hy i (Finset.mem_range.mpr hi)).symm).mp hx
  calc (2 : ENNReal)⁻¹ ^ m
      = cantorMeasure (cylOf (Finset.range m) x) := by
        rw [cantorMeasure_cylOf, Finset.card_range]
    _ ≤ cantorMeasure E := measure_mono hsub

private lemma measure_inter_cyl_sum (I : Finset ℕ) (S : Finset (I → Bool))
    {E : Set (ℕ → Bool)} (hEm : MeasurableSet E) :
    cantorMeasure (cyl I (S : Set (I → Bool)) ∩ E) =
      ∑ s ∈ S, cantorMeasure (cyl I ({s} : Set (I → Bool)) ∩ E) := by
  rw [cyl_biUnion_finset, Set.iUnion₂_inter, measure_biUnion_finset]
  · intro s _ t _ hst
    change Disjoint _ _
    rw [Set.disjoint_left]; intro x hx hy
    simp only [mem_inter_iff, cyl, mem_cylinder, mem_singleton_iff] at hx hy
    exact hst (hx.1.symm.trans hy.1)
  · intro _ _; exact (measurableSet_cyl _ _).inter hEm

private lemma exists_pow_two_inv_lt (r : ℝ) (hr : 0 < r) :
    ∃ m : ℕ, (2 : ENNReal)⁻¹ ^ m < ENNReal.ofReal r := by
  have h0 : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (h0.eventually (gt_mem_nhds hr)).exists
  refine ⟨m, ?_⟩
  have hcast : ((2 : ENNReal)⁻¹) ^ m = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hcast]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hm

private lemma bartoszynski_talagrand {F : Filter ℕ} (hFne : F.NeBot)
    (hFcof : F ≤ Filter.cofinite) (hmeas : NullMeasurableSet (filterSet F) cantorMeasure)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (I : ℕ → Finset ℕ) (J : (n : ℕ) → Finset (I n → Bool)),
      Pairwise (fun m n => Disjoint (I m) (I n)) ∧
      (∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) < ENNReal.ofReal (ε n)) ∧
      (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n) := by
  classical
  obtain ⟨K, hKcomp, hKpos, hKdisj⟩ := exists_compact_disjoint_filterSet hFne hFcof hmeas
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hKpos
    exact lt_irrefl _ hKpos
  -- Antitone positive envelope δ ≤ ε
  let δ : ℕ → ℝ := Nat.rec (ε 0) (fun k prev => min prev (ε (k + 1)))
  have hδ_pos : ∀ k, 0 < δ k := by
    intro k; induction k with
    | zero => exact hε 0
    | succ k ih => exact lt_min ih (hε (k + 1))
  have hδ_le : ∀ k, δ k ≤ ε k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun k => min_le_left _ _
  -- Strictly increasing exponents M k with 2^(-M k) < δ k and M k ≥ k + 4
  have hM_step : ∀ k prev : ℕ, ∃ m : ℕ, max (prev + 1) (k + 4) ≤ m ∧
      (2 : ENNReal)⁻¹ ^ m < ENNReal.ofReal (δ k) := by
    intro k prev
    obtain ⟨m₀, hm₀⟩ := exists_pow_two_inv_lt (δ k) (hδ_pos k)
    refine ⟨max m₀ (max (prev + 1) (k + 4)), le_max_right _ _, ?_⟩
    exact lt_of_le_of_lt (ennreal_pow_inv_two_anti (le_max_left _ _)) hm₀
  let M : ℕ → ℕ := Nat.rec (Classical.choose (hM_step 0 0))
    (fun k prev => Classical.choose (hM_step (k + 1) prev))
  have hM_lt : ∀ k, (2 : ENNReal)⁻¹ ^ (M k) < ENNReal.ofReal (δ k) := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (hM_step 0 0)).2
    | succ k => exact (Classical.choose_spec (hM_step (k + 1) (M k))).2
  have hM_ge : ∀ k, k + 4 ≤ M k := by
    intro k; cases k with
    | zero => exact le_trans (le_max_right _ _) (Classical.choose_spec (hM_step 0 0)).1
    | succ k => exact le_trans (le_max_right _ _) (Classical.choose_spec (hM_step (k + 1) (M k))).1
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (le_trans (le_max_left _ _) (Classical.choose_spec (hM_step (k + 1) (M k))).1)
  -- Inductive construction of n : ℕ → ℕ using Fin-indexed prefixes
  have hn_step : ∀ (k : ℕ) (ns : Fin (k + 1) → ℕ),
      ∃ m : ℕ, ns ⟨k, Nat.lt_succ_self k⟩ < m ∧
        (∀ p : Fin (k + 1),
          cantorMeasure (prefixClose (finFlip K (ns p)) m \ finFlip K (ns p)) ≤
            (2 : ENNReal)⁻¹ ^ (ns ⟨k, Nat.lt_succ_self k⟩ + 3 * M (k + 2) + 10)) ∧
        cantorMeasure ((finFlip K m)ᶜ) ≤
          (2 : ENNReal)⁻¹ ^ (ns ⟨k, Nat.lt_succ_self k⟩ + 3 * M (k + 2) + 10) := by
    intro k ns
    let bound : ENNReal := (2 : ENNReal)⁻¹ ^ (ns ⟨k, Nat.lt_succ_self k⟩ + 3 * M (k + 2) + 10)
    have hbound_pos : 0 < bound := ENNReal.pow_pos (by norm_num) _
    have h1 : ∀ p : Fin (k + 1), ∀ᶠ m in atTop,
        cantorMeasure (prefixClose (finFlip K (ns p)) m \ finFlip K (ns p)) ≤ bound := by
      intro p
      have ht := tendsto_cantorMeasure_prefixClose_diff (isCompact_finFlip hKcomp (ns p))
      exact (ht.eventually (gt_mem_nhds hbound_pos)).mono fun m hm => le_of_lt hm
    have h1all : ∀ᶠ m in atTop, ∀ p : Fin (k + 1),
        cantorMeasure (prefixClose (finFlip K (ns p)) m \ finFlip K (ns p)) ≤ bound :=
      eventually_all.mpr h1
    have h2 : ∀ᶠ m in atTop, cantorMeasure ((finFlip K m)ᶜ) ≤ bound :=
      ((tendsto_cantorMeasure_compl_finFlip hKcomp hKpos).eventually
        (gt_mem_nhds hbound_pos)).mono fun m hm => le_of_lt hm
    have h3 : ∀ᶠ m in atTop, ns ⟨k, Nat.lt_succ_self k⟩ < m :=
      eventually_gt_atTop _
    obtain ⟨m, hm1, hm2, hm3⟩ := (h1all.and (h2.and h3)).exists
    exact ⟨m, hm3, hm1, hm2⟩
  let recSeq : (k : ℕ) → (Fin (k + 1) → ℕ) :=
    Nat.rec (fun _ => 0) fun k prev =>
      Fin.snoc (α := fun _ => ℕ) prev (Classical.choose (hn_step k prev))
  let n : ℕ → ℕ := fun k => recSeq k ⟨k, Nat.lt_succ_self k⟩
  have hn_succ_eq : ∀ k, n (k + 1) = Classical.choose (hn_step k (recSeq k)) := by
    intro k
    change Fin.snoc (α := fun _ => ℕ) (recSeq k) (Classical.choose (hn_step k (recSeq k)))
      (Fin.last (k + 1)) = _
    exact Fin.snoc_last _ _
  have hrec_eq : ∀ k (i : Fin (k + 1)), recSeq k i = n i.1 := by
    intro k
    induction k with
    | zero =>
      intro i
      have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi; rfl
    | succ k ih =>
      intro i
      by_cases hi : i.1 < k + 1
      · have hsnoc : recSeq (k + 1) i = recSeq k ⟨i.1, hi⟩ := by
          have h1 : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          conv_lhs => rw [h1]
          exact Fin.snoc_castSucc (α := fun _ => ℕ) (Classical.choose (hn_step k (recSeq k)))
            (recSeq k) ⟨i.1, hi⟩
        rw [hsnoc, ih ⟨i.1, hi⟩]
      · have hval : i.1 = k + 1 := by
          have hlt := i.2
          omega
        have heq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hval
        subst heq; rfl
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    rw [hn_succ_eq k]
    exact (Classical.choose_spec (hn_step k (recSeq k))).1
  have hn_bound1 : ∀ k p, p ≤ k →
      cantorMeasure (prefixClose (finFlip K (n p)) (n (k + 1)) \ finFlip K (n p)) ≤
        (2 : ENNReal)⁻¹ ^ (n k + 3 * M (k + 2) + 10) := by
    intro k p hpk
    have hspec := (Classical.choose_spec (hn_step k (recSeq k))).2.1 ⟨p, Nat.lt_succ_of_le hpk⟩
    rw [hn_succ_eq k]
    simpa only [hrec_eq k] using hspec
  have hn_bound2 : ∀ k,
      cantorMeasure ((finFlip K (n (k + 1)))ᶜ) ≤
        (2 : ENNReal)⁻¹ ^ (n k + 3 * M (k + 2) + 10) := by
    intro k
    have hspec := (Classical.choose_spec (hn_step k (recSeq k))).2.2
    rw [hn_succ_eq k]
    simpa only [hrec_eq k] using hspec
  -- Define intervals I k = [n k, n (k + 1)) and sets A k
  let I : ℕ → Finset ℕ := fun k => Finset.Ico (n k) (n (k + 1))
  have hI_disj : Pairwise (fun a b => Disjoint (I a) (I b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [I, Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : n (a + 1) ≤ n b := hn_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : n (b + 1) ≤ n a := hn_strict.monotone (Nat.succ_le_of_lt hgt)
      omega
  have hI_card : ∀ k, (I k).card = n (k + 1) - n k := fun k => Nat.card_Ico (n k) (n (k + 1))
  let A : ℕ → Set (ℕ → Bool) := fun k =>
    ⋃ p ∈ Finset.range (k + 1),
      prefixClose (finFlip K (n p)) (n k) \ prefixClose (finFlip K (n p)) (n (k + 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
      (measurableSet_prefixClose _ _).diff (measurableSet_prefixClose _ _)
  have hA_dep : ∀ k, dependsOnPrefix (n (k + 1)) (A k) := by
    intro k
    have hsub : A k = ⋃ p : Finset.range (k + 1),
        prefixClose (finFlip K (n p.1)) (n k) \ prefixClose (finFlip K (n p.1)) (n (k + 1)) := by
      ext x; simp [A]
    rw [hsub]
    refine dependsOnPrefix_iUnion fun p => dependsOnPrefix_diff ?_ ?_
    · exact dependsOnPrefix_mono (hn_strict.monotone (Nat.le_succ k))
        (dependsOnPrefix_prefixClose _ _)
    · exact dependsOnPrefix_prefixClose _ _
  have hA_meas_le : ∀ k, 1 ≤ k →
      cantorMeasure (A k) ≤ (2 : ENNReal)⁻¹ ^ (n (k - 1) + 2 * M (k + 1) + 10) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : A (j + 1) ⊆
        (finFlip K (n (j + 1)))ᶜ ∪
        ⋃ p ∈ Finset.range (j + 1),
          (prefixClose (finFlip K (n p)) (n (j + 1)) \ finFlip K (n p)) := by
      intro x hx
      simp only [A, mem_iUnion, Finset.mem_range, Set.mem_sdiff] at hx
      obtain ⟨p, hp, hx1, hx2⟩ := hx
      by_cases hpeq : p = j + 1
      · left
        subst hpeq
        intro hmem
        exact hx2 (subset_prefixClose _ _ hmem)
      · right
        have hplt : p < j + 1 := by omega
        simp only [mem_iUnion, Finset.mem_range, Set.mem_sdiff]
        exact ⟨p, hplt, hx1, fun hmem => hx2 (subset_prefixClose _ _ hmem)⟩
    have hsum_le : cantorMeasure (A (j + 1)) ≤
        ((j + 2 : ℕ) : ENNReal) * (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) := by
      calc cantorMeasure (A (j + 1))
          ≤ cantorMeasure ((finFlip K (n (j + 1)))ᶜ) +
              ∑ p ∈ Finset.range (j + 1),
                cantorMeasure (prefixClose (finFlip K (n p)) (n (j + 1)) \ finFlip K (n p)) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
        _ ≤ (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) +
              ∑ _p ∈ Finset.range (j + 1),
                (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) :=
            add_le_add (hn_bound2 j) (Finset.sum_le_sum fun p hp =>
              hn_bound1 j p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
        _ = ((j + 2 : ℕ) : ENNReal) * (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hj2_le : ((j + 2 : ℕ) : ENNReal) ≤ (2 : ENNReal) ^ (M (j + 2)) := by
      have hnat : j + 2 ≤ 2 ^ (M (j + 2)) := by
        have h1 : j + 2 ≤ M (j + 2) := by have := hM_ge (j + 2); omega
        exact le_trans h1 (Nat.lt_two_pow_self.le)
      exact_mod_cast hnat
    have hsplit : (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) =
        (2 : ENNReal)⁻¹ ^ (M (j + 2)) * (2 : ENNReal)⁻¹ ^ (n j + 2 * M (j + 2) + 10) := by
      rw [← pow_add]; congr 1; omega
    calc cantorMeasure (A (j + 1))
        ≤ (2 : ENNReal) ^ (M (j + 2)) * (2 : ENNReal)⁻¹ ^ (n j + 3 * M (j + 2) + 10) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hj2_le zero_le)
      _ = ((2 : ENNReal) * (2 : ENNReal)⁻¹) ^ (M (j + 2)) *
            (2 : ENNReal)⁻¹ ^ (n j + 2 * M (j + 2) + 10) := by
          rw [hsplit, ← mul_assoc, ← mul_pow]
      _ = (2 : ENNReal)⁻¹ ^ (n j + 2 * M (j + 2) + 10) := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  -- Define B1, B2, B on I k for k ≥ 1
  let B1 : (k : ℕ) → Finset (I k → Bool) := fun k =>
    Finset.univ.filter fun s =>
      (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) * (2 : ENNReal)⁻¹ ^ (I k).card ≤
        cantorMeasure (cyl (I k) {s} ∩ A (k + 1))
  let B2 : (k : ℕ) → Finset (I k → Bool) := fun k =>
    Finset.univ.filter fun s =>
      (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) * (2 : ENNReal)⁻¹ ^ (I k).card ≤
        cantorMeasure (cyl (I k) {s} ∩ A k)
  let B : (k : ℕ) → Finset (I k → Bool) := fun k => B1 k ∪ B2 k
  have hB1_le : ∀ k, 1 ≤ k →
      cantorMeasure (cyl (I k) (B1 k : Set (I k → Bool))) ≤
        (2 : ENNReal)⁻¹ ^ (M (k + 1) + 5) := by
    intro k _
    have hmul : (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) *
        cantorMeasure (cyl (I k) (B1 k : Set (I k → Bool))) ≤
        cantorMeasure (A (k + 1)) := by
      calc (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) *
              cantorMeasure (cyl (I k) (B1 k : Set (I k → Bool)))
          = ∑ _s ∈ B1 k, (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) * (2 : ENNReal)⁻¹ ^ (I k).card := by
            rw [cantorMeasure_cyl_finset, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ s ∈ B1 k, cantorMeasure (cyl (I k) {s} ∩ A (k + 1)) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
        _ = cantorMeasure (cyl (I k) (B1 k : Set (I k → Bool)) ∩ A (k + 1)) :=
            (measure_inter_cyl_sum (I k) (B1 k) (hA_meas (k + 1))).symm
        _ ≤ cantorMeasure (A (k + 1)) := measure_mono Set.inter_subset_right
    have hA : cantorMeasure (A (k + 1)) ≤
        (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) * (2 : ENNReal)⁻¹ ^ (M (k + 1) + 5) := by
      have h1 := hA_meas_le (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hMle : M (k + 1) ≤ M (k + 2) := hM_strict.monotone (Nat.le_succ (k + 1))
      have hexp : (n k + M (k + 1) + 5) + (M (k + 1) + 5) ≤ n k + 2 * M (k + 2) + 10 := by omega
      rw [← pow_add]
      exact h1.trans (ennreal_pow_inv_two_anti hexp)
    exact ennreal_mul_le_cancel_left (ENNReal.pow_ne_zero (by norm_num) _)
      (ENNReal.pow_ne_top (by norm_num)) (hmul.trans hA)
  have hB2_le : ∀ k, 1 ≤ k →
      cantorMeasure (cyl (I k) (B2 k : Set (I k → Bool))) ≤
        (2 : ENNReal)⁻¹ ^ (M k + 5) := by
    intro k hk
    have hmul : (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) *
        cantorMeasure (cyl (I k) (B2 k : Set (I k → Bool))) ≤
        cantorMeasure (A k) := by
      calc (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) *
              cantorMeasure (cyl (I k) (B2 k : Set (I k → Bool)))
          = ∑ _s ∈ B2 k, (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) * (2 : ENNReal)⁻¹ ^ (I k).card := by
            rw [cantorMeasure_cyl_finset, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ s ∈ B2 k, cantorMeasure (cyl (I k) {s} ∩ A k) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
        _ = cantorMeasure (cyl (I k) (B2 k : Set (I k → Bool)) ∩ A k) :=
            (measure_inter_cyl_sum (I k) (B2 k) (hA_meas k)).symm
        _ ≤ cantorMeasure (A k) := measure_mono Set.inter_subset_right
    have hA : cantorMeasure (A k) ≤
        (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) * (2 : ENNReal)⁻¹ ^ (M k + 5) := by
      have h1 := hA_meas_le k hk
      have hMle : M k ≤ M (k + 1) := hM_strict.monotone (Nat.le_succ k)
      have hexp : (n (k - 1) + M k + 5) + (M k + 5) ≤ n (k - 1) + 2 * M (k + 1) + 10 := by omega
      rw [← pow_add]
      exact h1.trans (ennreal_pow_inv_two_anti hexp)
    exact ennreal_mul_le_cancel_left (ENNReal.pow_ne_zero (by norm_num) _)
      (ENNReal.pow_ne_top (by norm_num)) (hmul.trans hA)
  have hB_lt : ∀ k, 1 ≤ k →
      cantorMeasure (cyl (I k) (B k : Set (I k → Bool))) < ENNReal.ofReal (δ k) := by
    intro k hk
    have hunion : cyl (I k) (B k : Set (I k → Bool)) =
        cyl (I k) (B1 k : Set (I k → Bool)) ∪ cyl (I k) (B2 k : Set (I k → Bool)) := by
      ext x; simp [B, cyl, mem_cylinder]
    have hMle : M k + 5 ≤ M (k + 1) + 5 :=
      Nat.add_le_add_right (hM_strict.monotone (Nat.le_succ k)) 5
    have hsum : cantorMeasure (cyl (I k) (B k : Set (I k → Bool))) ≤
        (2 : ENNReal)⁻¹ ^ (M k + 4) := by
      calc cantorMeasure (cyl (I k) (B k : Set (I k → Bool)))
          ≤ cantorMeasure (cyl (I k) (B1 k : Set (I k → Bool))) +
              cantorMeasure (cyl (I k) (B2 k : Set (I k → Bool))) := by
            rw [hunion]; exact measure_union_le _ _
        _ ≤ (2 : ENNReal)⁻¹ ^ (M (k + 1) + 5) + (2 : ENNReal)⁻¹ ^ (M k + 5) :=
            add_le_add (hB1_le k hk) (hB2_le k hk)
        _ ≤ (2 : ENNReal)⁻¹ ^ (M k + 5) + (2 : ENNReal)⁻¹ ^ (M k + 5) :=
            add_le_add (ennreal_pow_inv_two_anti hMle) le_rfl
        _ = (2 : ENNReal)⁻¹ ^ (M k + 4) := by
            rw [← two_mul, show M k + 5 = 1 + (M k + 4) by omega, pow_add, pow_one, ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact lt_of_le_of_lt (hsum.trans (ennreal_pow_inv_two_anti (by omega))) (hM_lt k)
  -- Case split: does every x ∈ filterSet F belong to infinitely many B k?
  by_cases hcase : ∀ x ∈ filterSet F, ∀ N : ℕ, ∃ k ≥ N, (fun i : I k => x i) ∈ B k
  · -- Case 1: shift by +1 so k ≥ 1 everywhere
    refine ⟨fun r => I (r + 1), fun r => B (r + 1), ?_, ?_, ?_⟩
    · intro a b hab
      exact hI_disj (show a + 1 ≠ b + 1 by omega)
    · intro r
      exact lt_of_lt_of_le (hB_lt (r + 1) (Nat.succ_le_succ (Nat.zero_le r)))
        (ENNReal.ofReal_le_ofReal ((hδ_anti (Nat.le_succ r)).trans (hδ_le r)))
    · intro x hx N
      obtain ⟨k, hk, hmem⟩ := hcase x hx (N + 1)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      exact ⟨r, by omega, hmem⟩
  · -- Case 2: fix x ∈ filterSet F and k₀ ≥ 1 such that x ∉ B k for all k ≥ k₀
    push Not at hcase
    obtain ⟨x, hxF, k₀', hk₀'⟩ := hcase
    let k₀ := max k₀' 1
    have hx_notB : ∀ k ≥ k₀, (fun i : I k => x i) ∉ B k :=
      fun k hk => hk₀' k (le_trans (le_max_left _ _) hk)
    let C1 : (k : ℕ) → Finset (I k → Bool) := fun k =>
      Finset.univ.filter fun s =>
        (cyl (I k) {s} ∩ cylOf (I (k + 1)) x ∩ A (k + 1)).Nonempty
    let C2 : (k : ℕ) → Finset (I k → Bool) := fun k =>
      Finset.univ.filter fun s =>
        (cyl (I k) {s} ∩ cylOf (I (k - 1)) x ∩ A k).Nonempty
    let C : (k : ℕ) → Finset (I k → Bool) := fun k => C1 k ∪ C2 k
    have hC1_le : ∀ k, k₀ < k →
        cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) ≤
          (2 : ENNReal)⁻¹ ^ (M k + 5) := by
      intro k hk
      have hnotB2 : (fun i : I (k + 1) => x i) ∉ B2 (k + 1) := fun h =>
        hx_notB (k + 1) (by omega) (Finset.mem_union_right _ h)
      have hlt_x : cantorMeasure (cylOf (I (k + 1)) x ∩ A (k + 1)) <
          (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card := by
        simpa [B2, cylOf] using hnotB2
      have hlow : ∀ s ∈ C1 k,
          (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I k).card *
            (2 : ENNReal)⁻¹ ^ (I (k + 1)).card ≤
          cantorMeasure (cyl (I k) {s} ∩ (cylOf (I (k + 1)) x ∩ A (k + 1))) := by
        intro s hs
        have hne : (cyl (I k) {s} ∩ cylOf (I (k + 1)) x ∩ A (k + 1)).Nonempty :=
          (Finset.mem_filter.mp hs).2
        have hdep : dependsOnPrefix (n (k + 2))
            (cyl (I k) {s} ∩ cylOf (I (k + 1)) x ∩ A (k + 1)) := by
          refine dependsOnPrefix_inter (dependsOnPrefix_inter ?_ ?_) (hA_dep (k + 1))
          · exact dependsOnPrefix_cyl_singleton (I := I k) (fun i hi =>
              lt_trans (Finset.mem_Ico.mp hi).2 (hn_strict (Nat.lt_succ_self (k + 1)))) s
          · exact dependsOnPrefix_cylOf (fun i hi => (Finset.mem_Ico.mp hi).2) x
        have hge := cantorMeasure_ge_of_nonempty_prefix hdep hne
        have hexp : n k + (I k).card + (I (k + 1)).card = n (k + 2) := by
          rw [hI_card k, hI_card (k + 1)]
          have h1 : n k ≤ n (k + 1) := hn_strict.monotone (Nat.le_succ k)
          have h2 : n (k + 1) ≤ n (k + 2) := hn_strict.monotone (Nat.le_succ (k + 1))
          have h3 : n (k + 1 + 1) = n (k + 2) := rfl
          omega
        rw [Set.inter_assoc] at hge
        rw [← pow_add, ← pow_add, hexp]
        exact hge
      have hsum : (2 : ENNReal)⁻¹ ^ (n k) *
          cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) *
          (2 : ENNReal)⁻¹ ^ (I (k + 1)).card ≤
          cantorMeasure (cylOf (I (k + 1)) x ∩ A (k + 1)) := by
        calc (2 : ENNReal)⁻¹ ^ (n k) *
                cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) *
                (2 : ENNReal)⁻¹ ^ (I (k + 1)).card
            = ∑ _s ∈ C1 k, (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I k).card *
                (2 : ENNReal)⁻¹ ^ (I (k + 1)).card := by
              rw [cantorMeasure_cyl_finset, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ s ∈ C1 k,
                cantorMeasure (cyl (I k) {s} ∩ (cylOf (I (k + 1)) x ∩ A (k + 1))) :=
              Finset.sum_le_sum hlow
          _ = cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool)) ∩
                (cylOf (I (k + 1)) x ∩ A (k + 1))) :=
              (measure_inter_cyl_sum (I k) (C1 k)
                ((measurableSet_cyl _ _).inter (hA_meas (k + 1)))).symm
          _ ≤ cantorMeasure (cylOf (I (k + 1)) x ∩ A (k + 1)) :=
              measure_mono Set.inter_subset_right
      have hbound : (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card *
          cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) ≤
          (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card *
          (2 : ENNReal)⁻¹ ^ (M k + 5) := by
        have hMle : M k + 5 ≤ M (k + 1) + 5 :=
          Nat.add_le_add_right (hM_strict.monotone (Nat.le_succ k)) 5
        calc (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card *
                cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool)))
            = (2 : ENNReal)⁻¹ ^ (n k) *
                cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) *
                (2 : ENNReal)⁻¹ ^ (I (k + 1)).card := by ring
          _ ≤ (2 : ENNReal)⁻¹ ^ (n k + M (k + 1) + 5) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card :=
              hsum.trans (le_of_lt hlt_x)
          _ = (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card *
                (2 : ENNReal)⁻¹ ^ (M (k + 1) + 5) := by
              rw [show n k + M (k + 1) + 5 = n k + (M (k + 1) + 5) by omega, pow_add]; ring
          _ ≤ (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card *
                (2 : ENNReal)⁻¹ ^ (M k + 5) :=
              mul_le_mul_of_nonneg_left (ennreal_pow_inv_two_anti hMle) zero_le
      have hfac0 : (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card ≠ 0 :=
        mul_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_zero (by norm_num) _)
      have hfacTop : (2 : ENNReal)⁻¹ ^ (n k) * (2 : ENNReal)⁻¹ ^ (I (k + 1)).card ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
      exact ennreal_mul_le_cancel_left hfac0 hfacTop hbound
    have hC2_le : ∀ k, k₀ < k →
        cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) ≤
          (2 : ENNReal)⁻¹ ^ (M k + 5) := by
      intro k hk
      have hk1 : k - 1 + 1 = k := by have : 1 ≤ k₀ := le_max_right _ _; omega
      have hnotB1 : (fun i : I (k - 1) => x i) ∉ B1 (k - 1) := fun h =>
        hx_notB (k - 1) (by omega) (Finset.mem_union_left _ h)
      have hlt_x : cantorMeasure (cylOf (I (k - 1)) x ∩ A k) <
          (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card := by
        simpa [B1, cylOf, hk1] using hnotB1
      have hlow : ∀ s ∈ C2 k,
          (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I k).card *
            (2 : ENNReal)⁻¹ ^ (I (k - 1)).card ≤
          cantorMeasure (cyl (I k) {s} ∩ (cylOf (I (k - 1)) x ∩ A k)) := by
        intro s hs
        have hne : (cyl (I k) {s} ∩ cylOf (I (k - 1)) x ∩ A k).Nonempty :=
          (Finset.mem_filter.mp hs).2
        have hdep : dependsOnPrefix (n (k + 1))
            (cyl (I k) {s} ∩ cylOf (I (k - 1)) x ∩ A k) := by
          refine dependsOnPrefix_inter (dependsOnPrefix_inter ?_ ?_) (hA_dep k)
          · exact dependsOnPrefix_cyl_singleton (I := I k) (fun i hi => (Finset.mem_Ico.mp hi).2) s
          · exact dependsOnPrefix_cylOf (fun i hi => by
              have h1 : i < n k := by simpa [hk1] using (Finset.mem_Ico.mp hi).2
              exact lt_trans h1 (hn_strict (Nat.lt_succ_self k))) x
        have hge := cantorMeasure_ge_of_nonempty_prefix hdep hne
        have hexp : n (k - 1) + (I k).card + (I (k - 1)).card = n (k + 1) := by
          rw [hI_card k, hI_card (k - 1), hk1]
          have h1 : n (k - 1) ≤ n k := hn_strict.monotone (Nat.sub_le k 1)
          have h2 : n k ≤ n (k + 1) := hn_strict.monotone (Nat.le_succ k)
          omega
        rw [Set.inter_assoc] at hge
        rw [← pow_add, ← pow_add, hexp]
        exact hge
      have hsum : (2 : ENNReal)⁻¹ ^ (n (k - 1)) *
          cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) *
          (2 : ENNReal)⁻¹ ^ (I (k - 1)).card ≤
          cantorMeasure (cylOf (I (k - 1)) x ∩ A k) := by
        calc (2 : ENNReal)⁻¹ ^ (n (k - 1)) *
                cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) *
                (2 : ENNReal)⁻¹ ^ (I (k - 1)).card
            = ∑ _s ∈ C2 k, (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I k).card *
                (2 : ENNReal)⁻¹ ^ (I (k - 1)).card := by
              rw [cantorMeasure_cyl_finset, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ s ∈ C2 k,
                cantorMeasure (cyl (I k) {s} ∩ (cylOf (I (k - 1)) x ∩ A k)) :=
              Finset.sum_le_sum hlow
          _ = cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool)) ∩
                (cylOf (I (k - 1)) x ∩ A k)) :=
              (measure_inter_cyl_sum (I k) (C2 k)
                ((measurableSet_cyl _ _).inter (hA_meas k))).symm
          _ ≤ cantorMeasure (cylOf (I (k - 1)) x ∩ A k) :=
              measure_mono Set.inter_subset_right
      have hbound : (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card *
          cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) ≤
          (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card *
          (2 : ENNReal)⁻¹ ^ (M k + 5) := by
        calc (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card *
                cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool)))
            = (2 : ENNReal)⁻¹ ^ (n (k - 1)) *
                cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) *
                (2 : ENNReal)⁻¹ ^ (I (k - 1)).card := by ring
          _ ≤ (2 : ENNReal)⁻¹ ^ (n (k - 1) + M k + 5) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card :=
              hsum.trans (le_of_lt hlt_x)
          _ = (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card *
                (2 : ENNReal)⁻¹ ^ (M k + 5) := by
              rw [show n (k - 1) + M k + 5 = n (k - 1) + (M k + 5) by omega, pow_add]; ring
      have hfac0 : (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card ≠ 0 :=
        mul_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_zero (by norm_num) _)
      have hfacTop : (2 : ENNReal)⁻¹ ^ (n (k - 1)) * (2 : ENNReal)⁻¹ ^ (I (k - 1)).card ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
      exact ennreal_mul_le_cancel_left hfac0 hfacTop hbound
    have hC_lt : ∀ k, k₀ < k →
        cantorMeasure (cyl (I k) (C k : Set (I k → Bool))) < ENNReal.ofReal (δ k) := by
      intro k hk
      have hunion : cyl (I k) (C k : Set (I k → Bool)) =
          cyl (I k) (C1 k : Set (I k → Bool)) ∪ cyl (I k) (C2 k : Set (I k → Bool)) := by
        ext y; simp [C, cyl, mem_cylinder]
      have hsum : cantorMeasure (cyl (I k) (C k : Set (I k → Bool))) ≤
          (2 : ENNReal)⁻¹ ^ (M k + 4) := by
        calc cantorMeasure (cyl (I k) (C k : Set (I k → Bool)))
            ≤ cantorMeasure (cyl (I k) (C1 k : Set (I k → Bool))) +
                cantorMeasure (cyl (I k) (C2 k : Set (I k → Bool))) := by
              rw [hunion]; exact measure_union_le _ _
          _ ≤ (2 : ENNReal)⁻¹ ^ (M k + 5) + (2 : ENNReal)⁻¹ ^ (M k + 5) :=
              add_le_add (hC1_le k hk) (hC2_le k hk)
          _ = (2 : ENNReal)⁻¹ ^ (M k + 4) := by
              rw [← two_mul, show M k + 5 = 1 + (M k + 4) by omega, pow_add, pow_one, ← mul_assoc,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact lt_of_le_of_lt (hsum.trans (ennreal_pow_inv_two_anti (by omega))) (hM_lt k)
    -- Shift by k₀ + 1
    refine ⟨fun r => I (k₀ + 1 + r), fun r => C (k₀ + 1 + r), ?_, ?_, ?_⟩
    · intro a b hab
      exact hI_disj (show k₀ + 1 + a ≠ k₀ + 1 + b by omega)
    · intro r
      exact lt_of_lt_of_le (hC_lt (k₀ + 1 + r) (by omega))
        (ENNReal.ofReal_le_ofReal ((hδ_anti (show r ≤ k₀ + 1 + r by omega)).trans (hδ_le r)))
    · intro z hzF N
      -- Even/odd interleaving y of z (on even I_k) and x (on odd I_k)
      let y : ℕ → Bool := fun i =>
        if ∃ k, Even k ∧ i ∈ I k then z i else x i
      have hyF : y ∈ filterSet F := by
        refine F.sets_of_superset (F.inter_sets hzF hxF) ?_
        intro i ⟨hzi, hxi⟩
        simp only [mem_ofPred_eq, y]
        split_ifs <;> assumption
      have hy_even : ∀ k, Even k → ∀ i ∈ I k, y i = z i := by
        intro k hk i hi
        have hex : ∃ m, Even m ∧ i ∈ I m := ⟨k, hk, hi⟩
        simp only [y, if_pos hex]
      have hy_odd : ∀ k, Odd k → ∀ i ∈ I k, y i = x i := by
        intro k hk i hi
        have hno : ¬ ∃ m, Even m ∧ i ∈ I m := by
          rintro ⟨m, hm, him⟩
          have hne : m ≠ k := by
            intro h; subst h; exact (Nat.not_even_iff_odd.mpr hk) hm
          exact Finset.disjoint_left.mp (hI_disj hne) him hi
        simp only [y, if_neg hno]
      let q := k₀ + 2 + N
      have hy_notK : y ∉ finFlip K (n q) := by
        intro hmem
        obtain ⟨w, hwK, hwy⟩ := hmem
        have hwF : w ∈ filterSet F := by
          have hcof : {i : ℕ | i ≥ n q} ∈ F := by
            refine hFcof ?_
            rw [Filter.mem_cofinite]
            have hcompl_eq : ({i : ℕ | i ≥ n q} : Set ℕ)ᶜ = Set.Iio (n q) := by ext i; simp
            rw [hcompl_eq]
            exact Set.finite_Iio (n q)
          refine F.sets_of_superset (F.inter_sets hyF hcof) ?_
          intro i ⟨hyi, hiq⟩
          simp only [mem_ofPred_eq] at hyi hiq ⊢
          rwa [hwy i hiq]
        exact Set.disjoint_left.mp hKdisj hwK hwF
      have hy_notAll : ∃ m : ℕ, y ∉ prefixClose (finFlip K (n q)) (n m) := by
        by_contra hall
        push Not at hall
        have hy_all : ∀ m : ℕ, y ∈ prefixClose (finFlip K (n q)) m := by
          intro m
          have hm : m ≤ n m := hn_strict.id_le m
          exact prefixClose_antitone _ hm (hall m)
        have : y ∈ ⋂ m : ℕ, prefixClose (finFlip K (n q)) m := mem_iInter.mpr hy_all
        rw [iInter_prefixClose_eq (isCompact_finFlip hKcomp (n q))] at this
        exact hy_notK this
      have hy_in_q : y ∈ prefixClose (finFlip K (n q)) (n q) := by
        rw [prefixClose_finFlip_self hKne (n q)]; trivial
      obtain ⟨m₀, hm₀⟩ := hy_notAll
      -- Find p ≥ q with y ∈ prefixClose (finFlip K (n q)) (n p) \ prefixClose (finFlip K (n q)) (n (p + 1))
      have hex_p : ∃ p ≥ q,
          y ∈ prefixClose (finFlip K (n q)) (n p) ∧
          y ∉ prefixClose (finFlip K (n q)) (n (p + 1)) := by
        let S : Set ℕ := {m : ℕ | y ∉ prefixClose (finFlip K (n q)) (n m)}
        have hSne : S.Nonempty := ⟨m₀, hm₀⟩
        let m₁ := Nat.find hSne
        have hm₁_not : y ∉ prefixClose (finFlip K (n q)) (n m₁) := Nat.find_spec hSne
        have hq_lt_m₁ : q < m₁ := by
          by_contra hle
          push Not at hle
          exact hm₁_not (prefixClose_antitone _ (hn_strict.monotone hle) hy_in_q)
        refine ⟨m₁ - 1, by omega, ?_, ?_⟩
        · by_contra hnot
          have : m₁ ≤ m₁ - 1 := Nat.find_min' hSne hnot
          omega
        · rwa [show m₁ - 1 + 1 = m₁ by omega]
      obtain ⟨p, hpq, hyp1, hyp2⟩ := hex_p
      have hyA : y ∈ A p := by
        simp only [A, mem_iUnion, Finset.mem_range, Set.mem_sdiff]
        exact ⟨q, by omega, hyp1, hyp2⟩
      rcases Nat.even_or_odd p with hp_even | hp_odd
      · -- p is even, p - 1 is odd
        have hp1_odd : Odd (p - 1) := by
          obtain ⟨t, ht⟩ := hp_even
          refine ⟨t - 1, by omega⟩
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k₀ + 1 ≤ p by omega)
        refine ⟨r, by omega, ?_⟩
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, ?_, hyA⟩⟩)
        refine ⟨?_, ?_⟩
        · simp only [cyl, mem_cylinder, mem_singleton_iff]
          funext i
          exact hy_even (k₀ + 1 + r) hp_even i.1 i.2
        · exact (mem_cylOf_iff (I (k₀ + 1 + r - 1)) x y).mpr (hy_odd (k₀ + 1 + r - 1) hp1_odd)
      · -- p is odd, p - 1 is even
        have hp1_even : Even (p - 1) := by
          obtain ⟨t, ht⟩ := hp_odd
          exact ⟨t, by omega⟩
        have hp_succ : p = (p - 1) + 1 := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k₀ + 1 ≤ p - 1 by omega)
        have hp_eq : p = k₀ + 1 + r + 1 := by omega
        refine ⟨r, by omega, ?_⟩
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, ?_, ?_⟩⟩)
        · refine ⟨?_, ?_⟩
          · simp only [cyl, mem_cylinder, mem_singleton_iff]
            funext i
            exact hy_even (k₀ + 1 + r) (hr ▸ hp1_even) i.1 i.2
          · exact (mem_cylOf_iff (I (k₀ + 1 + r + 1)) x y).mpr
              (hy_odd (k₀ + 1 + r + 1) (hp_eq ▸ hp_odd))
        · exact hp_eq ▸ hyA

/-! ### Section 6: Upward-closed core `J⋆` and minimum-ones bound `⧫(n) ≥ n + 1` (Part 3) -/

private lemma upwardCore_properties {F : Filter ℕ} (I : ℕ → Finset ℕ)
    (J : (n : ℕ) → Finset (I n → Bool))
    (_hFne : F.NeBot)
    (hIdisj : Pairwise (fun m n => Disjoint (I m) (I n)))
    (hJmeas : ∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) <
      (2 : ENNReal)⁻¹ ^ (n + 1))
    (hFcov : ∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n) :
    (∀ n s, s ∈ upwardCore (J n) → ∀ t, (∀ k : I n, s k = true → t k = true) →
      t ∈ upwardCore (J n)) ∧
    (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ upwardCore (J n)) ∧
    (∀ n s, s ∈ upwardCore (J n) →
      n + 1 ≤ (Finset.univ.filter (fun k : I n => s k = true)).card) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part 3a: upwardCore (J n) is upward-closed
    intro n s hs t hst
    have hsJ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨hsJ t hst, fun u htu => hsJ u fun k hk => htu k (hst k hk)⟩
  · -- Part 3b: F ⊆ (I, upwardCore ∘ J)
    intro x hxF N
    by_contra hnone
    push Not at hnone
    have hbad : ∀ n ≥ N, ∃ t : I n → Bool,
        (∀ k : I n, x k = true → t k = true) ∧ t ∉ J n := by
      intro n hn
      have hnot := hnone n hn
      simp only [upwardCore, Finset.mem_filter, not_and, not_forall] at hnot
      by_cases hmem : (fun k : I n => x k) ∈ J n
      · obtain ⟨t, hxt, htnot⟩ := hnot hmem
        exact ⟨t, hxt, htnot⟩
      · exact ⟨fun k : I n => x k, fun _ h => h, hmem⟩
    choose t ht_le ht_not using hbad
    let y : ℕ → Bool := fun k =>
      if h : ∃ n, ∃ _ : n ≥ N, k ∈ I n then
        t (Classical.choose h) (Classical.choose (Classical.choose_spec h))
          ⟨k, Classical.choose_spec (Classical.choose_spec h)⟩
      else x k
    have hy_ge : ∀ k : ℕ, x k = true → y k = true := by
      intro k hxk
      simp only [y]
      split_ifs with h
      · exact ht_le _ _ _ hxk
      · exact hxk
    have hyF : y ∈ filterSet F := F.sets_of_superset hxF fun k hk => hy_ge k hk
    obtain ⟨n, hn, hyn⟩ := hFcov y hyF N
    have hyeq : (fun k : I n => y k) = t n hn := by
      funext k
      have hex : ∃ m, ∃ _ : m ≥ N, k.1 ∈ I m := ⟨n, hn, k.2⟩
      simp only [y, dif_pos hex]
      have hm_eq : Classical.choose hex = n := by
        by_contra hne
        exact Finset.disjoint_left.mp (hIdisj hne)
          (Classical.choose_spec (Classical.choose_spec hex)) k.2
      have haux : ∀ (m : ℕ) (hm1 : m ≥ N) (hm2 : k.1 ∈ I m), m = n →
          t m hm1 ⟨k.1, hm2⟩ = t n hn k := by
        rintro m hm1 hm2 rfl; rfl
      exact haux _ _ _ hm_eq
    rw [hyeq] at hyn
    exact ht_not n hn hyn
  · -- Part 3c: every s ∈ upwardCore (J n) has at least n + 1 ones
    intro n s hs
    have hs_up := (Finset.mem_filter.mp hs).2
    let U : Finset (I n → Bool) :=
      Finset.univ.filter (fun t => ∀ k : I n, s k = true → t k = true)
    have hUsub : U ⊆ J n := fun t ht => hs_up t (Finset.mem_filter.mp ht).2
    let ones : Finset (I n) := Finset.univ.filter (fun k : I n => s k = true)
    let zeros : Finset (I n) := Finset.univ.filter (fun k : I n => s k = false)
    have hcard_split : ones.card + zeros.card = (I n).card := by
      have hdisj : Disjoint ones zeros := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [ones, zeros, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; exact Bool.noConfusion h2.2
      have hunion : ones ∪ zeros = Finset.univ := by
        ext k; simp only [ones, zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        cases s k <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    have hUcard : U.card = 2 ^ zeros.card := by
      have hbij : U.card = (Finset.univ : Finset (zeros → Bool)).card := by
        refine Finset.card_bij
          (fun t _ => fun k : zeros => t k.1)
          (fun _ _ => Finset.mem_univ _)
          ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          funext k
          cases hsk : s k
          · exact congr_fun heq ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩⟩
          · rw [h1 k hsk, h2 k hsk]
        · intro g _
          refine ⟨fun k => if h : k ∈ zeros then g ⟨k, h⟩ else true, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hsk => ?_⟩
            have hnot : k ∉ zeros := by simp [zeros, hsk]
            simp [hnot]
          · funext k; simp [k.2]
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hmeas_lt : cantorMeasure (cyl (I n) (J n : Set (I n → Bool))) <
        (2 : ENNReal)⁻¹ ^ (n + 1) := hJmeas n
    rw [cantorMeasure_cyl_finset] at hmeas_lt
    have hnat_lt : 2 ^ (n + 1) * (J n).card < 2 ^ (I n).card := by
      have hfac0 : (2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card ≠ 0 :=
        mul_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_zero (by norm_num) _)
      have hfacTop : (2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
      have hmul : ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
          (((J n).card : ENNReal) * (2 : ENNReal)⁻¹ ^ (I n).card) <
          ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
          (2 : ENNReal)⁻¹ ^ (n + 1) :=
        ennreal_mul_lt_left hfac0 hfacTop hmeas_lt
      have hlhs : ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
          (((J n).card : ENNReal) * (2 : ENNReal)⁻¹ ^ (I n).card) =
          (((2 ^ (n + 1) * (J n).card : ℕ) : ENNReal)) := by
        calc ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
                (((J n).card : ENNReal) * (2 : ENNReal)⁻¹ ^ (I n).card)
            = (2 : ENNReal) ^ (n + 1) * ((J n).card : ENNReal) *
                ((2 : ENNReal) * (2 : ENNReal)⁻¹) ^ (I n).card := by
              rw [mul_pow]; ring
          _ = (2 : ENNReal) ^ (n + 1) * ((J n).card : ENNReal) := by
              rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
          _ = (((2 ^ (n + 1) * (J n).card : ℕ) : ENNReal)) := by push_cast; rfl
      have hrhs : ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
          (2 : ENNReal)⁻¹ ^ (n + 1) = (((2 ^ (I n).card : ℕ) : ENNReal)) := by
        calc ((2 : ENNReal) ^ (n + 1) * (2 : ENNReal) ^ (I n).card) *
                (2 : ENNReal)⁻¹ ^ (n + 1)
            = (2 : ENNReal) ^ (I n).card *
                ((2 : ENNReal) * (2 : ENNReal)⁻¹) ^ (n + 1) := by
              rw [mul_pow]; ring
          _ = (2 : ENNReal) ^ (I n).card := by
              rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
          _ = (((2 ^ (I n).card : ℕ) : ENNReal)) := by push_cast; rfl
      rw [hlhs, hrhs] at hmul
      exact Nat.cast_lt.mp hmul
    have hpow_lt : 2 ^ (n + 1 + zeros.card) < 2 ^ (I n).card := by
      rw [pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hUcard ▸ Finset.card_le_card hUsub)) hnat_lt
    have hexp_lt : n + 1 + zeros.card < (I n).card :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    change n + 1 ≤ ones.card
    omega

/-! ### Section 7: Mokobodzki's Theorem (Part 1) -/

private lemma mokobodzki {F : Filter ℕ} (hFne : F.NeBot) (hFcof : F ≤ Filter.cofinite)
    (hrapid : IsRapid F) : ¬ NullMeasurableSet (filterSet F) cantorMeasure := by
  intro hmeas
  obtain ⟨I, J, hIdisj, hJmeas, hFcov⟩ :=
    bartoszynski_talagrand hFne hFcof hmeas (fun n => (2 : ℝ)⁻¹ ^ (n + 1))
      (fun n => pow_pos (by norm_num) (n + 1))
  have hJmeas' : ∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) <
      (2 : ENNReal)⁻¹ ^ (n + 1) := by
    intro n
    have h := hJmeas n
    have hcast : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ENNReal)⁻¹ ^ (n + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rwa [hcast] at h
  obtain ⟨_, hFcore, hones⟩ := upwardCore_properties I J hFne hIdisj hJmeas' hFcov
  let f : ℕ → ℕ := Nat.rec ((I 0).sup id + 1)
    (fun n prev => max (prev + 1) ((I (n + 1)).sup id + 1))
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_left _ _)
  have hI_sub : ∀ n, I n ⊆ Finset.range (f n) := by
    intro n k hk
    rw [Finset.mem_range]
    have hle : k ≤ (I n).sup id := Finset.le_sup (f := id) hk
    cases n with
    | zero => exact Nat.lt_succ_of_le hle
    | succ n => exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
  obtain ⟨b, hbF, hbrapid⟩ := hrapid f hf_strict
  obtain ⟨n, _, hbn⟩ := hFcore b hbF 0
  have hge := hones n (fun k : I n => b k) hbn
  have hcard_eq : (Finset.univ.filter (fun k : I n => b k.1 = true)).card =
      ((I n).filter (fun k => b k = true)).card := by
    refine Finset.card_bij (fun k _ => k.1)
      (fun k hk => Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  have hle : ((I n).filter (fun k => b k = true)).card ≤
      ((Finset.range (f n)).filter (fun k => b k = true)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (hI_sub n))
  have hbound := hbrapid n
  omega

end MokobodzkiProof

theorem OMA.solution : type_of% @OMA.S_mo_464069.main :=
  ⟨fun _ hne hcof hrap => MokobodzkiProof.mokobodzki hne hcof hrap,
   fun _ hne hcof hmeas ε hε => MokobodzkiProof.bartoszynski_talagrand hne hcof hmeas ε hε,
   fun _ I J hne hdisj hmeas hcov =>
     MokobodzkiProof.upwardCore_properties I J hne hdisj hmeas hcov⟩
