import OMAStatements.S_mo_302955

namespace OrderStatConcentration

open OMA.S_mo_302955
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable def count {m : ℕ} (u : Fin m → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => u i ≤ t)).card

noncomputable def cut (t : ℝ) : ℝ → ℝ := (Iic t).indicator (fun _ => 1)

noncomputable def empirical {m : ℕ} (u : Fin m → ℝ) (t : ℝ) : ℝ :=
  (count u t : ℝ) / (m : ℝ)

lemma cast_count {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    (count u t : ℝ) = ∑ i, cut t (u i) := by
  classical
  rw [count, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i ≤ t <;> simp [cut, Set.indicator, h]

lemma count_sort {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    count (u ∘ Tuple.sort u) t = count u t := by
  apply Nat.cast_injective (R := ℝ)
  simp only [cast_count]
  exact Equiv.sum_comp (Tuple.sort u) fun j => cut t (u j)

lemma orderStat_le_iff {m : ℕ} (u : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    orderStat u j ≤ t ↔ j.val + 1 ≤ count u t := by
  classical
  rw [← count_sort u t]
  constructor
  · intro h
    have hs : Finset.Iic j ⊆ Finset.univ.filter (fun i => (u ∘ Tuple.sort u) i ≤ t) := by
      intro i hi
      have hij := Finset.mem_Iic.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Tuple.monotone_sort u hij).trans h⟩
    simpa only [count, Fin.card_Iic] using Finset.card_le_card hs
  · intro h
    by_contra! ht
    have hs : Finset.univ.filter (fun i => (u ∘ Tuple.sort u) i ≤ t) ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! hji
      have hi' := (Finset.mem_filter.mp hi).2
      exact (not_le_of_gt ht) ((Tuple.monotone_sort u hji).trans hi')
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    change count (u ∘ Tuple.sort u) t ≤ j.val at hc
    omega

lemma measurable_cut (t : ℝ) : Measurable (cut t) :=
  measurable_const.indicator measurableSet_Iic

lemma measurable_orderStat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (j : Fin m) :
    Measurable (fun ω => orderStat (fun i => X i ω) j) := by
  apply measurable_of_Iic
  intro t
  have he : (fun ω => orderStat (fun i => X i ω) j) ⁻¹' Iic t =
      {ω | ((j.val + 1 : ℕ) : ℝ) ≤ ∑ i, cut t (X i ω)} := by
    ext ω
    simp only [mem_preimage, mem_Iic, orderStat_le_iff, mem_ofPred_eq, ← cast_count, Nat.cast_le]
  rw [he]
  exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
    (measurable_cut t).comp (hX i))

lemma empirical_mono {m : ℕ} (u : Fin m → ℝ) : Monotone (empirical u) := by
  intro x y hxy
  have h : count u x ≤ count u y := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hxy
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

lemma uniform_grid {F : ℕ → ℝ → ℝ} (hmono : ∀ n, Monotone (F n))
    (hlim : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → Tendsto (fun n => F n q) atTop (𝓝 (q : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |F n x - x| ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hmR : 0 < (m : ℝ) := (by positivity : 0 < 2 / ε).trans hm
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hmR
  have hmesh : 1 / (m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hmR]
    have hh := (div_lt_iff₀ hε).mp hm
    linarith
  have hg : ∀ j : Fin (m + 1), ∀ᶠ n in atTop,
      |F n ((j.val : ℝ) / m) - (j.val : ℝ) / m| < ε / 2 := by
    intro j
    have hj : (j.val : ℚ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have h := hlim ((j.val : ℚ) / m) (by positivity) ((div_le_one₀ hmQ).2 hj)
    simpa only [Rat.cast_div, Rat.cast_natCast, Real.dist_eq] using
      (Metric.tendsto_nhds.1 h (ε / 2) (by positivity))
  filter_upwards [Filter.eventually_all.2 hg] with n hn x hx
  by_cases hlast : x = 1
  · subst x
    have h := hn ⟨m, Nat.lt_succ_self _⟩
    simp only [div_self hmR.ne'] at h
    linarith
  have hx' : x < 1 := lt_of_le_of_ne hx.2 hlast
  let k := ⌊x * (m : ℝ)⌋₊
  have hk : (k : ℝ) ≤ x * (m : ℝ) := Nat.floor_le (mul_nonneg hx.1 hmR.le)
  have hk' : x * (m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkm : k < m := by
    have : (k : ℝ) < m := hk.trans_lt (by simpa using mul_lt_mul_of_pos_right hx' hmR)
    exact_mod_cast this
  have hlo : (k : ℝ) / m ≤ x := (div_le_iff₀ hmR).2 hk
  have hhi : x ≤ ((k + 1 : ℕ) : ℝ) / m :=
    (le_div_iff₀ hmR).2 (by exact_mod_cast hk'.le)
  have hLo := abs_lt.mp (hn ⟨k, by omega⟩)
  have hHi := abs_lt.mp (hn ⟨k + 1, by omega⟩)
  have hw : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / m := by
    push_cast
    ring
  have hl := hmono n hlo
  have hh := hmono n hhi
  exact abs_le.mpr ⟨by linarith [hLo.1], by linarith [hHi.2]⟩

lemma order_close_to_rank {m : ℕ} (u : Fin m → ℝ)
    (hu : ∀ i, u i ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, |empirical u x - x| ≤ δ) (i : Fin m) :
    |orderStat u i - (i.val + 1 : ℝ) / m| ≤ 2 * δ := by
  let y := orderStat u i
  have hy : y ∈ Icc (0 : ℝ) 1 := hu _
  have hcount : i.val + 1 ≤ count u y := (orderStat_le_iff u i y).mp le_rfl
  have hdiv : (i.val + 1 : ℝ) / m ≤ empirical u y :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
  have h₁ := (abs_le.mp (he y hy)).2
  refine abs_le.mpr ⟨by change -(2 * δ) ≤ y - _; linarith, ?_⟩
  change y - (i.val + 1 : ℝ) / m ≤ 2 * δ
  by_cases ht : δ ≤ y
  · let x := y - δ
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht, by dsimp [x]; linarith [hy.2]⟩
    have hlt : x < y := sub_lt_self _ hδ
    have hc : count u x ≤ i.val + 1 := by
      by_contra! hn
      exact (not_le_of_gt hlt) ((orderStat_le_iff u i x).2 hn.le)
    have hd : empirical u x ≤ (i.val + 1 : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
    have h₂ := (abs_le.mp (he x hx)).1
    dsimp [x] at h₂
    linarith
  · have hq : 0 ≤ (i.val + 1 : ℝ) / m := by positivity
    linarith


lemma uniform_cut_mean (t : ℝ) (ht : t ∈ Icc 0 1) :
    (∫ x, cut t x ∂uniform01) = t := by
  rw [cut, integral_indicator_const (1 : ℝ) measurableSet_Iic]
  have he : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, ⟨h.1, h.2.trans ht.2⟩⟩⟩
  simp [measureReal_def, uniform01, Measure.restrict_apply measurableSet_Iic, he, Real.volume_Icc,
    ENNReal.toReal_ofReal ht.1]

lemma empirical_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hU : ∀ i, μ.map (X i) = uniform01) :
    ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
      Tendsto (fun n : ℕ => empirical (fun i : Fin (n + 1) => X i.val ω) q)
        atTop (𝓝 (q : ℝ)) := by
  rw [ae_all_iff]
  intro q
  by_cases ht : 0 ≤ q ∧ q ≤ 1
  · let Y : ℕ → Ω → ℝ := fun i => cut q ∘ X i
    have hm i : Measurable (Y i) := (measurable_cut q).comp (hX i)
    have hi : Integrable (Y 0) μ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Iic.preimage (hX 0))
    have hind : iIndepFun Y μ :=
      hI.comp (fun _ => cut (q : ℝ)) (fun _ => measurable_cut _)
    have hid i : IdentDistrib (Y i) (Y 0) μ μ :=
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable, by
        dsimp [Y]
        rw [← Measure.map_map (measurable_cut _) (hX i),
          ← Measure.map_map (measurable_cut _) (hX 0), hU i, hU 0]⟩
    have hmean : (∫ ω, Y 0 ω ∂μ) = (q : ℝ) := by
      rw [show (∫ ω, Y 0 ω ∂μ) = ∫ x, cut q x ∂(μ.map (X 0)) from
        (integral_map (hX 0).aemeasurable (measurable_cut q).aestronglyMeasurable).symm,
        hU 0]
      exact uniform_cut_mean q ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    filter_upwards [strong_law_ae Y hi (fun _ _ h => hind.indepFun h) hid] with ω hω
    intro _ _
    rw [hmean] at hω
    have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
      tendsto_add_atTop_nat 1
    have h := hω.comp hs
    have hsum (n : ℕ) :
        (∑ i : Fin (n + 1), cut q (X i.val ω)) = ∑ i ∈ Finset.range (n + 1), Y i ω :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Y i ω) (n + 1)
    simpa only [Function.comp_def, empirical, cast_count, smul_eq_mul, div_eq_inv_mul, hsum]
      using h
  · exact ae_of_all _ fun _ h₀ h₁ => False.elim (ht ⟨h₀,h₁⟩)

noncomputable def rankFraction {m : ℕ} (i : Fin m) : ℝ := (i.val + 1 : ℝ) / m

lemma rank_mem {m : ℕ} (i : Fin m) : rankFraction i ∈ Icc (0 : ℝ) 1 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  refine ⟨by unfold rankFraction; positivity, (div_le_one₀ hm).2 ?_⟩
  exact_mod_cast Nat.succ_le_of_lt i.isLt

lemma finite_sup_ge {m : ℕ} (f : Fin m → ℝ) (i : Fin m) : f i ≤ ⨆ j, f j :=
  le_ciSup (Set.finite_range f).bddAbove i

lemma finite_sup_nonneg {m : ℕ} [Nonempty (Fin m)] (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ ⨆ j, f j :=
  (hf (Classical.arbitrary (Fin m))).trans (finite_sup_ge f _)

lemma iid_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hU : ∀ i, μ.map (X i) = uniform01) :
    TendstoInMeasure μ (fun n => deviation μ (fun i : Fin (n + 1) => X i.val))
      atTop (fun _ => (0 : ℝ)) := by
  let ord (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :=
    orderStat (fun j : Fin (n + 1) => X j.val ω) i
  let err (n : ℕ) (ω : Ω) := ⨆ i : Fin (n + 1), |ord n i ω - rankFraction i|
  have hord n i : Measurable (ord n i) := measurable_orderStat (fun j => hX j.val) i
  have hmeas n : Measurable (err n) :=
    Measurable.iSup fun i => ((hord n i).sub_const _).abs
  have hsample : ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    rw [← ae_map_iff (hX i).aemeasurable (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc, hU i]
    exact ae_restrict_mem measurableSet_Icc
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖err n ω‖ ≤ 1 := by
    filter_upwards [hsample] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (finite_sup_nonneg _ fun _ => abs_nonneg _)]
    apply ciSup_le
    intro i
    have ho : ord n i ω ∈ Icc (0 : ℝ) 1 := hω _
    have hr := rank_mem i
    exact abs_le.mpr ⟨by linarith [ho.1, hr.2], by linarith [ho.2, hr.1]⟩
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => err n ω) atTop (𝓝 0) := by
    filter_upwards [empirical_ae X hX hI hU, hsample] with ω hω hω'
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hgrid := uniform_grid
      (fun n => empirical_mono (fun i : Fin (n + 1) => X i.val ω)) hω
      (show 0 < ε / 4 by positivity)
    filter_upwards [hgrid] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (finite_sup_nonneg _ fun _ => abs_nonneg _)]
    apply lt_of_le_of_lt _ (show 2 * (ε / 4) < ε by linarith)
    apply ciSup_le
    exact fun i => order_close_to_rank _ (fun j => hω' j.val)
      (by positivity) hn i
  have hInt (n : ℕ) : Integrable (err n) μ :=
    (integrable_const (1 : ℝ)).mono' (hmeas n).aestronglyMeasurable (hbound n)
  have hMean : Tendsto (fun n => ∫ ω, err n ω ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hmeas n).aestronglyMeasurable) (integrable_const _) hbound hae)
  have hCenter (n : ℕ) (i : Fin (n + 1)) :
      |(∫ ω, ord n i ω ∂μ) - rankFraction i| ≤ ∫ ω, err n ω ∂μ := by
    have hOrdInt : Integrable (ord n i) μ := by
      refine (integrable_const (1 : ℝ)).mono' (hord n i).aestronglyMeasurable ?_
      filter_upwards [hsample] with ω hω
      have hi : ord n i ω ∈ Icc (0 : ℝ) 1 := hω _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hi.1] using hi.2
    have hSub := hOrdInt.sub (integrable_const (rankFraction i))
    calc
      _ = |∫ ω, ord n i ω - rankFraction i ∂μ| := by
        rw [integral_sub hOrdInt (integrable_const _), integral_const]
        simp
      _ ≤ ∫ ω, |ord n i ω - rankFraction i| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ) (fun ω => ord n i ω - rankFraction i))
      _ ≤ _ := integral_mono hSub.abs (hInt n) (fun ω => finite_sup_ge (fun j => |ord n j ω - rankFraction j|) i)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact (Measurable.iSup fun i =>
      ((hord n i).sub_const (∫ y, ord n i y ∂μ)).abs).aestronglyMeasurable
  · filter_upwards [hae] with ω hω
    have htotal := hω.add hMean
    rw [add_zero] at htotal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
    · intro n
      exact finite_sup_nonneg _ (fun _ => abs_nonneg _)
    · intro n
      apply ciSup_le
      intro i
      change |ord n i ω - (∫ y, ord n i y ∂μ)| ≤ _
      exact (abs_sub_le _ (rankFraction i) _).trans
        (add_le_add (finite_sup_ge (fun j => |ord n j ω - rankFraction j|) i) (by rw [abs_sub_comm]; exact hCenter n i))

lemma same_deviation_probability
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {m : ℕ}
    {μ : Measure Ω} {ν : Measure Ω'} {X : Fin m → Ω → ℝ} {Y : Fin m → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : μ.map (fun ω i => X i ω) = ν.map (fun ω i => Y i ω)) (ε : ℝ≥0∞) :
    μ {ω | ε ≤ edist (deviation μ X ω) 0} =
      ν {ω | ε ≤ edist (deviation ν Y ω) 0} := by
  let A (ω : Ω) (i : Fin m) := X i ω
  let B (ω : Ω') (i : Fin m) := Y i ω
  have hA : Measurable A := measurable_pi_lambda _ hX
  have hB : Measurable B := measurable_pi_lambda _ hY
  have hOrd (i : Fin m) : Measurable (fun u : Fin m → ℝ => orderStat u i) :=
    measurable_orderStat (X := fun j (u : Fin m → ℝ) => u j) (fun j => measurable_pi_apply j) i
  have hExp (i : Fin m) :
      (∫ ω, orderStat (A ω) i ∂μ) = ∫ ω, orderStat (B ω) i ∂ν := by
    rw [← integral_map hA.aemeasurable (hOrd i).aestronglyMeasurable, h,
      integral_map hB.aemeasurable (hOrd i).aestronglyMeasurable]
  let s : Set (Fin m → ℝ) :=
    {u | ε ≤ edist (⨆ i : Fin m, |orderStat u i - ∫ ω, orderStat (A ω) i ∂μ|) 0}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((Measurable.iSup fun i => ((hOrd i).sub_const _).abs).edist measurable_const)
  change μ (A ⁻¹' s) = _
  rw [← Measure.map_apply hA hs, h, Measure.map_apply hB hs]
  simp only [s, Set.preimage_ofPred_eq, hExp, deviation, B]

end OrderStatConcentration

theorem OMA.solution : type_of% @OMA.S_mo_302955.main := by
  open OMA.S_mo_302955 OrderStatConcentration Filter MeasureTheory ProbabilityTheory in
  intro Ω _ μ _ X hX hI hU
  let _ : IsProbabilityMeasure uniform01 := ⟨by simp [uniform01, Real.volume_Icc]⟩
  let ν := Measure.infinitePi (fun _ : ℕ => uniform01)
  let Y (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hY i : Measurable (Y i) := measurable_pi_apply i
  have hInd : iIndepFun Y ν := iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hLaw i : ν.map (Y i) = uniform01 := Measure.infinitePi_map_eval _ i
  have hC := iid_concentration Y hY hInd hLaw
  intro ε hε
  specialize hC ε hε
  apply hC.congr' (Eventually.of_forall fun n => ?_)
  let row (i : Fin (n + 1)) := Y i.val
  have hr : iIndepFun row ν := hInd.precomp Fin.val_injective
  have hMaps : μ.map (fun ω i => X n i ω) = ν.map (fun ω i => row i ω) := by
    rw [(hI n).map_fun_eq_pi_map (fun i => (hX n i).aemeasurable),
      hr.map_fun_eq_pi_map (f := row) (fun i => (hY i.val).aemeasurable)]
    simp only [hU, row, hLaw]
  exact (same_deviation_probability (hX n) (fun i => hY i.val) hMaps ε).symm
