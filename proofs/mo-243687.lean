import OMAStatements.S_mo_243687

open OMA.S_mo_243687 MeasureTheory Finset ENNReal
abbrev E := euclidSimplex
abbrev W := @partialWeightSum
abbrev S := OMA.S_mo_243687.stdSimplex
abbrev I : Set ℝ := Set.Ioo 0 1
abbrev K : Set ℝ := Set.Icc 0 1
open scoped Nat Pointwise

namespace OMA_mo_243687


lemma q1 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i) (k : Fin D) :
    0 < W a k := by
  unfold W partialWeightSum
  have hk : k ∈ univ.filter (fun i : Fin D ↦ i ≤ k) := by simp
  exact sum_pos' (fun i _ ↦ (ha i).le) ⟨k, hk, ha k⟩

lemma q2 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i) :
    StrictMono (W a) := by
  intro k₁ k₂ hlt
  unfold W partialWeightSum
  have hk₂_mem : k₂ ∈ univ.filter (fun i : Fin D ↦ i ≤ k₂) := by simp
  have hle : ∑ i ∈ univ.filter (fun i : Fin D ↦ i ≤ k₁), a i ≤
      ∑ i ∈ (univ.filter (fun i : Fin D ↦ i ≤ k₂)).erase k₂, a i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [mem_erase, mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨(hi.trans_lt hlt).ne, hi.trans hlt.le⟩) (fun i _ _ ↦ (ha i).le)
  rw [← add_sum_erase _ _ hk₂_mem]
  linarith [ha k₂]

lemma q3 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i) :
    Function.Injective (fun k : Fin D ↦ (W a k)⁻¹) :=
  inv_injective.comp (q2 ha).injective

lemma q4 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i)
    (z : Fin D → ℝ) : invSampleMap a (sampleMap a z) = z := by
  ext k
  have hA : W a k ≠ 0 := (q1 ha k).ne'
  simp only [invSampleMap, sampleMap, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · let k' : Fin D := ⟨k.1 + 1, h⟩
    have hfilt : univ.filter (fun j : Fin D ↦ k ≤ j) =
        insert k (univ.filter (fun j : Fin D ↦ k' ≤ j)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, k']
      omega
    have hk_not : k ∉ univ.filter (fun j : Fin D ↦ k' ≤ j) := by
      simp [Fin.le_iff_val_le_val, k']
    rw [hfilt, sum_insert hk_not, add_sub_cancel_right, mul_div_cancel₀ _ hA]
  · have hfilt : univ.filter (fun j : Fin D ↦ k ≤ j) = {k} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      have hj := j.2
      omega
    rw [hfilt, sum_singleton, mul_div_cancel₀ _ hA]

lemma q5 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i)
    (x : Fin D → ℝ) : sampleMap a (invSampleMap a x) = x := by
  ext i
  simp only [sampleMap, invSampleMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ k : Fin D,
      W a k * (if h : k.1 + 1 < D then x k - x ⟨k.1 + 1, h⟩ else x k) /
        W a k =
      if h : k.1 + 1 < D then x k - x ⟨k.1 + 1, h⟩ else x k := fun k ↦
    mul_div_cancel_left₀ _ (q1 ha k).ne'
  simp_rw [hterm]
  -- Prove telescoping by induction on `D - 1 - i.1`
  suffices h : ∀ d : ℕ, ∀ i : Fin D, D - 1 - i.1 = d →
      ∑ k ∈ univ.filter (fun k : Fin D ↦ i ≤ k),
        (if h : k.1 + 1 < D then x k - x ⟨k.1 + 1, h⟩ else x k) = x i from
    h (D - 1 - i.1) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have hnot : ¬ (i.1 + 1 < D) := by have := i.2; omega
    have hfilt : univ.filter (fun k : Fin D ↦ i ≤ k) = {i} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      have hk := k.2
      omega
    rw [hfilt, sum_singleton, dif_neg hnot]
  | succ d ih =>
    intro i hi
    have hlt : i.1 + 1 < D := by have := i.2; omega
    let i' : Fin D := ⟨i.1 + 1, hlt⟩
    have hfilt : univ.filter (fun k : Fin D ↦ i ≤ k) =
        insert i (univ.filter (fun k : Fin D ↦ i' ≤ k)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, i']
      omega
    have hi_not : i ∉ univ.filter (fun k : Fin D ↦ i' ≤ k) := by
      simp [Fin.le_iff_val_le_val, i']
    rw [hfilt, sum_insert hi_not, dif_pos hlt, ih i' (by dsimp [i']; omega)]
    ring

lemma q6 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i)
    (z : Fin D → ℝ) : ∑ i : Fin D, a i * sampleMap a z i = ∑ k : Fin D, z k := by
  simp only [sampleMap, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  trans ∑ i : Fin D, ∑ k : Fin D, if i ≤ k then a i * (z k / W a k) else 0
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_filter]
  · rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_filter, ← sum_mul]
    change W a k * (z k / W a k) = z k
    exact mul_div_cancel₀ _ (q1 ha k).ne'

lemma q7 {D : ℕ} {a : Fin D → ℝ} (ha : ∀ i, 0 < a i) :
    Set.BijOn (sampleMap a) (S D) (orderedWeightedSimplex a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz0, hz1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [sampleMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact sum_nonneg fun k _ ↦ div_nonneg (hz0 k) (q1 ha k).le
    · intro i₁ i₂ hle
      simp only [sampleMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦
        div_nonneg (hz0 k) (q1 ha k).le)
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hle.trans hk
    · rw [q6 ha, hz1]
  · intro z₁ _ z₂ _ h
    have := congrArg (invSampleMap a) h
    rwa [q4 ha, q4 ha] at this
  · rintro x ⟨hx0, hxanti, hxsum⟩
    refine ⟨invSampleMap a x, ⟨?_, ?_⟩, q5 ha x⟩
    · intro k
      simp only [invSampleMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine mul_nonneg (q1 ha k).le ?_
      split_ifs with h
      · exact sub_nonneg.mpr (hxanti (show k ≤ ⟨k.1 + 1, h⟩ by simp [Fin.le_iff_val_le_val]))
      · exact hx0 k
    · rw [← q6 ha, q5 ha, hxsum]

lemma q8 {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ z ∈ S (n + 1),
      (W a (Fin.last n))⁻¹ ≤ sampleMap a z 0 ∧
      sampleMap a z 0 ≤ (W a 0)⁻¹) ∧
    (∃ z ∈ S (n + 1),
      sampleMap a z 0 = (W a (Fin.last n))⁻¹) ∧
    (∃ z ∈ S (n + 1),
      sampleMap a z 0 = (W a 0)⁻¹) := by
  have h0_eq : ∀ z : Fin (n + 1) → ℝ,
      sampleMap a z 0 = ∑ k : Fin (n + 1), z k * (W a k)⁻¹ := fun z ↦ by
    simp only [sampleMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_le, filter_true,
      div_eq_mul_inv]
  have hmono : Monotone (W a) := (q2 ha).monotone
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz0, hz1⟩
    rw [h0_eq]
    constructor
    · calc (W a (Fin.last n))⁻¹
          = (∑ k : Fin (n + 1), z k) * (W a (Fin.last n))⁻¹ := by rw [hz1, one_mul]
        _ = ∑ k : Fin (n + 1), z k * (W a (Fin.last n))⁻¹ := by rw [sum_mul]
        _ ≤ ∑ k : Fin (n + 1), z k * (W a k)⁻¹ :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (inv_anti₀ (q1 ha k) (hmono (Fin.le_last k))) (hz0 k)
    · calc ∑ k : Fin (n + 1), z k * (W a k)⁻¹
          ≤ ∑ k : Fin (n + 1), z k * (W a 0)⁻¹ :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (inv_anti₀ (q1 ha 0) (hmono (Fin.zero_le k))) (hz0 k)
        _ = (∑ k : Fin (n + 1), z k) * (W a 0)⁻¹ := by rw [← sum_mul]
        _ = (W a 0)⁻¹ := by rw [hz1, one_mul]
  · refine ⟨Pi.single (Fin.last n) 1, ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · by_cases h : k = Fin.last n <;> simp [h]
    · simp
    · rw [h0_eq]
      simp [Pi.single_apply]
  · refine ⟨Pi.single 0 1, ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · by_cases h : k = 0 <;> simp [h]
    · simp
    · rw [h0_eq]
      simp [Pi.single_apply]


lemma q9 {n : ℕ} (c : Fin (n + 1) → ℝ) :
    Continuous (simplexLinear c) := by
  unfold simplexLinear
  fun_prop

lemma q10 (n : ℕ) : IsClosed (E n) := by
  have h : E n =
      (⋂ k : Fin n, {u : Fin n → ℝ | 0 ≤ u k}) ∩ {u : Fin n → ℝ | ∑ k : Fin n, u k ≤ 1} := by
    ext u
    simp [E,euclidSimplex]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    (isClosed_le (continuous_finsetSum _ fun k _ ↦ continuous_apply k) continuous_const)

lemma q11 (n : ℕ) : MeasurableSet (E n) :=
  (q10 n).measurableSet

lemma q12 (n : ℕ) :
    E n ⊆ Set.univ.pi (fun _ : Fin n ↦ K) := by
  rintro u ⟨hu0, husum⟩ k _
  refine ⟨hu0 k, ?_⟩
  calc u k ≤ ∑ j : Fin n, u j :=
        single_le_sum (fun j _ ↦ hu0 j) (mem_univ k)
    _ ≤ 1 := husum

lemma q13 (n : ℕ) : volume (E n) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (q12 n))
  rw [volume_pi_pi]
  simp

lemma q14 {n : ℕ} {r : ℝ} (hr : 0 < r) (s : Set (Fin n → ℝ)) :
    volume ((fun w : Fin n → ℝ ↦ r • w) '' s) = ENNReal.ofReal (r ^ n) * volume s := by
  change volume (r • s) = ENNReal.ofReal (r ^ n) * volume s
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow, abs_of_pos hr]

lemma q15 {n : ℕ} {r : ℝ} (hr : 0 < r) (Q : (Fin n → ℝ) → Prop) :
    volume {v : Fin n → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k : Fin n, v k ≤ r ∧ Q v} =
      ENNReal.ofReal (r ^ n) *
        volume {w : Fin n → ℝ | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin n, w k ≤ 1 ∧ Q (r • w)} := by
  have heq : {v : Fin n → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k : Fin n, v k ≤ r ∧ Q v} =
      (fun w : Fin n → ℝ ↦ r • w) ''
        {w : Fin n → ℝ | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin n, w k ≤ 1 ∧ Q (r • w)} := by
    ext v
    constructor
    · rintro ⟨hv0, hvsum, hvQ⟩
      refine ⟨r⁻¹ • v, ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hv0 k), ?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        calc r⁻¹ * ∑ k : Fin n, v k ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hvsum (inv_nonneg.mpr hr.le)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      · rwa [smul_inv_smul₀ hr.ne']
      · exact smul_inv_smul₀ hr.ne' v
    · rintro ⟨w, ⟨hw0, hwsum, hwQ⟩, rfl⟩
      refine ⟨fun k ↦ mul_nonneg hr.le (hw0 k), ?_, hwQ⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      calc r * ∑ k : Fin n, w k ≤ r * 1 := mul_le_mul_of_nonneg_left hwsum hr.le
        _ = r := mul_one r
  rw [heq, q14 hr]

lemma qe {n : ℕ} (i : Fin (n + 1)) {r : ℝ} (hr : r ∉ K) (v : Fin n → ℝ) :
    i.insertNth r v ∉ E (n + 1) := fun h ↦ hr ⟨by simpa using h.1 i, by
  have := single_le_sum (fun j _ ↦ h.1 j) (mem_univ i)
  simp only [Fin.insertNth_apply_same] at this
  linarith [h.2]⟩

lemma q16 {n : ℕ} (i : Fin (n + 1)) {S : Set (Fin (n + 1) → ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ E (n + 1)) :
    volume S =
      ∫⁻ r in I, volume {v : Fin n → ℝ | i.insertNth r v ∈ S} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have h1 : volume S = (volume.prod volume) (e.symm ⁻¹' S) :=
    (he.measure_preimage hS.nullMeasurableSet).symm
  rw [h1, Measure.prod_apply (e.symm.measurable hS)]
  have hsupp : ∫⁻ r : ℝ, volume (Prod.mk r ⁻¹' (e.symm ⁻¹' S)) =
      ∫⁻ r in K, volume (Prod.mk r ⁻¹' (e.symm ⁻¹' S)) :=
    (setLIntegral_eq_of_support_subset fun r hr ↦ Classical.byContradiction fun h ↦ hr (measure_mono_null (fun v hv ↦ (qe i h v (hsub hv)).elim) measure_empty)).symm
  rw [hsupp, setLIntegral_congr Ioo_ae_eq_Icc.symm]
  rfl

lemma q17 {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (K))
    (hg_nn : ∀ r ∈ I, 0 ≤ g r) :
    ∫⁻ r in I, ENNReal.ofReal (g r) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..1, g r) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ g r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (show volume ({(1 : ℝ)} : Set ℝ) = 0 by simp)] with r hr hmem
    exact hg_nn r ⟨hmem.1, lt_of_le_of_ne hmem.2 hr⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

lemma qs {n : ℕ} (i : Fin (n + 1)) {r : ℝ} (hr : r ∈ I)
    (ih : volume (E n) = ENNReal.ofReal (1 / (n ! : ℝ))) :
    volume {v : Fin n → ℝ | i.insertNth r v ∈ E (n + 1)} =
      ENNReal.ofReal ((1 - r) ^ n / (n ! : ℝ)) := by
  have hset : {v : Fin n → ℝ | i.insertNth r v ∈ E (n + 1)} =
      {v : Fin n → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k : Fin n, v k ≤ 1 - r ∧ True} := by
    ext v
    simp only [Set.mem_ofPred_eq, E,euclidSimplex, i.forall_iff_succAbove,
      i.sum_univ_succAbove, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, and_true]
    constructor
    · rintro ⟨⟨_, hv0⟩, hsum⟩
      exact ⟨hv0, by linarith⟩
    · rintro ⟨hv0, hsum⟩
      exact ⟨⟨hr.1.le, hv0⟩, by linarith⟩
  have hsimp : {w : Fin n → ℝ | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin n, w k ≤ 1 ∧ True} = E n := by
    ext w
    simp [E,euclidSimplex]
  rw [hset, q15 (sub_pos.mpr hr.2), hsimp, ih, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.2.le) n),
    mul_one_div]


lemma q18 (n : ℕ) :
    volume (E n) = ENNReal.ofReal (1 / (n ! : ℝ)) := by
  induction n with
  | zero =>
    have huniv : E 0 = Set.univ := by
      ext u
      simp [E,euclidSimplex]
    rw [huniv]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, ofReal_one]
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    rw [q16 0 (q11 (n + 1)) Set.Subset.rfl]
    rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ qs 0 hr ih,
      q17 (by fun_prop) (fun r hr ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hr.2.le) n) (by positivity))]
    congr 1
    rw [intervalIntegral.integral_div]
    have hint : ∫ r in (0 : ℝ)..1, (1 - r) ^ n = 1 / ((n + 1 : ℕ) : ℝ) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at hsub
      rw [hsub, integral_pow]
      norm_num
    rw [hint, Nat.factorial_succ, div_div]
    push_cast
    ring

lemma q19 (n : ℕ) :
    (volume (E n)).toReal = 1 / (n ! : ℝ) := by
  rw [q18, toReal_ofReal (by positivity)]


lemma q20 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (max x 0) ^ n) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (n + 1)) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (Nat.succ_ne_zero n)]
    rw [max_eq_right hx.le, zero_pow (by omega : n ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by omega : n ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • ((max (0 + t) 0) ^ (n + 1) - (max 0 0) ^ (n + 1))‖ ≤ |t| ^ n := by
      intro t
      rw [zero_add, max_self, zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, abs_pow, abs_of_nonneg ht]
        rcases eq_or_lt_of_le ht with rfl | htpos
        · simp [zero_pow (by omega : n ≠ 0)]
        · rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
      · rw [max_eq_right (le_of_not_ge ht), zero_pow (Nat.succ_ne_zero n), abs_zero, mul_zero]
        exact pow_nonneg (abs_nonneg t) n
    have htend : Filter.Tendsto (fun t : ℝ ↦ |t| ^ n) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ |t| ^ n) (nhds 0) (nhds (|(0 : ℝ)| ^ n)) :=
        (continuous_abs.pow n).continuousAt
      simpa [zero_pow (by omega : n ≠ 0)] using h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm (fun t ↦ hbound t) htend
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (n + 1)) =ᶠ[nhds x] fun t ↦ t ^ (n + 1) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left hx.le]
    exact (hasDerivAt_pow (n + 1) x).congr_of_eventuallyEq hev

lemma q21 {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) (hβ : β ≠ 0) :
    ((n + 1 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..1, (max (α - β * r) 0) ^ n =
      ((max α 0) ^ (n + 1) - (max (α - β) 0) ^ (n + 1)) / β := by
  let F : ℝ → ℝ := fun r ↦ -((max (α - β * r) 0) ^ (n + 1)) / (((n + 1 : ℕ) : ℝ) * β)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((max (α - β * r) 0) ^ n) r := by
    intro r _
    have hlin : HasDerivAt (fun s : ℝ ↦ α - β * s) (-β) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ β * s) β r := by
        have h := (hasDerivAt_id r).const_mul β
        rwa [mul_one] at h
      have h2 := (hasDerivAt_const r α).sub h1
      rwa [zero_sub] at h2
    have hcomp := (q20 hn (α - β * r)).comp r hlin
    have hneg := hcomp.neg.div_const (((n + 1 : ℕ) : ℝ) * β)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hval : -(((n + 1 : ℕ) : ℝ) * (max (α - β * r) 0) ^ n * -β) / (((n + 1 : ℕ) : ℝ) * β) =
        (max (α - β * r) 0) ^ n := by
      field_simp [hn1, hβ]
    rwa [hval] at hneg
  have hint : IntervalIntegrable (fun r : ℝ ↦ (max (α - β * r) 0) ^ n) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, sub_zero]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1, hβ]
  ring

lemma q22 {n : ℕ} {c : Fin (n + 2) → ℝ} (hc : Function.Injective c) :
    ∑ k : Fin (n + 2), 1 / ∏ j ∈ univ.erase k, (c k - c j) = 0 := by
  have hsum : ∑ k ∈ (univ : Finset (Fin (n + 2))),
      Lagrange.basis (univ : Finset (Fin (n + 2))) c k = 1 :=
    Lagrange.sum_basis hc.injOn univ_nonempty
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (n + 1)) hsum
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero n)] at hcoeff
  rw [← hcoeff]
  refine sum_congr rfl fun k _ ↦ ?_
  have hdeg : (Lagrange.basis (univ : Finset (Fin (n + 2))) c k).natDegree = n + 1 := by
    rw [Lagrange.natDegree_basis hc.injOn (mem_univ k)]
    simp
  rw [← hdeg, Polynomial.coeff_natDegree, Lagrange.basis, Polynomial.leadingCoeff_prod]
  have hdiv : ∀ j ∈ univ.erase k,
      (Lagrange.basisDivisor (c k) (c j)).leadingCoeff = (c k - c j)⁻¹ := by
    intro j hj
    have hne : c k - c j ≠ 0 := sub_ne_zero.mpr (hc.ne (ne_of_mem_erase hj).symm)
    rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_X_sub_C, mul_one]
  rw [prod_congr rfl hdiv, Finset.prod_inv_distrib, one_div]

lemma q23 (c : Fin 2 → ℝ) (hc : Function.Injective c) (t : ℝ) :
    (volume (E 1 ∩ {u : Fin 1 → ℝ | t < simplexLinear c u})).toReal =
      ∑ k : Fin 2, (max (c k - t) 0) ^ 1 / ∏ j ∈ univ.erase k, (c k - c j) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have he : MeasurePreserving e volume volume :=
    measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure ℝ))
  let S1 : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ t < c 0 * x + c 1 * (1 - x)}
  have hS1_meas : MeasurableSet S1 :=
    (isClosed_le continuous_const continuous_id).measurableSet.inter
      ((isClosed_le continuous_id continuous_const).measurableSet.inter
        (isOpen_lt continuous_const
          (show Continuous (fun x : ℝ ↦ c 0 * x + c 1 * (1 - x)) by fun_prop)).measurableSet)
  have hpre : e ⁻¹' S1 = E 1 ∩ {u : Fin 1 → ℝ | t < simplexLinear c u} := by
    ext u
    have heu : e u = u 0 := rfl
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have h1 : Fin.last 1 = 1 := rfl
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S1, E,euclidSimplex,
      simplexLinear, Fin.forall_fin_one, Fin.sum_univ_one, heu, h0, h1]
    tauto
  have hvol : volume (E 1 ∩ {u : Fin 1 → ℝ | t < simplexLinear c u}) = volume S1 := by
    rw [← hpre, he.measure_preimage hS1_meas.nullMeasurableSet]
  rw [hvol]
  have hrhs : ∑ k : Fin 2, (max (c k - t) 0) ^ 1 / ∏ j ∈ univ.erase k, (c k - c j) =
      max (c 0 - t) 0 / (c 0 - c 1) + max (c 1 - t) 0 / (c 1 - c 0) := by
    rw [Fin.sum_univ_two]
    have he0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1]
    simp
  rw [hrhs]
  have k1 : I ⊆ S1 → (volume S1).toReal = 1 := fun h ↦ by
    have a := measure_mono (μ := volume) h
    have b := measure_mono (μ := volume) (show S1 ⊆ K from fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    simp only [I, K, Real.volume_Ioo, Real.volume_Icc, sub_zero, ofReal_one] at a b
    rw [le_antisymm b a]
    simp
  have k0 : (∀ x, x ∉ S1) → (volume S1).toReal = 0 := fun h ↦ by
    rw [Set.eq_empty_iff_forall_notMem.2 h, measure_empty]
    rfl
  rcases lt_or_gt_of_ne (hc.ne (by decide : (0 : Fin 2) ≠ 1)) with hlt | hgt
  · have hdiff : 0 < c 1 - c 0 := sub_pos.mpr hlt
    rcases le_or_gt t (c 0) with ht0 | ht0
    · rw [k1 fun x hx ↦ ⟨hx.1.le, hx.2.le, by nlinarith [hx.1, hx.2]⟩, max_eq_left (sub_nonneg.mpr ht0),
        max_eq_left (by linarith)]
      field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']
      ring
    · rcases lt_or_ge t (c 1) with ht1 | ht1
      · let b := (c 1 - t) / (c 1 - c 0)
        have hb0 : 0 < b := div_pos (sub_pos.mpr ht1) hdiff
        have hb1 : b < 1 := (div_lt_one hdiff).mpr (by linarith)
        have hS1_eq : S1 = Set.Ico (0 : ℝ) b := by
          ext x
          simp only [S1, Set.mem_ofPred_eq, Set.mem_Ico, b, lt_div_iff₀ hdiff]
          constructor
          · rintro ⟨hx0, _, hxt⟩
            exact ⟨hx0, by linarith⟩
          · rintro ⟨hx0, hxb⟩
            exact ⟨hx0, by nlinarith [(lt_div_iff₀ hdiff).mpr hxb, hb1], by linarith⟩
        rw [hS1_eq, Real.volume_Ico, sub_zero, toReal_ofReal hb0.le,
          max_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add]
      · rw [k0 fun x ⟨hx0, hx1, hxt⟩ ↦ by nlinarith,
          max_eq_right (by linarith), max_eq_right (by linarith), zero_div, zero_div, add_zero]
  · have hdiff : 0 < c 0 - c 1 := sub_pos.mpr hgt
    rcases le_or_gt t (c 1) with ht1 | ht1
    · rw [k1 fun x hx ↦ ⟨hx.1.le, hx.2.le, by nlinarith [hx.1, hx.2]⟩, max_eq_left (by linarith),
        max_eq_left (by linarith)]
      field_simp [sub_ne_zero.mpr hgt.ne', sub_ne_zero.mpr hgt.ne]
      ring
    · rcases lt_or_ge t (c 0) with ht0 | ht0
      · let a := (t - c 1) / (c 0 - c 1)
        have ha0 : 0 < a := div_pos (sub_pos.mpr ht1) hdiff
        have ha1 : a < 1 := (div_lt_one hdiff).mpr (by linarith)
        have hS1_eq : S1 = Set.Ioc a 1 := by
          ext x
          simp only [S1, Set.mem_ofPred_eq, Set.mem_Ioc, a, div_lt_iff₀ hdiff]
          constructor
          · rintro ⟨_, hx1, hxt⟩
            exact ⟨by linarith, hx1⟩
          · rintro ⟨hax, hx1⟩
            exact ⟨by nlinarith [(div_lt_iff₀ hdiff).mpr hax, ha0], hx1, by linarith⟩
        rw [hS1_eq, Real.volume_Ioc, toReal_ofReal (sub_nonneg.mpr ha1.le),
          max_eq_left (by linarith), max_eq_right (by linarith), zero_div, add_zero]
        dsimp [a]
        field_simp [hdiff.ne']
        ring
      · rw [k0 fun x ⟨hx0, hx1, hxt⟩ ↦ by nlinarith,
          max_eq_right (by linarith), max_eq_right (by linarith), zero_div, zero_div, add_zero]

lemma q24 (n : ℕ) (hn : 1 ≤ n) :
    ∀ (c : Fin (n + 1) → ℝ), Function.Injective c → ∀ (t : ℝ),
      (n ! : ℝ) *
          (volume (E n ∩ {u : Fin n → ℝ | t < simplexLinear c u})).toReal =
        ∑ k : Fin (n + 1),
          (max (c k - t) 0) ^ n / ∏ j ∈ univ.erase k, (c k - c j) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · intro c hc t
      simpa using q23 c hc t
    · intro c hc t
      have hm1 : 1 ≤ m + 1 := by omega
      let c' : Fin (m + 2) → ℝ := fun j ↦ c j.succ
      have hc' : Function.Injective c' := hc.comp (Fin.succ_injective _)
      let S : Set (Fin (m + 2) → ℝ) :=
        E (m + 2) ∩ {u : Fin (m + 2) → ℝ | t < simplexLinear c u}
      have hS_meas : MeasurableSet S :=
        (q11 (m + 2)).inter
          (isOpen_lt continuous_const (q9 c)).measurableSet
      have hpeel := q16 (0 : Fin (m + 2)) hS_meas Set.inter_subset_left
      let g : ℝ → ℝ := fun r ↦
        ∑ j : Fin (m + 2),
          (max ((c j.succ - t) - (c j.succ - c 0) * r) 0) ^ (m + 1) /
            ∏ l ∈ univ.erase j, (c j.succ - c l.succ)
      have hslice : ∀ r ∈ I,
          volume {v : Fin (m + 1) → ℝ | (0 : Fin (m + 2)).insertNth r v ∈ S} =
            ENNReal.ofReal (g r / ((m + 1)! : ℝ)) := by
        intro r hr
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        have hset : {v : Fin (m + 1) → ℝ | (0 : Fin (m + 2)).insertNth r v ∈ S} =
            {v : Fin (m + 1) → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k : Fin (m + 1), v k ≤ 1 - r ∧
              t < c 0 * r + ∑ k : Fin (m + 1), c' k.castSucc * v k +
                c' (Fin.last (m + 1)) * (1 - r - ∑ k : Fin (m + 1), v k)} := by
          ext v
          simp only [Set.mem_ofPred_eq, S, Set.mem_inter_iff, E,euclidSimplex, simplexLinear,
            (0 : Fin (m + 2)).forall_iff_succAbove, (0 : Fin (m + 2)).sum_univ_succAbove,
            Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.castSucc_zero, c']
          simp only [Fin.succAbove_zero]
          have hlast : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
          have hcast : ∀ k : Fin (m + 1), k.succ.castSucc = k.castSucc.succ := fun _ ↦ rfl
          simp_rw [hcast, hlast]
          constructor
          · rintro ⟨⟨⟨_, hv0⟩, hsum⟩, hlt⟩
            exact ⟨hv0, by linarith, by linarith⟩
          · rintro ⟨hv0, hsum, hlt⟩
            exact ⟨⟨⟨hr.1.le, hv0⟩, by linarith⟩, by linarith⟩
        rw [hset, q15 h1r]
        let t' : ℝ := (t - c 0 * r) / (1 - r)
        have hset' :
            {w : Fin (m + 1) → ℝ | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin (m + 1), w k ≤ 1 ∧
              t < c 0 * r + ∑ k : Fin (m + 1), c' k.castSucc * ((1 - r) • w) k +
                c' (Fin.last (m + 1)) * (1 - r - ∑ k : Fin (m + 1), ((1 - r) • w) k)} =
            E (m + 1) ∩ {w : Fin (m + 1) → ℝ | t' < simplexLinear c' w} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, E,euclidSimplex, simplexLinear,
            Pi.smul_apply, smul_eq_mul, t']
          have hlin : c 0 * r + ∑ k : Fin (m + 1), c' k.castSucc * ((1 - r) * w k) +
              c' (Fin.last (m + 1)) * (1 - r - ∑ k : Fin (m + 1), (1 - r) * w k) =
              c 0 * r + (1 - r) * (∑ k : Fin (m + 1), c' k.castSucc * w k +
                c' (Fin.last (m + 1)) * (1 - ∑ k : Fin (m + 1), w k)) := by
            have hs1 : ∑ k : Fin (m + 1), c' k.castSucc * ((1 - r) * w k) =
                (1 - r) * ∑ k : Fin (m + 1), c' k.castSucc * w k := by
              rw [mul_sum]
              refine sum_congr rfl fun k _ ↦ by ring
            have hs2 : ∑ k : Fin (m + 1), (1 - r) * w k = (1 - r) * ∑ k : Fin (m + 1), w k := by
              rw [mul_sum]
            rw [hs1, hs2]
            ring
          rw [hlin, div_lt_iff₀ h1r]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
        rw [hset']
        have hvol_fin : volume (E (m + 1) ∩
            {w : Fin (m + 1) → ℝ | t' < simplexLinear c' w}) ≠ ⊤ :=
          ne_top_of_le_ne_top (q13 (m + 1))
            (measure_mono Set.inter_subset_left)
        have hih := ih hm1 c' hc' t'
        have hfac : ((m + 1)! : ℝ) ≠ 0 := by positivity
        have htoReal : (volume (E (m + 1) ∩
            {w : Fin (m + 1) → ℝ | t' < simplexLinear c' w})).toReal =
            (∑ j : Fin (m + 2),
              (max (c' j - t') 0) ^ (m + 1) / ∏ l ∈ univ.erase j, (c' j - c' l)) /
              ((m + 1)! : ℝ) := by
          rw [← hih, mul_div_cancel_left₀ _ hfac]
        rw [← ofReal_toReal hvol_fin, htoReal,
          ← ofReal_mul (pow_nonneg h1r.le (m + 1))]
        congr 1
        rw [mul_div_assoc', mul_sum]
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        have hmax : (1 - r) * max (c' j - t') 0 =
            max ((c j.succ - t) - (c j.succ - c 0) * r) 0 := by
          rw [mul_max_of_nonneg _ _ h1r.le, mul_zero]
          congr 1
          dsimp [t', c']
          field_simp [h1r.ne']
          ring
        exact hmax
      have hg_nn : ∀ r ∈ I, 0 ≤ g r / ((m + 1)! : ℝ) := by
        intro r hr
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        have hfac : (0 : ℝ) < ((m + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hih := ih hm1 c' hc' ((t - c 0 * r) / (1 - r))
        have hnn0 : 0 ≤ ∑ j : Fin (m + 2),
            (max (c' j - (t - c 0 * r) / (1 - r)) 0) ^ (m + 1) /
              ∏ l ∈ univ.erase j, (c' j - c' l) := by
          rw [← hih]
          exact mul_nonneg hfac.le toReal_nonneg
        have hgeq : g r = (1 - r) ^ (m + 1) * ∑ j : Fin (m + 2),
            (max (c' j - (t - c 0 * r) / (1 - r)) 0) ^ (m + 1) /
              ∏ l ∈ univ.erase j, (c' j - c' l) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_div_assoc', ← mul_pow]
          congr 2
          rw [mul_max_of_nonneg _ _ h1r.le, mul_zero]
          congr 1
          dsimp [c']
          field_simp [h1r.ne']
          ring
        rw [hgeq]
        exact div_nonneg (mul_nonneg (pow_nonneg h1r.le _) hnn0) hfac.le
      have hg_cont : ContinuousOn (fun r ↦ g r / ((m + 1)! : ℝ)) (K) := by
        refine (Continuous.div_const ?_ _).continuousOn
        unfold g
        exact continuous_finsetSum _ fun j _ ↦
          Continuous.div_const (by fun_prop) _
      have hvolS : volume S = ENNReal.ofReal (∫ r in (0 : ℝ)..1, g r / ((m + 1)! : ℝ)) := by
        rw [hpeel, setLIntegral_congr_fun measurableSet_Ioo hslice,
          q17 hg_cont hg_nn]
      have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..1, g r / ((m + 1)! : ℝ) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_nonneg_of_ae_restrict ?_
        change ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ g r / ((m + 1)! : ℝ)
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({(1 : ℝ)} : Set ℝ) = 0 by simp)] with r hr hmem
        exact hg_nn r ⟨hmem.1, lt_of_le_of_ne hmem.2 hr⟩
      change ((m + 2)! : ℝ) * (volume S).toReal = _
      rw [hvolS, toReal_ofReal hint_nn, intervalIntegral.integral_div, Nat.factorial_succ]
      push_cast
      have hfac0 : ((m + 1)! : ℝ) ≠ 0 := by positivity
      have hcancel : (((m : ℝ) + 1 + 1) * ((m + 1)! : ℝ)) *
          ((∫ r in (0 : ℝ)..1, g r) / ((m + 1)! : ℝ)) =
          ((m + 2 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..1, g r := by
        push_cast
        field_simp [hfac0]
        ring
      rw [hcancel]
      have hterm_int : ∀ j : Fin (m + 2),
          IntervalIntegrable
            (fun r : ℝ ↦
              (max ((c j.succ - t) - (c j.succ - c 0) * r) 0) ^ (m + 1) /
                ∏ l ∈ univ.erase j, (c j.succ - c l.succ)) volume 0 1 := fun j ↦
        (Continuous.div_const (by fun_prop) _).intervalIntegrable 0 1
      have hsum_int : ∫ r in (0 : ℝ)..1, g r =
          ∑ j : Fin (m + 2),
            (∫ r in (0 : ℝ)..1, (max ((c j.succ - t) - (c j.succ - c 0) * r) 0) ^ (m + 1)) /
              ∏ l ∈ univ.erase j, (c j.succ - c l.succ) := by
        dsimp only [g]
        rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hterm_int j)]
        refine sum_congr rfl fun j _ ↦ intervalIntegral.integral_div _ _
      rw [hsum_int, mul_sum]
      have hprod_split : ∀ j : Fin (m + 2),
          (c j.succ - c 0) * ∏ l ∈ univ.erase j, (c j.succ - c l.succ) =
            ∏ i ∈ (univ : Finset (Fin (m + 3))).erase j.succ, (c j.succ - c i) := by
        intro j
        have h0mem : (0 : Fin (m + 3)) ∈ (univ : Finset (Fin (m + 3))).erase j.succ :=
          mem_erase.mpr ⟨Fin.succ_ne_zero j |>.symm, mem_univ 0⟩
        rw [← mul_prod_erase _ _ h0mem]
        congr 1
        refine prod_bij (fun l _ ↦ l.succ) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [mem_erase, mem_univ, and_true] at hl ⊢
          exact ⟨Fin.succ_ne_zero l, fun h ↦ hl (Fin.succ_injective _ h)⟩
        · intro l₁ _ l₂ _ h
          exact Fin.succ_injective _ h
        · intro i hi
          simp only [mem_erase, mem_univ, and_true] at hi
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hi.1
          exact ⟨l, mem_erase.mpr ⟨fun h ↦ hi.2 (congrArg Fin.succ h), mem_univ l⟩,
            rfl⟩
        · intro _ _; rfl
      have heval : ∀ j : Fin (m + 2),
          ((m + 2 : ℕ) : ℝ) *
            ((∫ r in (0 : ℝ)..1, (max ((c j.succ - t) - (c j.succ - c 0) * r) 0) ^ (m + 1)) /
              ∏ l ∈ univ.erase j, (c j.succ - c l.succ)) =
          (max (c j.succ - t) 0) ^ (m + 2) /
              ∏ i ∈ (univ : Finset (Fin (m + 3))).erase j.succ, (c j.succ - c i) -
            (max (c 0 - t) 0) ^ (m + 2) *
              (1 / ∏ i ∈ (univ : Finset (Fin (m + 3))).erase j.succ, (c j.succ - c i)) := by
        intro j
        have hβ : c j.succ - c 0 ≠ 0 := sub_ne_zero.mpr (hc.ne (Fin.succ_ne_zero j))
        rw [← mul_div_assoc, q21 hm1 (c j.succ - t) (c j.succ - c 0) hβ]
        have hsub : (c j.succ - t) - (c j.succ - c 0) = c 0 - t := by ring
        rw [hsub, div_div, hprod_split j, sub_div, mul_one_div]
      simp_rw [heval]
      rw [sum_sub_distrib, ← mul_sum]
      have hlag : ∑ j : Fin (m + 2),
          1 / ∏ i ∈ (univ : Finset (Fin (m + 3))).erase j.succ, (c j.succ - c i) =
          -(1 / ∏ i ∈ (univ : Finset (Fin (m + 3))).erase 0, (c 0 - c i)) := by
        have h0 := q22 hc
        rw [Fin.sum_univ_succ] at h0
        linarith
      rw [hlag]
      conv_rhs => rw [Fin.sum_univ_succ]
      ring

lemma q25 {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    (volume
        (E n ∩
          {u : Fin n → ℝ |
            simplexLinear (fun k ↦ (W a k)⁻¹) u ≤ t})).toReal /
        (volume (E n)).toReal =
      1 - ∑ k : Fin (n + 1),
        (max ((W a k)⁻¹ - t) 0) ^ n /
          ∏ j ∈ univ.erase k,
            ((W a k)⁻¹ - (W a j)⁻¹) := by
  let c : Fin (n + 1) → ℝ := fun k ↦ (W a k)⁻¹
  let A := E n ∩ {u : Fin n → ℝ | simplexLinear c u ≤ t}
  let B := E n ∩ {u : Fin n → ℝ | t < simplexLinear c u}
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun u huA huB ↦
      not_lt_of_ge (show simplexLinear c u ≤ t from huA.2) (show t < simplexLinear c u from huB.2)
  have hunion : A ∪ B = E n := by
    ext u
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (simplexLinear c u) t with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hB_meas : MeasurableSet B :=
    (q11 n).inter
      (isOpen_lt continuous_const (q9 c)).measurableSet
  have hadd : volume (E n) = volume A + volume B := by
    rw [← hunion, measure_union hdisj hB_meas]
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (q13 n) (measure_mono Set.inter_subset_left)
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (q13 n) (measure_mono Set.inter_subset_left)
  have hsum : (volume (E n)).toReal = (volume A).toReal + (volume B).toReal := by
    rw [hadd, toReal_add hA_fin hB_fin]
  have hali := q24 n hn c (q3 ha) t
  have hvol := q19 n
  have hfac0 : (n ! : ℝ) ≠ 0 := by positivity
  rw [hvol]
  change (volume A).toReal / (1 / (n ! : ℝ)) = _
  rw [← hali]
  have hsum' : (volume A).toReal = 1 / (n ! : ℝ) - (volume B).toReal := by
    rw [← hvol]
    linarith
  rw [hsum']
  field_simp [hfac0]
  rfl


lemma q26 (m : ℕ) (k : Fin (m + 1)) :
    ∫ u in E (m + 1), u k = 1 / ((m + 2)! : ℝ) := by
  have hnn : 0 ≤ᵐ[volume.restrict (E (m + 1))] fun u : Fin (m + 1) → ℝ ↦ u k := by
    change ∀ᵐ u ∂(volume.restrict (E (m + 1))), 0 ≤ u k
    rw [ae_restrict_iff' (q11 (m + 1))]
    exact Filter.Eventually.of_forall fun u hu ↦ hu.1 k
  have hmeas : AEStronglyMeasurable (fun u : Fin (m + 1) → ℝ ↦ u k)
      (volume.restrict (E (m + 1))) :=
    (continuous_apply k).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm
  let f : (Fin (m + 1) → ℝ) → ENNReal :=
    (E (m + 1)).indicator (fun u ↦ ENNReal.ofReal (u k))
  have hf_meas : Measurable f :=
    (continuous_ofReal.comp (continuous_apply k)).measurable.indicator
      (q11 (m + 1))
  have hlint : ∫⁻ u in E (m + 1), ENNReal.ofReal (u k) =
      ∫⁻ p : ℝ × (Fin m → ℝ), (f ∘ e.symm) p ∂(volume.prod volume) := by
    rw [← lintegral_indicator (q11 (m + 1))]
    exact (he.lintegral_comp hf_meas).symm
  rw [hlint, lintegral_prod _ (hf_meas.comp he.measurable).aemeasurable]
  simp only [Function.comp_apply]
  have hinner : ∀ r : ℝ, (∫⁻ v : Fin m → ℝ, f (e.symm (r, v))) =
      ENNReal.ofReal r * volume {v : Fin m → ℝ | k.insertNth r v ∈ E (m + 1)} := fun r ↦ by
    have hfun : (fun v : Fin m → ℝ ↦ f (e.symm (r, v))) =
        {v : Fin m → ℝ | k.insertNth r v ∈ E (m + 1)}.indicator
          (fun _ ↦ ENNReal.ofReal r) := by
      ext v
      change (E (m + 1)).indicator (fun u ↦ ENNReal.ofReal (u k)) (k.insertNth r v) = _
      by_cases hv : k.insertNth r v ∈ E (m + 1) <;> simp [hv]
    rw [hfun, lintegral_indicator_const (show MeasurableSet {v : Fin m → ℝ | k.insertNth r v ∈ E (m + 1)} from (q11 (m + 1)).preimage (he.measurable.comp measurable_prodMk_left))]
  simp_rw [hinner]
  have hsupp : ∫⁻ r : ℝ, ENNReal.ofReal r * volume {v : Fin m → ℝ | k.insertNth r v ∈ E (m + 1)} =
      ∫⁻ r in I, ENNReal.ofReal (r * (1 - r) ^ m / (m ! : ℝ)) := by
    refine (setLIntegral_eq_of_support_subset (s := K) fun r hr ↦
      Classical.byContradiction fun h ↦ hr (by simp [qe k h])).symm.trans ?_
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [qs k hr (q18 m), ← ENNReal.ofReal_mul hr.1.le, mul_div_assoc]

  rw [hsupp, q17 (by fun_prop) (fun r hr ↦
    div_nonneg (mul_nonneg hr.1.le (pow_nonneg (sub_nonneg.mpr hr.2.le) m)) (by positivity))]
  have hint : ∫ r in (0 : ℝ)..1, r * (1 - r) ^ m / (m ! : ℝ) =
      1 / ((m + 2)! : ℝ) := by
    rw [intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (1 - x) * x ^ m) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self, _root_.sub_sub_cancel] at hsub
    rw [hsub]
    have hexp : ∀ x : ℝ, (1 - x) * x ^ m = x ^ m - x ^ (m + 1) := fun x ↦ by
      rw [sub_mul, one_mul, pow_succ']
    simp_rw [hexp]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_pow, integral_pow]
    norm_num
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm1, hm2, hmf]
    ring
  rw [hint, toReal_ofReal (by positivity)]

lemma q27 {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ) :
    (n ! : ℝ) * ∫ u in E n, simplexLinear c u =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hfin : volume (E (m + 1)) < ⊤ :=
    lt_top_iff_ne_top.mpr (q13 (m + 1))
  have : IsFiniteMeasure (volume.restrict (E (m + 1))) :=
    ⟨by simpa using hfin⟩
  have hint_coord : ∀ k : Fin (m + 1),
      IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ u k) (E (m + 1)) volume := by
    intro k
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (continuous_apply k).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (q11 (m + 1))]
    exact Filter.Eventually.of_forall fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 k)]
      exact (q12 (m + 1) hu k (Set.mem_univ k)).2
  have h1 : ∫ u in E (m + 1), simplexLinear c u =
      ∑ k : Fin (m + 1), c k.castSucc * (∫ u in E (m + 1), u k) +
      c (Fin.last (m + 1)) *
        ((volume (E (m + 1))).toReal -
          ∑ k : Fin (m + 1), ∫ u in E (m + 1), u k) := by
    unfold simplexLinear
    have hint1 : IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ ∑ k : Fin (m + 1), c k.castSucc * u k)
        (E (m + 1)) volume :=
      integrable_finsetSum _ fun k _ ↦ (hint_coord k).const_mul _
    have hint2 : IntegrableOn
        (fun u : Fin (m + 1) → ℝ ↦ c (Fin.last (m + 1)) * (1 - ∑ k : Fin (m + 1), u k))
        (E (m + 1)) volume :=
      ((integrable_const (1 : ℝ)).sub (integrable_finsetSum _ fun k _ ↦ hint_coord k)).const_mul _
    rw [integral_add hint1 hint2,
      integral_finsetSum _ (fun k _ ↦ (hint_coord k).const_mul _),
      integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) (integrable_finsetSum _ fun k _ ↦ hint_coord k),
      integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
      integral_finsetSum _ (fun k _ ↦ hint_coord k)]
    simp_rw [integral_const_mul]
  rw [h1, q19]
  simp_rw [q26]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul, Fin.sum_univ_castSucc]
  have hfac1 : ((m + 1)! : ℝ) ≠ 0 := by positivity
  have hfac2 : ((m + 2)! : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hfac2]
  field_simp [hfac1, hm2]
  push_cast
  ring

end OMA_mo_243687

theorem OMA.solution : type_of% @OMA.S_mo_243687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ a ha
    have hrange := OMA_mo_243687.q8 ha
    exact ⟨OMA_mo_243687.q4 ha,
      OMA_mo_243687.q5 ha,
      OMA_mo_243687.q7 ha,
      hrange.1, hrange.2.1, hrange.2.2⟩
  · exact OMA_mo_243687.q24
  · intro n hn a ha t
    exact OMA_mo_243687.q25 hn a ha t
  · refine ⟨OMA_mo_243687.q19, ?_⟩
    intro n hn a _
    exact OMA_mo_243687.q27 hn _
