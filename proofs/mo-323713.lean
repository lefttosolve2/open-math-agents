import OMAStatements.S_mo_323713

namespace OMA.X_mo_323713

open MeasureTheory Set Filter
open scoped Topology ENNReal

abbrev J := Icc (0 : ℝ) 1

lemma volume_affine (a b : ℝ) (s : Set ℝ) (ha : a ≠ 0) :
    volume ((fun x => b + a * x) '' s) = ENNReal.ofReal |a| * volume s := by
  have he : (fun x => b + a * x) '' s =
      (fun x => -b + x) ⁻¹' ((a⁻¹ * ·) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a⁻¹ * (-b + (b + a * x)) ∈ s
      rw [neg_add_cancel_left, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      exact hx
    · intro hy
      change a⁻¹ * (-b + y) ∈ s at hy
      refine ⟨_, hy, ?_⟩
      change b + a * (a⁻¹ * (-b + y)) = y
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_neg_cancel_left]
  rw [he, measure_preimage_add, Real.volume_preimage_mul_left (inv_ne_zero ha), inv_inv]

lemma cantor_null : volume cantorSet = 0 := by
  have hfin : volume cantorSet ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono cantorSet_subset_unitInterval) (by simp [Real.volume_Icc])).ne
  have h1 : (· / 3) '' cantorSet = (fun x : ℝ => 0 + (1 / 3) * x) '' cantorSet := by
    congr 1
    funext x
    ring
  have h2 : (fun x : ℝ => (2 + x) / 3) '' cantorSet =
      (fun x : ℝ => 2 / 3 + (1 / 3) * x) '' cantorSet := by
    congr 1
    funext x
    ring
  have hh : volume cantorSet ≤
      ENNReal.ofReal (1 / 3) * volume cantorSet + ENNReal.ofReal (1 / 3) * volume cantorSet := by
    calc
      _ = volume ((· / 3) '' cantorSet ∪ (fun x : ℝ => (2 + x) / 3) '' cantorSet) :=
        congrArg volume cantorSet_eq_union_halves
      _ ≤ _ := by
        rw [h1, h2]
        convert measure_union_le (μ := volume) _ _ using 1
        rw [volume_affine _ _ _ (by norm_num), volume_affine _ _ _ (by norm_num)]
        norm_num
  have hreal := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 3 : ℝ))] at hreal
  apply ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right hfin
  linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]

noncomputable def rationals : ℕ → ℚ := (exists_surjective_nat ℚ).choose

lemma rationals_surj : Function.Surjective rationals := (exists_surjective_nat ℚ).choose_spec

noncomputable def digits (x : ℝ) (n : ℕ) : Fin 3 :=
  if (rationals n : ℝ) < x then 2 else 0

lemma digits_ne_one (x : ℝ) (n : ℕ) : digits x n ≠ 1 := by
  unfold digits
  split <;> decide

noncomputable def embed (x : ℝ) : ℝ := Real.ofDigits (digits x)

lemma embed_mem (x : ℝ) : embed x ∈ cantorSet :=
  ofDigits_zero_two_sequence_mem_cantorSet (digits_ne_one x)

lemma embed_mono : StrictMono embed := by
  intro x y hxy
  obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hxy
  obtain ⟨i, rfl⟩ := rationals_surj q
  unfold embed Real.ofDigits
  apply Summable.tsum_lt_tsum (i := i) _ _ Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro n
    unfold Real.ofDigitsTerm digits
    split_ifs with hx hy hy
    · rfl
    · exact (hy (hx.trans hxy)).elim
    · simp
    · rfl
  · unfold Real.ofDigitsTerm digits
    rw [if_neg (not_lt_of_ge hqx.le), if_pos hqy]
    norm_num

abbrev Window := {q : ℚ × ℚ // 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1}

instance : Nonempty Window := ⟨⟨(1 / 3, 2 / 3), by norm_num⟩⟩

noncomputable def windows : ℕ → Window := (exists_surjective_nat Window).choose

lemma windows_surj : Function.Surjective windows := (exists_surjective_nat Window).choose_spec

def window (n : ℕ) : Set ℝ := Ioo ((windows n).1.1 : ℝ) ((windows n).1.2 : ℝ)

lemma open_window (n : ℕ) : IsOpen (window n) := isOpen_Ioo

lemma window_subset (n : ℕ) : window n ⊆ J := by
  intro x hx
  have hl : (0 : ℝ) < ((windows n).1.1 : ℝ) := by exact_mod_cast (windows n).2.1
  have hr : ((windows n).1.2 : ℝ) < (1 : ℝ) := by exact_mod_cast (windows n).2.2.2
  exact ⟨(hl.trans hx.1).le, (hx.2.trans hr).le⟩

lemma window_pos (n : ℕ) : 0 < volume (window n) := by
  have hl : ((windows n).1.1 : ℝ) < ((windows n).1.2 : ℝ) := by exact_mod_cast (windows n).2.2.1
  exact Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)

noncomputable def affine (p : ℝ × ℝ) (x : ℝ) := p.1 + p.2 * x

noncomputable def copy (p : ℝ × ℝ) : Set ℝ := affine p '' cantorSet

lemma copy_closed (p : ℝ × ℝ) : IsClosed (copy p) :=
  (isCompact_cantorSet.image (by unfold affine; fun_prop)).isClosed

lemma copy_null (p : ℝ × ℝ) : volume (copy p) = 0 := by
  by_cases hp : p.2 = 0
  · have hsub : copy p ⊆ {p.1} := by
      rintro _ ⟨x, hx, rfl⟩
      simp [affine, hp]
    exact measure_mono_null hsub (measure_singleton _)
  · change volume ((fun x => p.1 + p.2 * x) '' cantorSet) = 0
    rw [volume_affine _ _ _ hp, cantor_null, mul_zero]

def CellOK (n : ℕ) (old : ∀ k < n, ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.2 ∧ copy p ⊆ window n ∧ ∀ k (hk : k < n), Disjoint (copy p) (copy (old k hk))

lemma exists_cell (n : ℕ) (old : ∀ k < n, ℝ × ℝ) : ∃ p, CellOK n old p := by
  let U := ⋃ k : Fin n, copy (old k k.isLt)
  have hc : IsClosed U := isClosed_iUnion_of_finite (fun k => copy_closed _)
  have hnull : volume U = 0 := measure_iUnion_null (fun k => copy_null _)
  have hne : (window n \ U).Nonempty := by
    by_contra hh
    have hsub : window n ⊆ U := by
      intro x hx
      by_contra hy
      exact hh ⟨x, hx, hy⟩
    exact (window_pos n).ne' (measure_mono_null hsub hnull)
  obtain ⟨x, hx⟩ := hne
  have ho : IsOpen (window n \ U) := (open_window n).inter hc.isOpen_compl
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp ho x hx
  have himg : copy (x, ε / 2) ⊆ window n \ U := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := cantorSet_subset_unitInterval hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [affine, add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg (by positivity) hy'.1)]
    nlinarith [mul_le_mul_of_nonneg_left hy'.2 (show 0 ≤ ε / 2 by positivity)]
  refine ⟨(x, ε / 2), by positivity, fun y hy => (himg hy).1, ?_⟩
  intro k hk
  rw [Set.disjoint_left]
  intro y hy hz
  exact (himg hy).2 (mem_iUnion.mpr ⟨⟨k, hk⟩, hz⟩)

noncomputable def cell (n : ℕ) : ℝ × ℝ :=
  Nat.strongRecOn n fun n old => (exists_cell n old).choose

lemma cell_ok (n : ℕ) : CellOK n (fun k _ => cell k) (cell n) := by
  unfold cell
  rw [Nat.strongRecOn_eq]
  exact (exists_cell n _).choose_spec

noncomputable def place (n : ℕ) (x : ℝ) : ℝ := affine (cell n) (embed x)

lemma place_window (n : ℕ) (x : ℝ) : place n x ∈ window n :=
  (cell_ok n).2.1 (mem_image_of_mem _ (embed_mem x))

lemma place_strict (n : ℕ) : StrictMono (place n) := by
  intro x y h
  unfold place affine
  exact add_lt_add_right (mul_lt_mul_of_pos_left (embed_mono h) (cell_ok n).1) _

noncomputable def loc (n : ℕ) (x : J) : J :=
  ⟨place n x, window_subset n (place_window n x)⟩

lemma loc_inj : Function.Injective (fun p : ℕ × J => loc p.1 p.2) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  have he : place n x = place m y := congrArg Subtype.val h
  have hn : place n x ∈ copy (cell n) := mem_image_of_mem _ (embed_mem x)
  have hm : place m y ∈ copy (cell m) := mem_image_of_mem _ (embed_mem y)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact ((Set.disjoint_left.mp ((cell_ok m).2.2 n hlt)) hm (he ▸ hn)).elim
    · exact heq
    · exact ((Set.disjoint_left.mp ((cell_ok n).2.2 m hgt)) hn (he.symm ▸ hm)).elim
  subst m
  exact Prod.ext rfl (Subtype.ext ((place_strict n).injective he))

lemma loc_fiber_inj (x : J) : Function.Injective (fun n => loc n x) :=
  fun n m h => congrArg Prod.fst (loc_inj (a₁ := (n, x)) (a₂ := (m, x)) h)

lemma loc_dense (x : J) : J ⊆ closure (range (fun n => place n x)) := by
  intro y hy
  change y ∈ Icc (0 : ℝ) 1 at hy
  rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hy
  apply closure_minimal _ isClosed_closure hy
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a, ha, haz⟩ := exists_rat_btwn (max_lt hz.1 (by linarith : z - ε < z))
  obtain ⟨b, hzb, hb⟩ := exists_rat_btwn (lt_min hz.2 (by linarith : z < z + ε))
  have ha0 : (0 : ℝ) < (a : ℝ) := (le_max_left _ _).trans_lt ha
  have hab : (a : ℝ) < (b : ℝ) := haz.trans hzb
  have hb1 : (b : ℝ) < (1 : ℝ) := hb.trans_le (min_le_left _ _)
  let q : Window := ⟨(a, b), by exact_mod_cast ha0, by exact_mod_cast hab, by exact_mod_cast hb1⟩
  obtain ⟨n, hn⟩ := windows_surj q
  have hloc := place_window n x
  have hl : (a : ℝ) < place n x ∧ place n x < (b : ℝ) := by
    simpa [window, hn, q] using hloc
  refine ⟨place n x, mem_range_self n, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hl.2, hb.trans_le (min_le_right (1 : ℝ) (z + ε))]
  · linarith [hl.1, (le_max_right (0 : ℝ) (z - ε)).trans_lt ha]

end OMA.X_mo_323713

namespace OMA.X_mo_323713

open MeasureTheory Set Filter
open scoped Topology ENNReal

def used : Set J := range (fun p : ℕ × J => loc p.1 p.2)

noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ n

lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

lemma weight_summable : Summable weight :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

noncomputable def primary (t : J) (x : ℝ) : ℝ :=
  if h : x ∈ J then Function.extend (fun n => loc n ⟨x, h⟩) weight (fun _ => 0) t else 0

noncomputable def backup (t : J) (x : ℝ) : ℝ := by
  classical
  exact if t ∉ used ∧ embed t = x then 1 else 0

noncomputable def spikes (t : J) (x : ℝ) : ℝ :=
  primary t x + backup t x

lemma primary_at (n : ℕ) (x : J) : primary (loc n x) x = weight n := by
  simp only [primary, dif_pos x.property]
  exact (loc_fiber_inj x).extend_apply _ _ n

lemma primary_off (t : J) (x : J) (ht : t ∉ range (fun n => loc n x)) :
    primary t x = 0 := by
  simp only [primary, dif_pos x.property]
  exact Function.extend_apply' _ _ _ ht

lemma used_at (n : ℕ) (x : J) : loc n x ∈ used :=
  ⟨(n, x), rfl⟩

lemma spike_at (n : ℕ) (x : J) : spikes (loc n x) x = weight n := by
  simp [spikes, primary_at, backup, used_at]

lemma positive_spike (t : J) :
    ∃ x ∈ J, 0 < spikes t x ∧ ∀ y ∈ J, y ≠ x → spikes t y = 0 := by
  by_cases ht : t ∈ used
  · obtain ⟨⟨n, x⟩, rfl⟩ := ht
    refine ⟨x, x.property, spike_at n x ▸ weight_pos n, ?_⟩
    intro y hy hne
    have hnot : loc n x ∉ range (fun k => loc k ⟨y, hy⟩) := by
      rintro ⟨k, hk⟩
      exact hne (congrArg (fun p : ℕ × J => (p.2 : ℝ)) (loc_inj (a₁ := (k, ⟨y, hy⟩)) (a₂ := (n, x)) hk))
    have he := primary_off (loc n x) ⟨y, hy⟩ hnot
    simp [spikes, he, backup, used_at]
  · have h := cantorSet_subset_unitInterval (embed_mem (t : ℝ))
    have hp (x : ℝ) (hx : x ∈ J) : primary t x = 0 :=
      primary_off t ⟨x, hx⟩ (fun ⟨n, hn⟩ => ht ⟨(n, ⟨x, hx⟩), hn⟩)
    refine ⟨embed (t : ℝ), h, ?_, ?_⟩
    · simp [spikes, hp _ h, backup, ht]
    · intro y hy hne
      simp [spikes, hp _ hy, backup, hne.symm]

lemma spikes_summable (x : J) : Summable (fun t => spikes t x) := by
  apply Summable.add
  · apply ((loc_fiber_inj x).summable_iff (fun t ht => primary_off t x ht)).mp
    have he : ((fun t : J => primary t x) ∘ fun n => loc n x) = weight := by
      funext n
      exact primary_at n x
    exact he ▸ weight_summable
  · by_cases h : ∃ t : J, embed (t : ℝ) = x
    · obtain ⟨t, ht⟩ := h
      refine summable_of_ne_finset_zero (s := {t}) fun q hq => ?_
      have hne : embed (q : ℝ) ≠ x := by
        intro he
        exact hq (Finset.mem_singleton.mpr
          (Subtype.ext (embed_mono.injective (he.trans ht.symm))))
      simp [backup, hne]
    · have hz : (fun t : J => backup t x) = 0 := by
        funext t
        have hn : embed (t : ℝ) ≠ x := fun ht => h ⟨t, ht⟩
        simp [backup, hn]
      rw [hz]
      exact summable_zero

noncomputable def cut (r x : ℝ) : ℝ :=
  ∑' n, if place n x ≤ r then weight n else 0

lemma cut_antitone (r : ℝ) : Antitone (cut r) := by
  intro x y hxy
  have hs (z : ℝ) : Summable (fun n => if place n z ≤ r then weight n else 0) := by
    apply Summable.of_nonneg_of_le _ _ weight_summable
    · intro n
      split <;> simp [(weight_pos n).le]
    · intro n
      split <;> simp [(weight_pos n).le]
  unfold cut
  apply Summable.tsum_mono (hs y) (hs x)
  intro n
  by_cases hy : place n y ≤ r
  · have hx := ((place_strict n).monotone hxy).trans hy
    simp [hy, hx]
  · simp only [if_neg hy]
    split <;> simp [(weight_pos n).le]

lemma partial_eq (r : ℝ) (x : J) (hx : (x : ℝ) ∉ cantorSet) :
    (∑' t : J, if (t : ℝ) ≤ r then spikes t x else 0) = cut r x := by
  have hb (t : J) : backup t x = 0 := by
    have he : embed (t : ℝ) ≠ x := fun h => hx (h ▸ embed_mem t)
    simp [backup, he]
  have ho : Function.support (fun t : J => if (t : ℝ) ≤ r then spikes t x else 0) ⊆
      range (fun n => loc n x) := by
    intro t ht
    by_contra hn
    exact ht (by simp [spikes, primary_off t x hn, hb])
  rw [← (loc_fiber_inj x).tsum_eq ho]
  simp only [cut, spike_at]
  rfl

lemma ae_cont (r : ℝ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict J),
      ContinuousWithinAt (fun x => ∑' t : J, if (t : ℝ) ≤ r then spikes t x else 0) J x := by
  have ha : ∀ᵐ x ∂((volume : Measure ℝ).restrict J), x ∉ cantorSet :=
    ae_iff.mpr (by
      have he : {a : ℝ | ¬ a ∉ cantorSet} = cantorSet := by ext a; simp
      rw [he]
      exact le_antisymm ((Measure.le_iff'.mp (Measure.restrict_le_self (s := J))) cantorSet |>.trans_eq cantor_null) bot_le)
  have hb : ∀ᵐ x ∂((volume : Measure ℝ).restrict J), ContinuousAt (cut r) x := by
    apply ae_iff.mpr
    exact (cut_antitone r).countable_not_continuousAt.measure_zero _
  filter_upwards [ha, hb, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx hc hxJ
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hxJ
  have he : ∀ᶠ y in 𝓝[J] x, y ∉ cantorSet :=
    nhdsWithin_le_nhds (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
  filter_upwards [he, self_mem_nhdsWithin] with y hy hyJ
  exact partial_eq r ⟨y, hyJ⟩ hy

end OMA.X_mo_323713

open OMA.X_mo_323713 MeasureTheory Set Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323713.main) := by
  intro h
  have hd (x : ℝ) (hx : x ∈ J) :
      J ⊆ closure {r : ℝ | ∃ t : J, (t : ℝ) = r ∧ 0 < spikes t x} := by
    exact (loc_dense ⟨x, hx⟩).trans (closure_mono (by
      rintro _ ⟨n, rfl⟩
      refine ⟨loc n ⟨x, hx⟩, rfl, ?_⟩
      simpa only [spike_at n ⟨x, hx⟩] using weight_pos n))
  specialize h spikes positive_spike (fun x hx => spikes_summable ⟨x, hx⟩) hd
  let μ := (volume : Measure ℝ).restrict J
  have hn : μ ≠ 0 := by
    intro he
    have hv := congrArg (fun m : Measure ℝ => m univ) he
    simp [μ, Real.volume_Icc] at hv
  change ∀ᵐ r ∂μ, ∀ᵐ x ∂μ,
    ¬ ContinuousWithinAt (fun x => ∑' t : J, if (t : ℝ) ≤ r then spikes t x else 0) J x at h
  have hfalse : ∀ᵐ r ∂μ, False := h.mono fun r hr => by
    have hh : ∀ᵐ x ∂μ, False := (hr.and (ae_cont r)).mono fun _ hh => hh.1 hh.2
    exact hn (Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hh))
  exact hn (Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hfalse))
