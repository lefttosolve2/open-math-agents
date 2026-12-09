import OMAStatements.S_mo_191486
import Mathlib

-- Problem: limiting distribution of the random walk from irrational rotation
-- Statement: statements/mo-191486.lean (declaration OMA.S_mo_191486.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_191486

open Filter MeasureTheory Set Topology
open scoped BigOperators

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private lemma step_coe (x : ℝ) :
    step (x : UnitAddCircle) = if Int.fract x ≤ 1 / 2 then 1 else -1 := by
  classical
  have hball :
      (x : UnitAddCircle) ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4) ↔
        Int.fract x ≤ 1 / 2 := by
    change x ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹'
      Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4) ↔ _
    rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
    simp only [mem_iUnion, Metric.mem_closedBall, Real.dist_eq, zsmul_eq_mul, mul_one, abs_le]
    constructor
    · rintro ⟨m, hm₁, hm₂⟩
      have hfloor : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [Int.fract, hfloor]
      linarith
    · intro hx
      refine ⟨⌊x⌋, ?_, ?_⟩
      · have := Int.floor_le x
        linarith
      · rw [Int.fract] at hx
        linarith
  simp only [step, hball]

private lemma abs_step (z : UnitAddCircle) : |step z| = 1 := by
  unfold step
  split <;> norm_num

private lemma measurable_step : Measurable step := by
  classical
  unfold step
  exact measurable_const.ite Metric.isClosed_closedBall.measurableSet measurable_const

private lemma card_le_interval {s : Finset ℕ} {j : ℕ → ℤ} {l u : ℝ}
    (hlu : l ≤ u) (hmem : ∀ k ∈ s, l ≤ (j k : ℝ) ∧ (j k : ℝ) ≤ u)
    (hinj : Set.InjOn j ↑s) : (s.card : ℝ) ≤ u - l + 1 := by
  have hc : s.card ≤ (Finset.Icc ⌈l⌉ ⌊u⌋).card := by
    apply Finset.card_le_card_of_injOn j _ hinj
    intro k hk
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hmem k hk).1, Int.le_floor.mpr (hmem k hk).2⟩
  by_cases h : ⌈l⌉ ≤ ⌊u⌋ + 1
  · have hcard := Int.card_Icc_of_le _ _ h
    have hcard' : ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) = (⌊u⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
      exact_mod_cast hcard
    have hc' : (s.card : ℝ) ≤ ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) := by exact_mod_cast hc
    linarith [Int.floor_le u, Int.le_ceil l]
  · rw [Int.card_Icc, Int.toNat_of_nonpos (by omega)] at hc
    have : s.card = 0 := by omega
    simp [this]
    linarith

private lemma exists_good_rat (α : ℝ) (hα : Irrational α) (L : ℕ) :
    ∃ r : ℚ, L ≤ r.den ∧ |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
  classical
  let good := {r : ℚ | |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2}
  have hi : good.Infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  by_contra! h
  let encode (r : ℚ) : ℤ × ℕ := (r.num, r.den)
  let bound : ℝ := (|α| + 1) * (L : ℝ)
  have hf : (encode '' good).Finite := by
    refine ((Set.finite_Icc ⌈-bound⌉ ⌊bound⌋).prod (Set.finite_Iic L)).subset ?_
    rintro _ ⟨r, hr, rfl⟩
    have hsmall : r.den < L := by
      by_contra! hl
      exact (not_lt_of_ge (h r hl)) hr
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have h1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hdiff : |α - (r : ℝ)| < 1 := by
      exact (show |α - (r : ℝ)| < _ from hr).trans_le
        ((div_le_one (sq_pos_of_pos hden)).2 (by nlinarith))
    have habs : |(r : ℝ)| ≤ |α| + 1 := by
      calc
        |(r : ℝ)| = |(r : ℝ) - α + α| := by ring_nf
        _ ≤ |(r : ℝ) - α| + |α| := abs_add_le _ _
        _ ≤ |α| + 1 := by rw [abs_sub_comm]; linarith
    have hmul : (r : ℝ) * (r.den : ℝ) = r.num := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hden.ne']
    have hnum : |(r.num : ℝ)| ≤ bound := by
      rw [← hmul, abs_mul, abs_of_pos hden]
      exact mul_le_mul habs (by exact_mod_cast hsmall.le) hden.le (by positivity)
    exact ⟨⟨Int.ceil_le.mpr (abs_le.mp hnum).1, Int.le_floor.mpr (abs_le.mp hnum).2⟩,
      hsmall.le⟩
  apply hi
  apply hf.of_finite_image
  intro r _ r' _ heq
  obtain ⟨hn, hd⟩ := Prod.mk.inj heq
  rw [← Rat.num_div_den r, ← Rat.num_div_den r', hn, hd]

private lemma good_den_bound (α : ℝ) (z : UnitAddCircle) (r : ℚ)
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2) :
    |∑ k ∈ Finset.range r.den, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ 6 := by
  classical
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let q := r.den
  let y (k : ℕ) := Int.fract (x + (k : ℝ) * α)
  let j (k : ℕ) : ℤ := (k : ℤ) * r.num - (q : ℤ) * ⌊x + (k : ℝ) * α⌋
  have hq : (0 : ℝ) < q := by exact_mod_cast r.pos
  have hinj : Set.InjOn j (↑(Finset.range q) : Set ℕ) := by
    intro k hk l hl heq
    have hk' : k < q := Finset.mem_range.mp hk
    have hl' : l < q := Finset.mem_range.mp hl
    have hgcd : Int.gcd (q : ℤ) r.num = 1 := by
      simpa [Int.gcd_def, q] using r.reduced.symm
    have hdvd : (q : ℤ) ∣ (k - (l : ℤ)) * r.num := by
      refine ⟨⌊x + (k : ℝ) * α⌋ - ⌊x + (l : ℝ) * α⌋, ?_⟩
      dsimp [j] at heq
      linarith only [heq]
    have hdvd' := Int.dvd_of_dvd_mul_left_of_gcd_one hdvd hgcd
    have habs : ((k : ℤ) - (l : ℤ)).natAbs < q := by omega
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd' (by simpa using habs)
    omega
  have hclose (k : ℕ) (hk : k < q) :
      |(q : ℝ) * y k - (q * x + (j k : ℝ))| < 1 := by
    have hmul : (q : ℝ) * (r : ℝ) = r.num := by
      rw [Rat.cast_def, ← show q = r.den from rfl, mul_div_cancel₀ _ hq.ne']
    have hid : (q : ℝ) * y k - (q * x + (j k : ℝ)) =
        ((q : ℝ) * k) * (α - (r : ℝ)) := by
      simp only [y, j, Int.fract, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℝ) * hmul
    have hk' : (k : ℝ) < q := by exact_mod_cast hk
    have hqk : 0 ≤ (q : ℝ) * k := by positivity
    rw [hid, abs_mul, abs_of_nonneg hqk]
    calc
      _ ≤ (q : ℝ) ^ 2 * |α - (r : ℝ)| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk'.le hq.le) (abs_nonneg _)
      _ < 1 := by
        have hlt := (lt_div_iff₀ (sq_pos_of_pos hq)).mp hr
        simpa only [mul_comm] using hlt
  have hcount {s : Finset ℕ} {l u : ℝ} (hs : s ⊆ Finset.range q)
      (hlen : u - l = 1 / 2) (hy : ∀ k ∈ s, l ≤ y k ∧ y k ≤ u) :
      (s.card : ℝ) ≤ (q : ℝ) / 2 + 3 := by
    have hwidth : ((q : ℝ) * u - q * x + 1) - (q * l - q * x - 1) = q / 2 + 2 := by
      linear_combination (q : ℝ) * hlen
    have horder : (q : ℝ) * l - q * x - 1 ≤ q * u - q * x + 1 := by linarith
    have hc := card_le_interval horder (j := j) (s := s) ?_
      (hinj.mono (by exact hs))
    · linarith
    · intro k hk
      obtain ⟨hl, hu⟩ := hy k hk
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hclose k (Finset.mem_range.mp (hs hk)))
      have hleft := mul_le_mul_of_nonneg_left hl hq.le
      have hright := mul_le_mul_of_nonneg_left hu hq.le
      constructor <;> linarith
  let half (k : ℕ) : Prop := y k ≤ 1 / 2
  let : DecidablePred half := fun _ ↦ Classical.propDecidable _
  have hp := hcount (s := (Finset.range q).filter half)
    (l := 0) (u := 1 / 2) (Finset.filter_subset _ _) (by norm_num) (by
      intro k hk
      exact ⟨Int.fract_nonneg _, (Finset.mem_filter.mp hk).2⟩)
  have hn := hcount (s := (Finset.range q).filter fun k ↦ ¬half k)
    (l := 1 / 2) (u := 1) (Finset.filter_subset _ _) (by norm_num) (by
      intro k hk
      exact ⟨le_of_not_ge (Finset.mem_filter.mp hk).2, (Int.fract_lt_one _).le⟩)
  have htotal := Finset.card_filter_add_card_filter_not (s := Finset.range q) half
  rw [Finset.card_range] at htotal
  have htotal' : (((Finset.range q).filter half).card : ℝ) +
      (((Finset.range q).filter fun k ↦ ¬half k).card : ℝ) = q := by exact_mod_cast htotal
  have hsum :
      (∑ k ∈ Finset.range q, step ((x : UnitAddCircle) + (((k : ℝ) * α) : UnitAddCircle))) =
        (((Finset.range q).filter half).card : ℝ) -
          (((Finset.range q).filter fun k ↦ ¬half k).card : ℝ) := by
    simp only [← AddCircle.coe_add, step_coe]
    change (∑ k ∈ Finset.range q, if half k then (1 : ℝ) else -1) = _
    rw [Finset.sum_ite]
    simp [sub_eq_add_neg]
  change |∑ k ∈ Finset.range q, _| ≤ 6
  rw [hsum, abs_le]
  constructor <;> linarith

private noncomputable def ramp (s : ℝ) (k : ℕ) : ℝ :=
  max 0 (min 1 (s - (k : ℝ)))

private lemma ramp_zero {s : ℝ} {k : ℕ} (h : s ≤ k) : ramp s k = 0 := by
  unfold ramp
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

private lemma ramp_one {s : ℝ} {k : ℕ} (h : (k : ℝ) + 1 ≤ s) : ramp s k = 1 := by
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma ramp_mono {u v : ℝ} (huv : u ≤ v) (k : ℕ) : ramp u k ≤ ramp v k := by
  unfold ramp
  gcongr

private lemma sum_ramp_truncate (s : ℝ) (f : ℕ → ℝ) {m : ℕ} (hm : ⌊s⌋₊ + 1 ≤ m) :
    (∑ k ∈ Finset.range (⌊s⌋₊ + 1), ramp s k * f k) =
      ∑ k ∈ Finset.range m, ramp s k * f k := by
  apply Finset.sum_subset (Finset.range_mono hm)
  intro k _ hk
  have h : ⌊s⌋₊ + 1 ≤ k := by simpa using hk
  have hs : s ≤ (k : ℝ) := (Nat.lt_succ_floor s).le.trans (by exact_mod_cast h)
  rw [ramp_zero hs, zero_mul]

private lemma ordinate_truncate (α : ℝ) (z : UnitAddCircle) (s : ℝ) {m : ℕ}
    (hm : ⌊s⌋₊ + 1 ≤ m) :
    ordinate α z s = ∑ k ∈ Finset.range m, ramp s k * step (z + (((k : ℝ) * α) : UnitAddCircle)) :=
  sum_ramp_truncate s _ hm

private lemma sum_ramp {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : ⌊s⌋₊ + 1 ≤ m) :
    (∑ k ∈ Finset.range m, ramp s k) = s := by
  have htr := sum_ramp_truncate s (fun _ ↦ 1) hm
  simp only [mul_one] at htr
  rw [← htr, Finset.sum_range_succ]
  have hfloor := Nat.floor_le hs
  have hfull : (∑ k ∈ Finset.range ⌊s⌋₊, ramp s k) = (⌊s⌋₊ : ℝ) := by
    calc
      _ = ∑ _k ∈ Finset.range ⌊s⌋₊, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : (k : ℝ) + 1 ≤ (⌊s⌋₊ : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hk)
        exact ramp_one (hk'.trans hfloor)
      _ = _ := by simp
  rw [hfull]
  have hlast : ramp s ⌊s⌋₊ = s - (⌊s⌋₊ : ℝ) := by
    unfold ramp
    rw [min_eq_right (by linarith [Nat.lt_floor_add_one s]), max_eq_right (sub_nonneg.mpr hfloor)]
  rw [hlast]
  ring

private lemma abs_ordinate_sub_of_le (α : ℝ) (z : UnitAddCircle) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : |ordinate α z v - ordinate α z u| ≤ v - u := by
  let m := ⌊v⌋₊ + 1
  have hu' : ⌊u⌋₊ + 1 ≤ m := Nat.succ_le_succ (Nat.floor_mono huv)
  have hv' : ⌊v⌋₊ + 1 ≤ m := le_rfl
  let f (k : ℕ) := step (z + (((k : ℝ) * α) : UnitAddCircle))
  calc
    _ = |∑ k ∈ Finset.range m, (ramp v k - ramp u k) * f k| := by
      rw [ordinate_truncate α z v hv', ordinate_truncate α z u hu', ← Finset.sum_sub_distrib]
      simp only [sub_mul, f]
    _ ≤ ∑ k ∈ Finset.range m, |(ramp v k - ramp u k) * f k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range m, (ramp v k - ramp u k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ramp_mono huv k)), abs_step, mul_one]
    _ = v - u := by
      rw [Finset.sum_sub_distrib, sum_ramp (hu.trans huv) hv', sum_ramp hu hu']

private lemma abs_ordinate_sub (α : ℝ) (z : UnitAddCircle) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |ordinate α z v - ordinate α z u| ≤ |v - u| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_ordinate_sub_of_le α z hu huv
  · rw [abs_sub_comm (ordinate α z v), abs_sub_comm v, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact abs_ordinate_sub_of_le α z hv hvu

private lemma ordinate_nat (α : ℝ) (z : UnitAddCircle) (n : ℕ) :
    ordinate α z n = ∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle)) := by
  change (∑ k ∈ Finset.range (⌊(n : ℝ)⌋₊ + 1),
    ramp (n : ℝ) k * step (z + (((k : ℝ) * α) : UnitAddCircle))) = _
  rw [Nat.floor_natCast, Finset.sum_range_succ, ramp_zero le_rfl, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ramp_one (by exact_mod_cast (Finset.mem_range.mp hk)), one_mul]

private noncomputable def walkPath (α : ℝ) (a : ℕ → ℝ) (N : ℕ) (z : UnitAddCircle) : Path :=
  ⟨fun t ↦ ordinate α z ((N : ℝ) * (t : ℝ)) / a N, by
    have hL : LipschitzWith 1 (fun t : Ici (0 : ℝ) ↦ ordinate α z (t : ℝ)) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa [Subtype.dist_eq, Real.dist_eq] using abs_ordinate_sub α z v.property u.property
    let time (t : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
      ⟨(N : ℝ) * (t : ℝ), show 0 ≤ (N : ℝ) * (t : ℝ) from mul_nonneg (Nat.cast_nonneg _) t.property⟩
    have htime : Continuous time :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (hL.continuous.comp htime).div_const (a N)⟩

private noncomputable def rampPath (N k : ℕ) : Path :=
  ⟨fun t ↦ ramp ((N : ℝ) * (t : ℝ)) k, by
    unfold ramp
    fun_prop⟩

private noncomputable def truncPath (α : ℝ) (a : ℕ → ℝ) (N m : ℕ) (z : UnitAddCircle) : Path :=
  ∑ k ∈ Finset.range m,
    (step (z + (((k : ℝ) * α) : UnitAddCircle)) / a N) • rampPath N k

private lemma measurable_walkPath (α : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    Measurable (walkPath α a N) := by
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.isLocallyClosed.locallyCompactSpace
  let : SigmaCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.sigmaCompactSpace
  apply measurable_of_tendsto_metrizable (f := fun m ↦ truncPath α a N m)
  · intro m
    let coeff (z : UnitAddCircle) (k : ℕ) :=
      step (z + (((k : ℝ) * α) : UnitAddCircle)) / a N
    have hcoeff : Measurable coeff := measurable_pi_lambda _ fun k ↦ by
      have hc : Measurable (fun z : UnitAddCircle ↦ z + (((k : ℝ) * α) : UnitAddCircle)) :=
        measurable_id.add measurable_const
      exact (measurable_step.comp hc).div_const (a N)
    have hsum : Continuous (fun c : ℕ → ℝ ↦ ∑ k ∈ Finset.range m, c k • rampPath N k) := by
      apply continuous_finsetSum
      intro k _
      exact (continuous_apply k).smul continuous_const
    exact hsum.measurable.comp hcoeff
  · apply tendsto_pi_nhds.mpr
    intro z
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hbounded := (hK.image (continuous_const.mul continuous_subtype_val :
      Continuous (fun t : Ici (0 : ℝ) ↦ (N : ℝ) * (t : ℝ)))).bddAbove
    obtain ⟨b, hb⟩ := hbounded
    filter_upwards [eventually_ge_atTop (⌊b⌋₊ + 1)] with m hm t ht
    have hbound : (N : ℝ) * (t : ℝ) ≤ b := hb ⟨t, ht, rfl⟩
    have hm' := (Nat.succ_le_succ (Nat.floor_mono hbound)).trans hm
    have heq : walkPath α a N z t = truncPath α a N m z t := by
      change ordinate α z ((N : ℝ) * (t : ℝ)) / a N = _
      rw [ordinate_truncate α z _ hm', Finset.sum_div]
      simp only [truncPath, ContinuousMap.sum_apply, ContinuousMap.smul_apply, rampPath,
        ContinuousMap.coe_mk, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rwa [heq, dist_self]

private lemma eval_subsequence (α : ℝ) (hα : Irrational α) (a : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (haInf : Tendsto a atTop atTop) (t : Ici (0 : ℝ)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ z, Tendsto (fun j ↦ walkPath α a (N j) z t) atTop (𝓝 0) := by
  by_cases ht0 : (t : ℝ) = 0
  · refine ⟨id, tendsto_id, fun z ↦ ?_⟩
    have hz : ordinate α z 0 = 0 := by simp [ordinate]
    simp [walkPath, ht0, hz]
  have ht : (0 : ℝ) < t := lt_of_le_of_ne t.property (Ne.symm ht0)
  choose r hden hgood using exists_good_rat α hα
  let N (j : ℕ) := ⌊((r j).den : ℝ) / (t : ℝ)⌋₊
  have hN : Tendsto N atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    apply tendsto_atTop.2
    intro b
    have hq : Tendsto (fun j ↦ ((r j).den : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact tendsto_atTop_mono hden tendsto_id
    filter_upwards [tendsto_atTop.1 hq (b * t)] with j hj
    exact (le_div_iff₀ ht).mpr hj
  refine ⟨N, hN, fun z ↦ ?_⟩
  have hbound (j : ℕ) : |walkPath α a (N j) z t| ≤ (6 + (t : ℝ)) / a (N j) := by
    let q : ℝ := (r j).den
    have hfloor : ((N j : ℕ) : ℝ) ≤ q / (t : ℝ) :=
      Nat.floor_le (by positivity)
    have hceil : q / (t : ℝ) < (N j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hleft := (le_div_iff₀ ht).mp hfloor
    have hright := (div_lt_iff₀ ht).mp hceil
    have hdiff := abs_ordinate_sub_of_le α z
      (u := (N j : ℝ) * (t : ℝ)) (v := q) (by positivity) hleft
    have hdenbound : |ordinate α z q| ≤ 6 := by
      simpa [q, ordinate_nat] using good_den_bound α z (r j) (hgood j)
    change |ordinate α z ((N j : ℝ) * (t : ℝ)) / a (N j)| ≤ _
    rw [abs_div, abs_of_pos (ha (N j))]
    apply (div_le_div_iff_of_pos_right (ha (N j))).2
    calc
      _ ≤ |ordinate α z ((N j : ℝ) * (t : ℝ)) - ordinate α z q| + |ordinate α z q| :=
        by
          simpa only [sub_zero] using
            (abs_sub_le (ordinate α z ((N j : ℝ) * (t : ℝ))) (ordinate α z q) 0)
      _ ≤ 6 + (t : ℝ) := by
        rw [abs_sub_comm] at hdiff
        linarith
  have hlim : Tendsto (fun j ↦ (6 + (t : ℝ)) / a (N j)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (haInf.comp hN)).const_mul (6 + (t : ℝ))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound hlim

private lemma law_eval_dirac (α : ℝ) (hα : Irrational α) (a : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (haInf : Tendsto a atTop atTop) (μ : ProbabilityMeasure Path)
    (hweak : Tendsto
      (fun N ↦ ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure UnitAddCircle)
        (measurable_walkPath α a N).aemeasurable)
      atTop (𝓝 μ)) (t : Ici (0 : ℝ)) :
    ∀ᵐ f ∂(μ : Measure Path), f t = 0 := by
  obtain ⟨N, hN, hz⟩ := eval_subsequence α hα a ha haInf t
  let E (f : Path) := f t
  have hE : Continuous E := continuous_eval_const t
  let v : Measure UnitAddCircle := volume
  let Y (j : ℕ) (z : UnitAddCircle) := E (walkPath α a (N j) z)
  have hY (j : ℕ) : Measurable (Y j) := hE.measurable.comp (measurable_walkPath α a _)
  have hconst : AEMeasurable (fun _ : UnitAddCircle ↦ (0 : ℝ)) v := aemeasurable_const
  have hν := (tendstoInDistribution_of_ae_tendsto
    (fun j ↦ (hY j).aemeasurable) hconst (Filter.Eventually.of_forall hz)).tendsto
  have hμ := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hE).comp hN
  have hlaw : Tendsto
      (fun j ↦ ProbabilityMeasure.map (⟨v, inferInstance⟩ : ProbabilityMeasure UnitAddCircle)
        (hY j).aemeasurable) atTop (𝓝 (ProbabilityMeasure.map μ hE.measurable.aemeasurable)) := by
    refine hμ.congr (fun j ↦ ?_)
    apply Subtype.ext
    exact Measure.map_map hE.measurable (measurable_walkPath α a (N j))
  have heq := tendsto_nhds_unique hlaw hν
  have hmap : Measure.map E (μ : Measure Path) = Measure.dirac (0 : ℝ) := by
    have hc := congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) heq
    change Measure.map E (μ : Measure Path) = v.map (fun _ ↦ (0 : ℝ)) at hc
    simpa [Measure.map_const] using hc
  exact (⟨hE.measurable.aemeasurable, hmap⟩ :
    ProbabilityTheory.HasLaw E (Measure.dirac (0 : ℝ)) (μ : Measure Path)).ae_eq_of_dirac

private lemma dirac_of_zero_evals (μ : ProbabilityMeasure Path)
    (h : ∀ t : Ici (0 : ℝ), ∀ᵐ f ∂(μ : Measure Path), f t = 0) :
    (μ : Measure Path) = Measure.dirac (0 : Path) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Ici (0 : ℝ))
  have : Countable D := hDc.to_subtype
  have hDae : ∀ᵐ f ∂(μ : Measure Path), ∀ t : D, f t = 0 :=
    ae_all_iff.mpr (fun t ↦ h t)
  have hzero : (id : Path → Path) =ᵐ[(μ : Measure Path)] (fun _ ↦ (0 : Path)) := by
    filter_upwards [hDae] with f hf
    apply ContinuousMap.ext
    have heq : Set.EqOn (f : Ici (0 : ℝ) → ℝ) (fun _ ↦ 0) D := fun t ht ↦ hf ⟨t, ht⟩
    intro t
    exact heq.closure f.continuous continuous_const (hD t)
  have hlaw : ProbabilityTheory.HasLaw (id : Path → Path) (Measure.dirac (0 : Path))
      (μ : Measure Path) := ProbabilityTheory.hasLaw_dirac_of_ae_eq hzero
  simpa using hlaw.map_eq

end OMA.S_mo_191486

theorem OMA.solution : type_of% @OMA.S_mo_191486.main := by
  intro α hα a ha haInf
  refine ⟨OMA.S_mo_191486.walkPath α a, OMA.S_mo_191486.measurable_walkPath α a, ?_, ?_⟩
  · intro N z t
    rfl
  · intro μ hμ
    exact OMA.S_mo_191486.dirac_of_zero_evals μ (OMA.S_mo_191486.law_eval_dirac α hα a ha haInf μ hμ)
