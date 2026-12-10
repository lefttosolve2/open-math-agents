/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit e05df055184a3a422706e860f3541add8753c8f2).
Proof from @marcusbuffett (PR #115772, commit 0fd0fc41675116c46ff6d3e4002d290d84fcbe2f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/0fd0fc41675116c46ff6d3e4002d290d84fcbe2f/proofs/arxiv-2410.14962.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2410_14962

/-!
Use the positive quadrant and three translates of the same truncated quadrant.
Their omitted triangles have equal positive area. A continuous degree-zero
angular weight equals 1 on the two outside triangles and 2 on the middle one.
-/

open Set MeasureTheory
open scoped Pointwise ENNReal Topology
open OMA.S_arxiv_2410_14962

namespace OMA.S_arxiv_2410_14962

private abbrev Plane := Vec 2
private def Q : Set Plane := {x | ∀ i, 0 ≤ x i}
private def total (x : Plane) : ℝ := x 0 + x 1
private def cut (z : Plane) : Set Plane := {x | (∀ i, z i ≤ x i) ∧ total z + 1 ≤ total x}
private def gap : Set Plane := {x | x ∈ Q ∧ total x < 1}

private theorem total_cont : Continuous total := by unfold total; fun_prop
private theorem total_add (x y : Plane) : total (x + y) = total x + total y := by
  simp [total, Pi.add_apply]
  ring
private theorem total_smul (a : ℝ) (x : Plane) : total (a • x) = a * total x := by
  simp [total, Pi.smul_apply]
  ring
private theorem total_nonneg {x : Plane} (h : x ∈ Q) : 0 ≤ total x :=
  add_nonneg (h 0) (h 1)

private theorem coord_cont (i : Fin 2) : Continuous (fun x : Plane => x i) :=
  continuous_apply i

private theorem q_isCone : PointedCone Q := by
  have hopen : IsOpen {x : Plane | ∀ i, 0 < x i} := by
    rw [show {x : Plane | ∀ i, 0 < x i} = ⋂ i : Fin 2, {x : Plane | 0 < x i} by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (coord_cont i)
  refine ⟨?_, ⟨fun _ => 1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [show Q = ⋂ i : Fin 2, {x : Plane | 0 ≤ x i} by ext; simp [Q]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont i)
  · refine interior_maximal (t := {x : Plane | ∀ i, 0 < x i}) ?_ hopen ?_
    · intro x hx i
      exact (hx i).le
    · intro i
      norm_num
  · intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · intro i
    rfl
  · intro x hx t ht i
    exact mul_nonneg ht (hx i)
  · intro x hx hn
    ext i
    have hi := hn i
    change 0 ≤ -(x i) at hi
    exact le_antisymm (neg_nonneg.mp hi) (hx i)

private theorem cut_closed (z : Plane) : IsClosed (cut z) := by
  rw [show cut z = ((⋂ i : Fin 2, {x : Plane | z i ≤ x i}) ∩ {x | total z + 1 ≤ total x}) by
    ext; simp [cut]]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (coord_cont i)).inter
    (isClosed_le continuous_const total_cont)

private theorem cut_convex (z : Plane) : Convex ℝ (cut z) := by
  rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change z i ≤ a * x i + b * y i
    calc
      z i = a * z i + b * z i := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
  · rw [total_add, total_smul, total_smul]
    calc
      total z + 1 = a * (total z + 1) + b * (total z + 1) := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxt ha) (mul_le_mul_of_nonneg_left hyt hb)

private theorem axis_mem (z : Plane) : z + ![1, 0] ∈ cut z ∧ z + ![0, 1] ∈ cut z := by
  constructor
  all_goals
    constructor
    · intro i
      fin_cases i <;> simp
    · simp [total]; linarith

private theorem cut_pseudo {z : Plane} (hz : z ∈ Q) : PseudoCone Q (cut z) := by
  refine ⟨⟨_, (axis_mem z).1⟩, cut_closed z, cut_convex z, ?_, ?_, ?_, ?_⟩
  · intro h
    have hsum := total_nonneg hz
    have ht := h.2
    change total z + 1 ≤ total 0 at ht
    have hz0 : total (0 : Plane) = 0 := by simp [total]
    rw [hz0] at ht
    linarith
  · intro x hx i
    exact (hz i).trans (hx.1 i)
  · intro x hx t ht
    refine ⟨fun i => ?_, ?_⟩
    · change z i ≤ t * x i
      exact (hx.1 i).trans (le_mul_of_one_le_left ((hz i).trans (hx.1 i)) ht)
    · rw [total_smul]
      exact hx.2.trans (le_mul_of_one_le_left (total_nonneg (fun i => (hz i).trans (hx.1 i))) ht)
  · ext v
    constructor
    · intro hv x hx
      refine ⟨fun i => ?_, ?_⟩
      · change z i ≤ v i + x i
        linarith [hv i, hx.1 i]
      · rw [total_add]
        linarith [total_nonneg hv, hx.2]
    · intro hv i
      have h1 := (hv _ (axis_mem z).1).1 1
      have h0 := (hv _ (axis_mem z).2).1 0
      change z 1 ≤ v 1 + (z 1 + 0) at h1
      change z 0 ≤ v 0 + (z 0 + 0) at h0
      fin_cases i
      · change 0 ≤ v 0
        linarith
      · change 0 ≤ v 1
        linarith

private theorem dot_two (x y : Plane) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem polar_Q : polar Q = {v : Plane | v 0 ≤ 0 ∧ v 1 ≤ 0} := by
  ext v
  constructor
  · intro hv
    have h0 : ![(1 : ℝ), 0] ∈ Q := by intro i; fin_cases i <;> norm_num
    have h1 : ![(0 : ℝ), 1] ∈ Q := by intro i; fin_cases i <;> norm_num
    constructor
    · have h : ![1, 0] ⬝ᵥ v ≤ 0 := hv _ h0
      rw [dot_two] at h
      change 1 * v 0 + 0 * v 1 ≤ 0 at h
      simpa using h
    · have h : ![0, 1] ⬝ᵥ v ≤ 0 := hv _ h1
      rw [dot_two] at h
      change 0 * v 0 + 1 * v 1 ≤ 0 at h
      simpa using h
  · rintro ⟨ha, hb⟩ x hx
    rw [dot_two]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hx 0) ha)
      (mul_nonpos_of_nonneg_of_nonpos (hx 1) hb)

private theorem cut_starts {z : Plane} (hz : z ∈ Q) : StartsAt Q (cut z) z := by
  refine ⟨hz, fun v hv => IsGreatest.isLUB ?_⟩
  have hclosed : IsClosed (polar Q) := by
    rw [polar_Q]
    exact (isClosed_le (coord_cont 0) continuous_const).inter
      (isClosed_le (coord_cont 1) continuous_const)
  have hvQ := frontier_subset_closure hv
  rw [hclosed.closure_eq, polar_Q] at hvQ
  have hzero : v 0 = 0 ∨ v 1 = 0 := by
    by_contra! hh
    have ha : v 0 < 0 := lt_of_le_of_ne hvQ.1 hh.1
    have hb : v 1 < 0 := lt_of_le_of_ne hvQ.2 hh.2
    have hint : v ∈ interior (polar Q) := by
      apply interior_maximal (t := {v : Plane | v 0 < 0 ∧ v 1 < 0})
      · intro w hw
        rw [polar_Q]
        exact ⟨hw.1.le, hw.2.le⟩
      · exact (isOpen_lt (coord_cont 0) continuous_const).inter
          (isOpen_lt (coord_cont 1) continuous_const)
      · exact ⟨ha, hb⟩
    exact hv.2 hint
  constructor
  · rcases hzero with hh | hh
    · refine ⟨z + ![1, 0], (axis_mem z).1, ?_⟩
      change (z + ![1, 0]) ⬝ᵥ v = z ⬝ᵥ v
      rw [dot_two, dot_two]
      change (z 0 + 1) * v 0 + (z 1 + 0) * v 1 = _
      simp [hh]
    · refine ⟨z + ![0, 1], (axis_mem z).2, ?_⟩
      change (z + ![0, 1]) ⬝ᵥ v = z ⬝ᵥ v
      rw [dot_two, dot_two]
      change (z 0 + 0) * v 0 + (z 1 + 1) * v 1 = _
      simp [hh]
  · rintro _ ⟨x, hx, rfl⟩
    change x ⬝ᵥ v ≤ z ⬝ᵥ v
    rw [dot_two, dot_two]
    exact add_le_add (mul_le_mul_of_nonpos_right (hx.1 0) hvQ.1)
      (mul_le_mul_of_nonpos_right (hx.1 1) hvQ.2)

private noncomputable def weight (x : Plane) : ℝ :=
  1 + min 1 (max 0 (2 - 4 * |(x 0 - x 1) / total x|))

private theorem weight_valid : Weight Q 0 weight := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : ∀ x ∈ Q \ {0}, total x ≠ 0 := by
      rintro x ⟨hx, hne⟩ he
      apply hne
      ext i
      have h0 := hx 0
      have h1 := hx 1
      change x 0 + x 1 = 0 at he
      fin_cases i <;> simp <;> linarith
    have hr : ContinuousOn (fun x : Plane => (x 0 - x 1) / total x) (Q \ {0}) :=
      ((coord_cont 0).sub (coord_cont 1)).continuousOn.div total_cont.continuousOn hpos
    unfold weight
    fun_prop
  · intro x _
    dsimp [weight]
    have h : 0 ≤ min 1 (max 0 (2 - 4 * |(x 0 - x 1) / total x|)) := by positivity
    linarith
  · intro x _ t ht
    simp only [weight, total_smul, Pi.smul_apply, smul_eq_mul, neg_zero, Real.rpow_zero, one_mul]
    rw [← mul_sub, mul_div_mul_left _ _ ht.ne']

private theorem cut_mix (z w : Plane) (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    l • cut z + (1 - l) • cut w = cut (l • z + (1 - l) • w) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_add.mp hx with ⟨a, haMem, b, hbMem, rfl⟩
    rcases Set.mem_smul_set.mp haMem with ⟨a, ha, rfl⟩
    rcases Set.mem_smul_set.mp hbMem with ⟨b, hb, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · change l * z i + (1 - l) * w i ≤ l * a i + (1 - l) * b i
      exact add_le_add (mul_le_mul_of_nonneg_left (ha.1 i) hl)
        (mul_le_mul_of_nonneg_left (hb.1 i) (sub_nonneg.mpr hu))
    · rw [total_add, total_add, total_smul, total_smul, total_smul, total_smul]
      nlinarith [mul_nonneg hl (sub_nonneg.mpr ha.2),
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb.2)]
  · rintro ⟨hx, hxt⟩
    let d := x - (l • z + (1 - l) • w)
    have hd : ∀ i, 0 ≤ d i := by intro i; exact sub_nonneg.mpr (hx i)
    have hxd : l • z + (1 - l) • w + d = x := by dsimp [d]; abel
    have hs : 1 ≤ total d := by
      have ht := hxt
      rw [show total x = total (l • z + (1 - l) • w) + total d by rw [← total_add, hxd]] at ht
      linarith
    have hcut (a : Plane) : a + d ∈ cut a := by
      refine ⟨fun i => ?_, ?_⟩
      · change a i ≤ a i + d i
        linarith [hd i]
      · rw [total_add]
        linarith
    refine Set.mem_add.mpr ⟨l • (z + d), Set.smul_mem_smul_set (hcut z),
      (1 - l) • (w + d), Set.smul_mem_smul_set (hcut w), ?_⟩
    rw [smul_add, smul_add, ← hxd]
    have h : l • d + (1 - l) • d = d := by rw [← add_smul]; simp
    calc
      _ = l • z + (1 - l) • w + (l • d + (1 - l) • d) := by ac_rfl
      _ = _ := by rw [h]

private theorem gap_translate (z : Plane) :
    (fun y => z + y) '' Q \ cut z = (fun y => z + y) '' gap := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hn⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    by_contra! h
    apply hn
    refine ⟨fun i => le_add_of_nonneg_right (hu i), ?_⟩
    rw [total_add]
    linarith
  · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, fun hc => ?_⟩
    have h := hc.2
    rw [total_add] at h
    linarith

private theorem gap_measurable : MeasurableSet gap := by
  exact (q_isCone.1.measurableSet).inter (isOpen_lt total_cont continuous_const).measurableSet

private theorem gap_volume_pos : 0 < volume gap := by
  have hsub : Icc (0 : Plane) (fun _ => 1 / 4) ⊆ gap := by
    rintro x ⟨hx, hy⟩
    exact ⟨hx, by
      have h0 := hy 0
      have h1 := hy 1
      change x 0 ≤ 1 / 4 at h0
      change x 1 ≤ 1 / 4 at h1
      change x 0 + x 1 < 1
      linarith⟩
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero]
  rw [Fin.prod_univ_two]
  norm_num

private theorem gap_volume_finite : volume gap < ⊤ := by
  have hsub : gap ⊆ Icc (0 : Plane) (fun _ => 1) := by
    rintro x ⟨hx, ht⟩
    refine ⟨hx, fun i => ?_⟩
    have ha := hx 0
    have hb := hx 1
    change x 0 + x 1 < 1 at ht
    fin_cases i <;> simp <;> linarith
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [Real.volume_Icc_pi]
  simp

private theorem covolume_eq (z : Plane) (c : ℝ)
    (h : ∀ d ∈ gap, weight (z + d) = c) :
    covolume Q (cut z) z weight = ENNReal.ofReal c * volume gap := by
  rw [covolume, gap_translate]
  have hmp := measurePreserving_add_left (volume : Measure Plane) z
  let e := MeasurableEquiv.addLeft z
  have he : MeasurableSet ((fun y => z + y) '' gap) := e.measurableSet_image.mpr gap_measurable
  calc
    _ = ∫⁻ _ in (fun y => z + y) '' gap, ENNReal.ofReal c := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem he] with x hx
      obtain ⟨d, hd, rfl⟩ := hx
      rw [h d hd]
    _ = ENNReal.ofReal c * volume gap := by
      rw [setLIntegral_const]
      have hv := (hmp.measure_preimage he.nullMeasurableSet).symm
      change volume ((e : Plane → Plane) '' gap) = volume (e ⁻¹' ((e : Plane → Plane) '' gap)) at hv
      rw [Set.preimage_image_eq _ e.injective] at hv
      change volume ((fun y : Plane => z + y) '' gap) = volume gap at hv
      rw [hv]

private theorem outside_weight (x : Plane) (hp : 0 < total x)
    (h : total x / 2 ≤ |x 0 - x 1|) : weight x = 1 := by
  have hr : 1 / 2 ≤ |(x 0 - x 1) / total x| := by
    rw [abs_div, abs_of_pos hp, le_div_iff₀ hp]
    linarith
  unfold weight
  rw [max_eq_left (by linarith : 2 - 4 * |(x 0 - x 1) / total x| ≤ 0)]
  norm_num

private theorem middle_weight (x : Plane) (hp : 0 < total x)
    (h : |x 0 - x 1| ≤ total x / 4) : weight x = 2 := by
  have hr : |(x 0 - x 1) / total x| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  unfold weight
  rw [min_eq_left (le_trans (by linarith : 1 ≤ 2 - 4 * |(x 0 - x 1) / total x|) (le_max_right _ _))]
  norm_num

private theorem triangle_weights (d : Plane) (hd : d ∈ gap) :
    weight (![(4 : ℝ), 0] + d) = 1 ∧ weight (![(0 : ℝ), 4] + d) = 1 ∧
      weight (![(2 : ℝ), 2] + d) = 2 := by
  obtain ⟨hd, ht⟩ := hd
  have h0 := hd 0
  have h1 := hd 1
  change d 0 + d 1 < 1 at ht
  refine ⟨outside_weight _ ?_ ?_, outside_weight _ ?_ ?_, middle_weight _ ?_ ?_⟩
  all_goals simp [total] at *
  · linarith
  · linarith [le_abs_self (4 + d 0 - d 1)]
  · linarith
  · linarith [neg_le_abs (d 0 - (4 + d 1))]
  · linarith
  · rw [abs_le]
    constructor <;> linarith

private theorem mix_start :
    (1 / 2 : ℝ) • (![(4 : ℝ), 0] : Plane) +
      (1 - 1 / 2 : ℝ) • (![(0 : ℝ), 4] : Plane) = ![(2 : ℝ), 2] := by
  ext i
  fin_cases i <;> norm_num [Pi.smul_apply, Pi.add_apply]

end OMA.S_arxiv_2410_14962

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_14962.main) := by
  intro h
  let z : Plane := ![4, 0]
  let w : Plane := ![0, 4]
  have hz : z ∈ Q := by intro i; fin_cases i <;> norm_num [z]
  have hw : w ∈ Q := by intro i; fin_cases i <;> norm_num [w]
  have hzn : z ≠ 0 := by intro he; have := congrFun he 0; norm_num [z] at this
  have hwn : w ≠ 0 := by intro he; have := congrFun he 1; norm_num [w] at this
  have hh := h 2 Q (cut z) (cut w) z w weight 0 (1 / 2) q_isCone (cut_pseudo hz)
    (cut_pseudo hw) (cut_starts hz) (cut_starts hw) hzn hwn (by norm_num) (by norm_num)
    weight_valid (by norm_num) (by norm_num)
  dsimp only at hh
  rw [cut_mix z w _ (by norm_num) (by norm_num), show _ = ![(2 : ℝ), 2] from mix_start,
    covolume_eq z 1 (fun d hd => (triangle_weights d hd).1),
    covolume_eq w 1 (fun d hd => (triangle_weights d hd).2.1),
    covolume_eq ![2, 2] 2 (fun d hd => (triangle_weights d hd).2.2)] at hh
  norm_num at hh
  have hh' : (2 * volume gap) ^ (1 / 2 : ℝ) ≤ (volume gap) ^ (1 / 2 : ℝ) := by
    convert hh using 1
    rw [show ENNReal.ofReal (1 / 2) = 1 / 2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num]
    have half (a : ℝ≥0∞) : (1 / 2 : ℝ≥0∞) * a = a / 2 := by
      rw [mul_comm]; simp [div_eq_mul_inv]
    rw [half, ENNReal.add_halves]
  have hlt : volume gap < 2 * volume gap := by
    simpa using ENNReal.mul_lt_mul_left gap_volume_pos.ne' gap_volume_finite.ne
      (by norm_num : (1 : ℝ≥0∞) < 2)
  exact (not_lt_of_ge hh') (ENNReal.rpow_lt_rpow hlt (by norm_num))
