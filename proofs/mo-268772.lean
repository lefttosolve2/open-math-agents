import OMAStatements.S_mo_268772

open Set Topology Filter
open scoped unitInterval

namespace OMA.S_mo_268772

private def Wedge := {v : ℕ → ℝ // ∃ i : ℕ, ∀ j ≠ i, v j = 0}

private def arm (i : ℕ) (r : ℝ) : Wedge :=
  ⟨fun j => if j = i then r else 0, i, fun _j hj => if_neg hj⟩

private def origin : Wedge := arm 0 0

private theorem arm_zero (i : ℕ) : arm i 0 = origin := by
  apply Subtype.ext
  funext j
  simp [arm, origin]

private local instance wedgeTopology : TopologicalSpace Wedge :=
  ⨆ i : ℕ, TopologicalSpace.coinduced (arm i) inferInstance

private theorem open_wedge_iff (U : Set Wedge) :
    IsOpen U ↔ ∀ i, IsOpen (arm i ⁻¹' U) := by
  change IsOpen[⨆ i : ℕ, TopologicalSpace.coinduced (arm i) inferInstance] U ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

private theorem continuous_arm (i : ℕ) : Continuous (arm i) :=
  continuous_def.mpr fun U hU => (open_wedge_iff U).mp hU i

private def coordinate (j : ℕ) (v : Wedge) : ℝ := v.val j

private theorem continuous_coordinate (j : ℕ) : Continuous (coordinate j) := by
  refine continuous_def.mpr fun U hU => (open_wedge_iff _).mpr fun i => ?_
  change IsOpen ((fun r : ℝ => if j = i then r else 0) ⁻¹' U)
  by_cases h : j = i
  · simpa [h] using hU
  · simp only [h, if_false]
    exact hU.preimage continuous_const

private local instance wedgeHausdorff : T2Space Wedge :=
  T2Space.of_injective_continuous (f := fun v : Wedge => v.val) Subtype.val_injective
    (continuous_pi fun j => continuous_coordinate j)

private def stage (n : ℕ) : Set Wedge := {v | ∀ j > n, coordinate j v = 0}

private theorem stage_mono : Monotone stage :=
  fun _ _ h _ hx j hj => hx j (h.trans_lt hj)

private theorem stage_covers : (⋃ n, stage n) = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨i, hi⟩ := v.property
  exact mem_iUnion.mpr ⟨i, fun j hj => hi j (ne_of_gt hj)⟩

private theorem arm_mem_stage (i n : ℕ) (r : ℝ) (h : i ≤ n) : arm i r ∈ stage n :=
  fun _j hj => if_neg (ne_of_gt (h.trans_lt hj))

private theorem origin_mem_stage (n : ℕ) : origin ∈ stage n :=
  arm_mem_stage 0 n 0 (Nat.zero_le n)

private theorem open_iff_stages (U : Set Wedge) :
    IsOpen U ↔ ∀ n, IsOpen (((↑) : stage n → Wedge) ⁻¹' U) := by
  refine ⟨fun h _ => h.preimage continuous_subtype_val, fun h => (open_wedge_iff U).mpr fun i => ?_⟩
  exact (h i).preimage ((continuous_arm i).subtype_mk (fun r => arm_mem_stage i i r le_rfl))

private abbrev Loops := Path origin origin

private noncomputable def height (n : ℕ) : ℝ := 1 / (n + 1)

private theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

private noncomputable def lateTime : I := ⟨3 / 4, by constructor <;> norm_num⟩

private def condition (n : ℕ) : Set Loops :=
  {p | ∃ t : I, coordinate 0 (p t) = height n ∧
    coordinate (n + 1) (p lateTime) = t.val}

private theorem condition_closed (n : ℕ) : IsClosed (condition n) := by
  let S : Set (Loops × I) := {pt | coordinate 0 (pt.1 pt.2) = height n ∧
    coordinate (n + 1) (pt.1 lateTime) = pt.2.val}
  have hS : IsClosed S := by
    exact (isClosed_eq ((continuous_coordinate 0).comp continuous_eval) continuous_const).inter
      (isClosed_eq ((continuous_coordinate (n + 1)).comp
        ((continuous_eval_const lateTime).comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace S hS using 1
  ext p
  simp [S, condition]

private def badLoops : Set Loops := ⋃ n, condition n

private theorem extend_continuous (k : ℕ) : Continuous (extendLoop (origin_mem_stage k)) := by
  apply Path.continuous_uncurry_iff.mp
  exact continuous_subtype_val.comp continuous_eval

private theorem badLoops_closed_on_stage (k : ℕ) :
    IsClosed (extendLoop (origin_mem_stage k) ⁻¹' badLoops) := by
  have eq : extendLoop (origin_mem_stage k) ⁻¹' badLoops =
      ⋃ n : Fin k, extendLoop (origin_mem_stage k) ⁻¹' condition n.val := by
    ext p
    simp only [mem_preimage, badLoops, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨⟨n, ?_⟩, hn⟩
      by_contra hnk
      obtain ⟨t, ht, hs⟩ := hn
      have hz := (p lateTime).property (n + 1) (by omega)
      have ht0 : t = 0 := Subtype.ext (hs.symm.trans hz)
      subst t
      have hOrigin : coordinate 0 origin = 0 := rfl
      rw [Path.source, hOrigin] at ht
      exact (height_pos n).ne ht
    · rintro ⟨n, hn⟩
      exact ⟨n.val, hn⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun n => (condition_closed n.val).preimage (extend_continuous k)

private theorem refl_not_bad : Path.refl origin ∉ badLoops := by
  intro h
  obtain ⟨n, t, ht, _⟩ := mem_iUnion.mp h
  have hz : coordinate 0 ((Path.refl origin) t) = 0 := rfl
  exact (height_pos n).ne (hz.symm.trans ht)

-- A triangular excursion in one arm, reaching r at time a.
private noncomputable def tent (a : ℝ) (t : I) : ℝ := min (t.val / a) ((1 - t.val) / (1 - a))

private theorem tent_continuous (a : ℝ) : Continuous (tent a) :=
  (continuous_subtype_val.div_const a).min
    ((continuous_const.sub continuous_subtype_val).div_const (1 - a))

private theorem tent_nonneg {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : I) :
    0 ≤ tent a t :=
  le_min (div_nonneg t.property.1 ha.le)
    (div_nonneg (sub_nonneg.mpr t.property.2) (by linarith))

private theorem tent_le_one {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : I) :
    tent a t ≤ 1 := by
  by_cases ht : t.val ≤ a
  · exact (min_le_left _ _).trans ((div_le_one ha).mpr ht)
  · exact (min_le_right _ _).trans ((div_le_one (by linarith : 0 < 1 - a)).mpr (by linarith))

private theorem tent_peak {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : I) (ht : t.val = a) :
    tent a t = 1 := by
  simp [tent, ht, ha.ne', (show (1 - a) ≠ 0 by linarith)]

private noncomputable def excursion (i : ℕ) (r a : ℝ) (ha : 0 < a) (ha' : a < 1) : Loops where
  toFun t := arm i (r * tent a t)
  continuous_toFun := (continuous_arm i).comp (continuous_const.mul (tent_continuous a))
  source' := by
    change arm i (r * min (0 / a) ((1 - 0) / (1 - a))) = origin
    rw [zero_div, min_eq_left (by positivity), mul_zero, arm_zero]
  target' := by
    change arm i (r * min (1 / a) ((1 - 1) / (1 - a))) = origin
    rw [sub_self, zero_div, min_eq_right (by positivity), mul_zero, arm_zero]

private theorem excursion_range {U : Set Wedge} (i : ℕ) {r a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hr : 0 ≤ r) (h : ∀ s ∈ Icc 0 r, arm i s ∈ U) :
    range (excursion i r a ha ha') ⊆ U := by
  rintro _ ⟨t, rfl⟩
  exact h _ ⟨mul_nonneg hr (tent_nonneg ha ha' t),
    mul_le_of_le_one_right hr (tent_le_one ha ha' t)⟩

private theorem arm_interval_in_open {U : Set Wedge} (hU : IsOpen U) (h0 : origin ∈ U)
    (i : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 r, arm i s ∈ U := by
  have hz : (0 : ℝ) ∈ arm i ⁻¹' U := by simpa only [mem_preimage, arm_zero] using h0
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hU.preimage (continuous_arm i)) 0 hz
  refine ⟨ε / 2, by positivity, fun s hs => hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  linarith [hs.2]

private theorem exists_bad_in_open {U : Set Wedge} (hU : IsOpen U) (h0 : origin ∈ U) :
    ∃ p ∈ badLoops, range p ⊆ U := by
  obtain ⟨r, hr, hArm0⟩ := arm_interval_in_open hU h0 0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨s, hs, hArm⟩ := arm_interval_in_open hU h0 (n + 1)
  let time : ℝ := min (s / 2) (1 / 4)
  have ht : 0 < time := lt_min (by positivity) (by norm_num)
  have htHalf : time < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have htS : time ≤ s := (min_le_left _ _).trans (by linarith)
  let t : I := ⟨time, ht.le, by linarith⟩
  have hLeft : 0 < 2 * time := by positivity
  have hRight : 2 * time < 1 := by linarith
  let p := excursion 0 (height n) (2 * time) hLeft hRight
  let q := excursion (n + 1) time (1 / 2) (by norm_num) (by norm_num)
  refine ⟨p.trans q, mem_iUnion.mpr ⟨n, t, ?_, ?_⟩, ?_⟩
  · rw [Path.trans_apply, dif_pos (show (t : ℝ) ≤ 1 / 2 from htHalf.le)]
    change (if 0 = 0 then height n * tent (2 * time) _ else 0) = height n
    rw [if_pos rfl, tent_peak hLeft hRight _ rfl, mul_one]
  · rw [Path.trans_apply, dif_neg (show ¬ (lateTime : ℝ) ≤ 1 / 2 by
      change ¬ (3 / 4 : ℝ) ≤ 1 / 2
      norm_num)]
    change (if n + 1 = n + 1 then time * tent (1 / 2) _ else 0) = time
    rw [if_pos rfl, tent_peak (by norm_num) (by norm_num) _ (by
      change (2 : ℝ) * (3 / 4) - 1 = 1 / 2
      norm_num), mul_one]
  · rw [Path.trans_range]
    exact union_subset
      (excursion_range 0 hLeft hRight (height_pos n).le
        (fun r' h => hArm0 r' ⟨h.1, h.2.trans hn.le⟩))
      (excursion_range (n + 1) (by norm_num) (by norm_num) ht.le
        (fun s' h => hArm s' ⟨h.1, h.2.trans htS⟩))

private theorem badLoops_not_closed : ¬ IsClosed badLoops := by
  intro h
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp h.isOpen_compl
  have hConst : ContinuousMap.const I origin ∈ U := by
    change Path.refl origin ∈ ((↑) : Loops → C(I, Wedge)) ⁻¹' U
    rw [heq]
    exact refl_not_bad
  have hb := (nhds_basis_opens origin).nhds_continuousMapConst (X := I)
  obtain ⟨⟨K, V⟩, ⟨_, hz, hV⟩, hsub⟩ := hb.mem_iff.mp (hU.mem_nhds hConst)
  obtain ⟨p, hp, hrange⟩ := exists_bad_in_open hV hz
  have hPU : (p : C(I, Wedge)) ∈ U := hsub (fun x _ => hrange (mem_range_self x))
  have hnot : p ∈ badLoopsᶜ := by
    rw [← heq]
    exact hPU
  exact hnot hp

end OMA.S_mo_268772

open OMA.S_mo_268772

theorem OMA.solution : type_of% @OMA.S_mo_268772.main :=
  ⟨Wedge, wedgeTopology, wedgeHausdorff, stage, origin, origin_mem_stage, stage_mono,
    stage_covers, open_iff_stages, badLoops, badLoops_closed_on_stage, badLoops_not_closed⟩
