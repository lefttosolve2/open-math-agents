import OMAStatements.S_mo_506155

namespace OMA.X_mo_506155

open Filter
open scoped Topology NNReal Classical

variable {X : Type*} [m₀ : MetricSpace X]

private noncomputable def radiusDist (p x y : X) : ℝ :=
  if x = y then 0 else max (dist x p) (dist y p)

private theorem radius_nonneg (p x y : X) : 0 ≤ radiusDist p x y := by
  unfold radiusDist
  split_ifs
  · exact le_rfl
  · exact dist_nonneg.trans (le_max_left _ _)

private noncomputable def radiusMetric (p : X) : MetricSpace X where
  dist := radiusDist p
  dist_self x := if_pos rfl
  dist_comm x y := by rw [radiusDist, radiusDist, eq_comm (a := x) (b := y), max_comm]
  dist_triangle x y z := by
    rcases eq_or_ne x y with rfl | hxy
    · simp [radiusDist]
    rcases eq_or_ne y z with rfl | hyz
    · simp [radiusDist]
    rcases eq_or_ne x z with rfl | hxz
    · rw [show radiusDist p x x = 0 by simp [radiusDist]]
      exact add_nonneg (radius_nonneg p x y) (radius_nonneg p y x)
    · rw [radiusDist, radiusDist, radiusDist, if_neg hxy, if_neg hyz, if_neg hxz]
      apply max_le
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (dist_nonneg.trans (le_max_left _ _)))
      · exact (le_max_right _ _).trans (le_add_of_nonneg_left (dist_nonneg.trans (le_max_left _ _)))
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    have he : max (dist x p) (dist y p) = 0 := by simpa [radiusDist, hne] using h
    have hx : dist x p = 0 := le_antisymm ((le_max_left _ _).trans_eq he) dist_nonneg
    have hy : dist y p = 0 := le_antisymm ((le_max_right _ _).trans_eq he) dist_nonneg
    exact hne ((dist_eq_zero.mp hx).trans (dist_eq_zero.mp hy).symm)

private theorem radius_at_center (p x : X) : radiusDist p x p = dist x p := by
  rcases eq_or_ne x p with rfl | h
  · simp [radiusDist]
  · simp [radiusDist, h, max_eq_left dist_nonneg]

private theorem radius_complete (p : X) : @CompleteSpace X (radiusMetric p).toUniformSpace := by
  let m := radiusMetric p
  apply @Metric.complete_of_cauchySeq_tendsto X m.toPseudoMetricSpace
  intro u hu
  by_cases h : ∃ N, ∀ n ≥ N, u n = u N
  · obtain ⟨N, hN⟩ := h
    exact ⟨u N, tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (hN n hn).symm)⟩
  · push Not at h
    have hb : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, @dist X m.toDist (u j) (u k) < ε := by
      letI := m
      exact Metric.cauchySeq_iff.mp hu
    have hlim :
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, @dist X m.toDist (u n) p < ε) →
          Tendsto u atTop (@nhds X m.toUniformSpace.toTopologicalSpace p) := by
      letI := m
      exact Metric.tendsto_atTop.mpr
    refine ⟨p, hlim fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hb ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hne⟩ := h n
    have hlt : @dist X m.toDist (u n) (u j) < ε := hN n hn j (hn.trans hj)
    change @radiusDist X m₀ p (u n) (u j) < ε at hlt
    change @radiusDist X m₀ p (u n) p < ε
    rw [@radius_at_center X m₀]
    have hl : max (@dist X m₀.toDist (u n) p) (@dist X m₀.toDist (u j) p) < ε := by
      change (if u n = u j then 0 else
        max (@dist X m₀.toDist (u n) p) (@dist X m₀.toDist (u j) p)) < ε at hlt
      rwa [if_neg hne.symm] at hlt
    exact (le_max_left _ _).trans_lt hl

private theorem radius_le_topology (p : X) :
    (radiusMetric p).toUniformSpace.toTopologicalSpace ≤ m₀.toUniformSpace.toTopologicalSpace := by
  apply continuous_id_iff_le.mp
  apply (@Metric.continuous_iff X X (radiusMetric p).toPseudoMetricSpace m₀.toPseudoMetricSpace id).mpr
  intro y ε hε
  refine ⟨ε / 2, by positivity, fun x h => ?_⟩
  change radiusDist p x y < ε / 2 at h
  change dist x y < ε
  rcases eq_or_ne x y with rfl | hxy
  · simpa using hε
  rw [radiusDist, if_neg hxy] at h
  have ht := dist_triangle_right x y p
  linarith [(le_max_left (dist x p) (dist y p)).trans_lt h,
    (le_max_right (dist x p) (dist y p)).trans_lt h]

private theorem radius_singleton (p x : X) (hx : x ≠ p) :
    @IsOpen X (radiusMetric p).toUniformSpace.toTopologicalSpace {x} := by
  have hpos : 0 < dist x p := dist_pos.mpr hx
  let r := dist x p
  let m := radiusMetric p
  have he : @Metric.ball X m.toPseudoMetricSpace x r = {x} := by
    ext y
    change (if y = x then 0 else max (@dist X m₀.toDist y p) (@dist X m₀.toDist x p)) < r ↔ y = x
    rcases eq_or_ne y x with rfl | hy
    · simp [show 0 < r from hpos]
    · simp [hy, not_lt_of_ge (show r ≤ max (@dist X m₀.toDist y p) (@dist X m₀.toDist x p)
        from le_max_right _ _)]
  rw [← he]
  letI := m
  exact Metric.isOpen_ball

private theorem radius_contracts (p : X) (T : X → X) (k : ℝ≥0) (hk : k < 1)
    (hfix : T p = p) (ht : ∀ x y, dist (T x) (T y) ≤ k * dist x y) :
    @ContractingWith X (radiusMetric p).toEMetricSpace k T := by
  have hbound (x : X) : dist (T x) p ≤ k * dist x p := by
    simpa only [hfix] using ht x p
  have hnew (x y : X) : radiusDist p (T x) (T y) ≤ (k : ℝ) * radiusDist p x y := by
    rcases eq_or_ne (T x) (T y) with he | he
    · rw [radiusDist, if_pos he]
      exact mul_nonneg k.coe_nonneg (radius_nonneg p x y)
    · have hxy : x ≠ y := fun h => he (congrArg T h)
      rw [radiusDist, if_neg he, radiusDist, if_neg hxy]
      apply max_le
      · exact (hbound x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) k.coe_nonneg)
      · exact (hbound y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) k.coe_nonneg)
  letI := radiusMetric p
  exact ⟨hk, LipschitzWith.of_dist_le_mul hnew⟩

end OMA.X_mo_506155

open OMA.S_mo_506155 OMA.X_mo_506155 in
open scoped NNReal in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k _ hk ht
  let v : Set.Icc a b := ⟨a, le_rfl, hab⟩
  letI : Nontrivial (Paths a b) :=
    ⟨⟨ContinuousMap.const _ 0, ContinuousMap.const _ 1, fun h =>
      zero_ne_one (congrArg (fun g : Paths a b => g v) h)⟩⟩
  letI : PerfectSpace (Paths a b) := perfectSpace_of_module ℝ (Paths a b)
  have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul ht⟩
  let p := hT.fixedPoint T
  have hp : T p = p := hT.fixedPoint_isFixedPt
  obtain ⟨q, hq⟩ := exists_ne p
  refine ⟨radiusMetric p, radius_complete p, ?_, radius_contracts p T k hk hp ht⟩
  refine lt_of_le_not_ge (radius_le_topology p) fun hle => ?_
  have ho : IsOpen ({q} : Set (Paths a b)) := hle _ (radius_singleton p q hq)
  exact not_isOpen_singleton q ho
