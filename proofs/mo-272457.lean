import OMAStatements.S_mo_272457
import Mathlib

/-!
# Proof of MathOverflow 272457 (KL contraction by convolution on a finite group)

1. For any finite abelian group `G` and PMFs `p, q, r` with `q > 0` and uniform overlap
   `a ≤ ∑ x, min (r x) (r (x + g))`, we prove Dobrushin's KL contraction bound
   `kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q`:
   - Every hockey-stick divergence contracts by at most `1 - a` under convolution by `r`
     (`hockeyStick_contract`).
   - Using the interval-integral identity
     `t * log t - t + 1 = ∫₀¹ max (γ - t) 0 / γ + ∫₁ᴮ max (t - γ) 0 / γ`
     over a finite bounding interval `[0, B]` commutes with finite sums and yields the KL bound.
2. On `ZMod 2`, fixing `p = (3/4, 1/4)`, `q = (1/4, 3/4)` (`kl p q = 1/2 * log 3 > 0`) and
   letting `r_δ = (1 - δ, δ)` with `δ → 0⁺`, continuity at `0` exceeds `c * kl p q` for any `c < 1`.
-/

namespace OMA.P_mo_272457

open OMA.S_mo_272457 Filter Topology intervalIntegral

private lemma hockeyStick_contract {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (r : G → ℝ) (hr : IsPMF r) (a : ℝ) (ha : ∀ g, a ≤ overlap r g)
    (d : G → ℝ) (hd_sum : (∑ x, d x) ≤ 0) :
    ∑ z, max (∑ x, d x * r (z - x)) 0 ≤ (1 - a) * ∑ x, max (d x) 0 := by
  classical
  let A : Finset G := Finset.univ.filter (fun z => 0 < ∑ x, d x * r (z - x))
  let K : G → ℝ := fun x => ∑ z ∈ A, r (z - x)
  have hK_nonneg : ∀ x, 0 ≤ K x := fun x => Finset.sum_nonneg fun z _ => hr.1 (z - x)
  have hK_diff : ∀ x y, K x - K y ≤ 1 - a := fun x y => by
    have hsub_le : ∀ z ∈ A, r (z - x) - r (z - y) ≤ r (z - x) - min (r (z - x)) (r (z - y)) :=
      fun z _ => sub_le_sub_left (min_le_right _ _) _
    have hsum_min : ∑ z : G, min (r (z - x)) (r (z - y)) = overlap r (x - y) := by
      have hsub : ∀ z : G, r (z - y) = r ((z - x) + (x - y)) := fun z => by
        congr 1; abel
      simp_rw [hsub]
      exact Fintype.sum_equiv (Equiv.subRight x) _ (fun t => min (r t) (r (t + (x - y)))) fun _ => rfl
    have hsum_rx : ∑ z : G, r (z - x) = 1 := by
      rw [Fintype.sum_equiv (Equiv.subRight x) (fun z => r (z - x)) r fun _ => rfl, hr.2]
    calc K x - K y = ∑ z ∈ A, (r (z - x) - r (z - y)) := by
          simp [K, Finset.sum_sub_distrib]
      _ ≤ ∑ z ∈ A, (r (z - x) - min (r (z - x)) (r (z - y))) := Finset.sum_le_sum hsub_le
      _ ≤ ∑ z : G, (r (z - x) - min (r (z - x)) (r (z - y))) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun z => sub_nonneg.mpr (min_le_left _ _)
      _ = (∑ z : G, r (z - x)) - ∑ z : G, min (r (z - x)) (r (z - y)) := by
          simp only [Finset.sum_sub_distrib]
      _ = 1 - overlap r (x - y) := by rw [hsum_rx, hsum_min]
      _ ≤ 1 - a := sub_le_sub_left (ha (x - y)) 1
  have hGne : Nonempty G := by
    by_contra h
    have : IsEmpty G := not_nonempty_iff.mp h
    have hsum : (∑ x : G, r x) = 0 := by simp
    linarith [hr.2]
  have hM_ex := Finset.exists_max_image (Finset.univ : Finset G) K Finset.univ_nonempty
  have hm_ex := Finset.exists_min_image (Finset.univ : Finset G) K Finset.univ_nonempty
  rcases hM_ex with ⟨xM, _, hxM⟩
  rcases hm_ex with ⟨xm, _, hxm⟩
  let M : ℝ := K xM
  let m : ℝ := K xm
  have hm_nonneg : 0 ≤ m := hK_nonneg xm
  have hMm_le : M - m ≤ 1 - a := hK_diff xM xm
  have hpos_le_neg : ∑ x, max (d x) 0 ≤ ∑ x, max (-d x) 0 := by
    have hsplit : ∑ x : G, (max (d x) 0 - max (-d x) 0) = ∑ x, d x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases le_total 0 (d x) with h | h <;> simp [h]
    rw [Finset.sum_sub_distrib] at hsplit
    linarith
  have hpos_nonneg : 0 ≤ ∑ x, max (d x) 0 := Finset.sum_nonneg fun x _ => le_max_right _ _
  have hsum_A : ∑ z : G, max (∑ x, d x * r (z - x)) 0 = ∑ z ∈ A, ∑ x, d x * r (z - x) := by
    calc ∑ z : G, max (∑ x, d x * r (z - x)) 0
        = ∑ z : G, if 0 < ∑ x, d x * r (z - x) then ∑ x, d x * r (z - x) else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with h
          · exact max_eq_left h.le
          · exact max_eq_right (not_lt.mp h)
      _ = ∑ z ∈ A, ∑ x, d x * r (z - x) := by rw [← Finset.sum_filter]
  calc ∑ z, max (∑ x, d x * r (z - x)) 0
      = ∑ z ∈ A, ∑ x, d x * r (z - x) := hsum_A
    _ = ∑ x, d x * K x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by simp [K, Finset.mul_sum]
    _ = ∑ x, (max (d x) 0 - max (-d x) 0) * K x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases le_total 0 (d x) with h | h <;> simp [h]
    _ = ∑ x, max (d x) 0 * K x - ∑ x, max (-d x) 0 * K x := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ ≤ M * ∑ x, max (d x) 0 - m * ∑ x, max (-d x) 0 := by
        refine sub_le_sub ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hxM x (Finset.mem_univ x)) (le_max_right _ _)
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [mul_comm (max (-d x) 0)]
          exact mul_le_mul_of_nonneg_right (hxm x (Finset.mem_univ x)) (le_max_right _ _)
    _ ≤ (M - m) * ∑ x, max (d x) 0 := by
        have h1 : m * ∑ x, max (d x) 0 ≤ m * ∑ x, max (-d x) 0 :=
          mul_le_mul_of_nonneg_left hpos_le_neg hm_nonneg
        linarith
    _ ≤ (1 - a) * ∑ x, max (d x) 0 :=
        mul_le_mul_of_nonneg_right hMm_le hpos_nonneg

private lemma intervalIntegrable_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun γ => ∑ i ∈ s, f i γ) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (intervalIntegrable_const :
        IntervalIntegrable (fun _ => (0 : ℝ)) MeasureTheory.volume a b)
  | insert i s hi ih =>
      have h1 : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
      have h2 : IntervalIntegrable (fun γ => ∑ j ∈ s, f j γ) MeasureTheory.volume a b :=
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using h1.add h2

private lemma intervalIntegrable_left_kernel (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun γ : ℝ => max (γ - t) 0 / γ) MeasureTheory.volume 0 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1 ⊢
    refine h1.congr_fun (fun γ hγ => ?_) measurableSet_Ioc
    have hγpos : 0 < γ := hγ.1
    rw [sub_zero, max_eq_left hγpos.le, div_self hγpos.ne']
  · refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_iff_continuousAt.mpr fun γ => ?_
    rcases le_or_gt γ 0 with hle | hgt
    · have hev : (fun x : ℝ => max (x - t) 0 / x) =ᶠ[𝓝 γ] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (lt_of_le_of_lt hle ht_pos)] with x hx
        rw [max_eq_right (sub_nonpos.mpr hx.le), zero_div]
      exact hev.continuousAt
    · exact ((continuousAt_id.sub continuousAt_const).max continuousAt_const).div
        continuousAt_id hgt.ne'

private lemma intervalIntegrable_right_kernel (t B : ℝ) (hB : 1 ≤ B) :
    IntervalIntegrable (fun γ : ℝ => max (t - γ) 0 / γ) MeasureTheory.volume 1 B := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hB]
  intro γ hγ
  have hγpos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ.1
  exact ContinuousAt.continuousWithinAt
    (((continuousAt_const.sub continuousAt_id).max continuousAt_const).div
      continuousAt_id hγpos.ne')

private lemma scalar_kl_eq (t B : ℝ) (ht : 0 ≤ t) (hB1 : 1 ≤ B) (hBt : t ≤ B) :
    t * Real.log t - t + 1 =
      (∫ γ in (0 : ℝ)..1, max (γ - t) 0 / γ) +
      (∫ γ in (1 : ℝ)..B, max (t - γ) 0 / γ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hleft : (∫ γ in (0 : ℝ)..1, max (γ - 0) 0 / γ) = 1 := by
      have hcon : ∫ γ in (0 : ℝ)..1, max (γ - 0) 0 / γ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun γ hγ => ?_
        have hγpos : 0 < γ := hγ.1
        rw [sub_zero, max_eq_left hγpos.le, div_self hγpos.ne']
      rw [hcon]
      simp
    have hright : (∫ γ in (1 : ℝ)..B, max (0 - γ) 0 / γ) = 0 := by
      rw [intervalIntegral.integral_of_le hB1]
      have hzero : Set.EqOn (fun γ : ℝ => max (0 - γ) 0 / γ) (fun _ => 0) (Set.Ioc 1 B) := fun γ hγ => by
        have hγnonneg : 0 ≤ γ := le_trans zero_le_one hγ.1.le
        dsimp only
        rw [zero_sub, max_eq_right (neg_nonpos.mpr hγnonneg), zero_div]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
      simp
    rw [hleft, hright]
    simp
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hleft : (∫ γ in (0 : ℝ)..1, max (γ - t) 0 / γ) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        have hzero : Set.EqOn (fun γ : ℝ => max (γ - t) 0 / γ) 0 (Set.Ioc 0 1) := fun γ hγ => by
          have hle : γ ≤ t := le_trans hγ.2 ht1
          simp [max_eq_right (sub_nonpos.mpr hle)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
        simp
      have hint1 : IntervalIntegrable (fun γ : ℝ => max (t - γ) 0 / γ) MeasureTheory.volume 1 t :=
        (intervalIntegrable_right_kernel t B hB1).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht1, hBt⟩)))
      have hint2 : IntervalIntegrable (fun γ : ℝ => max (t - γ) 0 / γ) MeasureTheory.volume t B :=
        (intervalIntegrable_right_kernel t B hB1).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht1, hBt⟩)))
      have hsplit : (∫ γ in (1 : ℝ)..B, max (t - γ) 0 / γ) =
          (∫ γ in (1 : ℝ)..t, max (t - γ) 0 / γ) + ∫ γ in t..B, max (t - γ) 0 / γ :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h1t : (∫ γ in (1 : ℝ)..t, max (t - γ) 0 / γ) = t * Real.log t - t + 1 := by
        have hcon : ∫ γ in (1 : ℝ)..t, max (t - γ) 0 / γ = ∫ γ in (1 : ℝ)..t, (t / γ - 1) := by
          refine intervalIntegral.integral_congr fun γ hγ => ?_
          rw [Set.uIcc_of_le ht1] at hγ
          rw [max_eq_left (sub_nonneg.mpr hγ.2)]
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le (by norm_num) hγ.1
          field_simp [hγpos.ne']
        rw [hcon]
        have hd : ∀ γ ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun x : ℝ => t * Real.log x - x) (t / γ - 1) γ := by
          intro γ hγ
          rw [Set.uIcc_of_le ht1] at hγ
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le (by norm_num) hγ.1
          have hlog : HasDerivAt (fun x : ℝ => t * Real.log x) (t * γ⁻¹) γ :=
            (Real.hasDerivAt_log hγpos.ne').const_mul t
          exact ((hlog.sub (hasDerivAt_id γ)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by rw [div_eq_mul_inv])
        have hi : IntervalIntegrable (fun γ : ℝ => t / γ - 1) MeasureTheory.volume 1 t := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le ht1]
          intro γ hγ
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le (by norm_num) hγ.1
          exact ContinuousAt.continuousWithinAt
            ((continuousAt_const.div continuousAt_id hγpos.ne').sub continuousAt_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        simp
      have htB : (∫ γ in t..B, max (t - γ) 0 / γ) = 0 := by
        rw [intervalIntegral.integral_of_le hBt]
        have hzero : Set.EqOn (fun γ : ℝ => max (t - γ) 0 / γ) 0 (Set.Ioc t B) := fun γ hγ => by
          simp [max_eq_right (sub_nonpos.mpr hγ.1.le)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
        simp
      rw [hleft, hsplit, h1t, htB]
      ring
    · have hright : (∫ γ in (1 : ℝ)..B, max (t - γ) 0 / γ) = 0 := by
        rw [intervalIntegral.integral_of_le hB1]
        have hzero : Set.EqOn (fun γ : ℝ => max (t - γ) 0 / γ) 0 (Set.Ioc 1 B) := fun γ hγ => by
          have hle : t ≤ γ := le_trans ht1.le hγ.1.le
          simp [max_eq_right (sub_nonpos.mpr hle)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
        simp
      have hint1 : IntervalIntegrable (fun γ : ℝ => max (γ - t) 0 / γ) MeasureTheory.volume 0 t :=
        (intervalIntegrable_left_kernel t ht).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht, ht1.le⟩)))
      have hint2 : IntervalIntegrable (fun γ : ℝ => max (γ - t) 0 / γ) MeasureTheory.volume t 1 :=
        (intervalIntegrable_left_kernel t ht).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht, ht1.le⟩)))
      have hsplit : (∫ γ in (0 : ℝ)..1, max (γ - t) 0 / γ) =
          (∫ γ in (0 : ℝ)..t, max (γ - t) 0 / γ) + ∫ γ in t..1, max (γ - t) 0 / γ :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h0t : (∫ γ in (0 : ℝ)..t, max (γ - t) 0 / γ) = 0 := by
        rw [intervalIntegral.integral_of_le ht]
        have hzero : Set.EqOn (fun γ : ℝ => max (γ - t) 0 / γ) 0 (Set.Ioc 0 t) := fun γ hγ => by
          simp [max_eq_right (sub_nonpos.mpr hγ.2)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
        simp
      have ht1_int : (∫ γ in t..1, max (γ - t) 0 / γ) = t * Real.log t - t + 1 := by
        have hcon : ∫ γ in t..1, max (γ - t) 0 / γ = ∫ γ in t..1, (1 - t / γ) := by
          refine intervalIntegral.integral_congr fun γ hγ => ?_
          rw [Set.uIcc_of_le ht1.le] at hγ
          rw [max_eq_left (sub_nonneg.mpr hγ.1)]
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le ht_pos hγ.1
          field_simp [hγpos.ne']
        rw [hcon]
        have hd : ∀ γ ∈ Set.uIcc t (1 : ℝ), HasDerivAt (fun x : ℝ => x - t * Real.log x) (1 - t / γ) γ := by
          intro γ hγ
          rw [Set.uIcc_of_le ht1.le] at hγ
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le ht_pos hγ.1
          have hlog : HasDerivAt (fun x : ℝ => t * Real.log x) (t * γ⁻¹) γ :=
            (Real.hasDerivAt_log hγpos.ne').const_mul t
          exact (((hasDerivAt_id γ).sub hlog).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by rw [div_eq_mul_inv])
        have hi : IntervalIntegrable (fun γ : ℝ => 1 - t / γ) MeasureTheory.volume t 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le ht1.le]
          intro γ hγ
          have hγpos : (0 : ℝ) < γ := lt_of_lt_of_le ht_pos hγ.1
          exact ContinuousAt.continuousWithinAt
            (continuousAt_const.sub (continuousAt_const.div continuousAt_id hγpos.ne'))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        simp
        ring
      rw [hright, hsplit, h0t, ht1_int]
      ring

private lemma mul_max_sub_div_eq (v u γ : ℝ) (hv : 0 < v) :
    v * (max (γ - u / v) 0 / γ) = max (γ * v - u) 0 / γ := by
  have hmax : v * max (γ - u / v) 0 = max (γ * v - u) 0 := by
    rw [mul_max_of_nonneg _ _ hv.le, mul_zero]
    congr 1; field_simp [hv.ne']
  calc v * (max (γ - u / v) 0 / γ) = (v * max (γ - u / v) 0) / γ := by ring
    _ = max (γ * v - u) 0 / γ := by rw [hmax]

private lemma mul_max_div_sub_eq (v u γ : ℝ) (hv : 0 < v) :
    v * (max (u / v - γ) 0 / γ) = max (u - γ * v) 0 / γ := by
  have hmax : v * max (u / v - γ) 0 = max (u - γ * v) 0 := by
    rw [mul_max_of_nonneg _ _ hv.le, mul_zero]
    congr 1; field_simp [hv.ne']
  calc v * (max (u / v - γ) 0 / γ) = (v * max (u / v - γ) 0) / γ := by ring
    _ = max (u - γ * v) 0 / γ := by rw [hmax]

private lemma kl_eq_integrals {G : Type*} [Fintype G]
    (u v : G → ℝ) (hu : IsPMF u) (hv : IsPMF v) (hv_pos : ∀ x, 0 < v x)
    (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ x, u x / v x ≤ B) :
    kl u v =
      (∫ γ in (0 : ℝ)..1, (∑ x, max (γ * v x - u x) 0) / γ) +
      (∫ γ in (1 : ℝ)..B, (∑ x, max (u x - γ * v x) 0) / γ) := by
  have hterm : ∀ x, u x * Real.log (u x / v x) - u x + v x =
      (∫ γ in (0 : ℝ)..1, max (γ * v x - u x) 0 / γ) +
      (∫ γ in (1 : ℝ)..B, max (u x - γ * v x) 0 / γ) := fun x => by
    have hvx : 0 < v x := hv_pos x
    have ht : 0 ≤ u x / v x := div_nonneg (hu.1 x) hvx.le
    have hsc := scalar_kl_eq (u x / v x) B ht hB1 (hB x)
    have hleft_mul : v x * (∫ γ in (0 : ℝ)..1, max (γ - u x / v x) 0 / γ) =
        ∫ γ in (0 : ℝ)..1, max (γ * v x - u x) 0 / γ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun γ _ => mul_max_sub_div_eq (v x) (u x) γ hvx
    have hright_mul : v x * (∫ γ in (1 : ℝ)..B, max (u x / v x - γ) 0 / γ) =
        ∫ γ in (1 : ℝ)..B, max (u x - γ * v x) 0 / γ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun γ _ => mul_max_div_sub_eq (v x) (u x) γ hvx
    calc u x * Real.log (u x / v x) - u x + v x
        = v x * (u x / v x * Real.log (u x / v x) - u x / v x + 1) := by
          field_simp [hvx.ne']
      _ = v x * ((∫ γ in (0 : ℝ)..1, max (γ - u x / v x) 0 / γ) +
          (∫ γ in (1 : ℝ)..B, max (u x / v x - γ) 0 / γ)) := congrArg (v x * ·) hsc
      _ = _ := by rw [mul_add, hleft_mul, hright_mul]
  have hintL : ∀ x ∈ (Finset.univ : Finset G),
      IntervalIntegrable (fun γ : ℝ => max (γ * v x - u x) 0 / γ) MeasureTheory.volume 0 1 := fun x _ => by
    have hvx : 0 < v x := hv_pos x
    exact ((intervalIntegrable_left_kernel (u x / v x) (div_nonneg (hu.1 x) hvx.le)).const_mul (v x)).congr
      fun γ _ => mul_max_sub_div_eq (v x) (u x) γ hvx
  have hintR : ∀ x ∈ (Finset.univ : Finset G),
      IntervalIntegrable (fun γ : ℝ => max (u x - γ * v x) 0 / γ) MeasureTheory.volume 1 B := fun x _ => by
    have hvx : 0 < v x := hv_pos x
    exact ((intervalIntegrable_right_kernel (u x / v x) B hB1).const_mul (v x)).congr
      fun γ _ => mul_max_div_sub_eq (v x) (u x) γ hvx
  have hsumL : (∑ x : G, ∫ γ in (0 : ℝ)..1, max (γ * v x - u x) 0 / γ) =
      ∫ γ in (0 : ℝ)..1, (∑ x, max (γ * v x - u x) 0) / γ := by
    rw [← intervalIntegral.integral_finsetSum hintL]
    refine intervalIntegral.integral_congr fun γ _ => ?_
    rw [Finset.sum_div]
  have hsumR : (∑ x : G, ∫ γ in (1 : ℝ)..B, max (u x - γ * v x) 0 / γ) =
      ∫ γ in (1 : ℝ)..B, (∑ x, max (u x - γ * v x) 0) / γ := by
    rw [← intervalIntegral.integral_finsetSum hintR]
    refine intervalIntegral.integral_congr fun γ _ => ?_
    rw [Finset.sum_div]
  have hkl : kl u v = ∑ x, (u x * Real.log (u x / v x) - u x + v x) := by
    simp only [kl, Finset.sum_add_distrib, Finset.sum_sub_distrib, hu.2, hv.2]
    ring
  rw [hkl]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsumL, hsumR]

theorem proof_main :
    (∀ (G : Type*) [Fintype G] [AddCommGroup G] (p q r : G → ℝ),
      IsPMF p → IsPMF q → IsPMF r → (∀ x, 0 < q x) →
      ∀ a : ℝ, 0 ≤ a → (∀ g, a ≤ overlap r g) →
        kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q) ∧
    (∀ c : ℝ, c < 1 →
      ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
        (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        c * kl p q < kl (convolution p r) (convolution q r)) := by
  constructor
  · intro G _ _ p q r hp hq hr hq_pos a ha_nonneg ha
    classical
    have hpr : IsPMF (convolution p r) := by
      refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hr.1 (z - x)), ?_⟩
      calc ∑ z : G, ∑ x : G, p x * r (z - x)
          = ∑ x : G, p x * ∑ z : G, r (z - x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
        _ = ∑ x : G, p x * 1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_equiv (Equiv.subRight x) (fun z => r (z - x)) r fun _ => rfl, hr.2]
        _ = 1 := by simpa using hp.2
    have hqr : IsPMF (convolution q r) := by
      refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) (hr.1 (z - x)), ?_⟩
      calc ∑ z : G, ∑ x : G, q x * r (z - x)
          = ∑ x : G, q x * ∑ z : G, r (z - x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
        _ = ∑ x : G, q x * 1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_equiv (Equiv.subRight x) (fun z => r (z - x)) r fun _ => rfl, hr.2]
        _ = 1 := by simpa using hq.2
    have hqr_pos : ∀ z, 0 < convolution q r z := fun z => by
      have hGne : Nonempty G := by
        by_contra h
        have : IsEmpty G := not_nonempty_iff.mp h
        have hsum : (∑ x : G, r x) = 0 := by simp
        linarith [hr.2]
      have hex : ∃ y : G, 0 < r y := by
        by_contra hnone
        push Not at hnone
        have hle0 : (∑ y : G, r y) ≤ 0 := Finset.sum_nonpos fun y _ => hnone y
        linarith [hr.2]
      rcases hex with ⟨y, hy⟩
      have hterm : 0 < q (z - y) * r y := mul_pos (hq_pos (z - y)) hy
      have hle : q (z - y) * r (z - (z - y)) ≤ ∑ x : G, q x * r (z - x) :=
        Finset.single_le_sum (fun x _ => mul_nonneg (hq.1 x) (hr.1 (z - x)))
          (Finset.mem_univ (z - y))
      rw [sub_sub_cancel] at hle
      exact lt_of_lt_of_le hterm hle
    let B : ℝ := 1 + (∑ x, p x / q x) + ∑ z, convolution p r z / convolution q r z
    have hB1 : 1 ≤ B := by
      have h1 : 0 ≤ ∑ x, p x / q x := Finset.sum_nonneg fun x _ => div_nonneg (hp.1 x) (hq_pos x).le
      have h2 : 0 ≤ ∑ z, convolution p r z / convolution q r z :=
        Finset.sum_nonneg fun z _ => div_nonneg (hpr.1 z) (hqr_pos z).le
      linarith
    have hBp : ∀ x, p x / q x ≤ B := fun x => by
      have h1 : p x / q x ≤ ∑ y, p y / q y :=
        Finset.single_le_sum (fun y _ => div_nonneg (hp.1 y) (hq_pos y).le) (Finset.mem_univ x)
      have h2 : 0 ≤ ∑ z, convolution p r z / convolution q r z :=
        Finset.sum_nonneg fun z _ => div_nonneg (hpr.1 z) (hqr_pos z).le
      linarith
    have hBpr : ∀ z, convolution p r z / convolution q r z ≤ B := fun z => by
      have h1 : 0 ≤ ∑ x, p x / q x := Finset.sum_nonneg fun x _ => div_nonneg (hp.1 x) (hq_pos x).le
      have h2 : convolution p r z / convolution q r z ≤ ∑ w, convolution p r w / convolution q r w :=
        Finset.single_le_sum (fun w _ => div_nonneg (hpr.1 w) (hqr_pos w).le) (Finset.mem_univ z)
      linarith
    rw [kl_eq_integrals p q hp hq hq_pos B hB1 hBp,
      kl_eq_integrals (convolution p r) (convolution q r) hpr hqr hqr_pos B hB1 hBpr,
      mul_add]
    have hL_pt : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        (∑ z, max (γ * convolution q r z - convolution p r z) 0) / γ ≤
        (1 - a) * ((∑ x, max (γ * q x - p x) 0) / γ) := fun γ hγ => by
      rcases eq_or_lt_of_le hγ.1 with rfl | hγpos
      · simp
      · have hsum_d : (∑ x, (γ * q x - p x)) ≤ 0 := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hp.2]
          linarith [hγ.2]
        have hconv_d : ∀ z, γ * convolution q r z - convolution p r z =
            ∑ x, (γ * q x - p x) * r (z - x) := fun z => by
          simp only [convolution, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [hconv_d]
        have hc := hockeyStick_contract r hr a ha (fun x => γ * q x - p x) hsum_d
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hc hγpos.le
    have hR_pt : ∀ γ ∈ Set.Icc (1 : ℝ) B,
        (∑ z, max (convolution p r z - γ * convolution q r z) 0) / γ ≤
        (1 - a) * ((∑ x, max (p x - γ * q x) 0) / γ) := fun γ hγ => by
      have hγpos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ.1
      have hsum_d : (∑ x, (p x - γ * q x)) ≤ 0 := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2]
        linarith [hγ.1]
      have hconv_d : ∀ z, convolution p r z - γ * convolution q r z =
          ∑ x, (p x - γ * q x) * r (z - x) := fun z => by
        simp only [convolution, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hconv_d]
      have hc := hockeyStick_contract r hr a ha (fun x => p x - γ * q x) hsum_d
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hc hγpos.le
    have hintL_pr : IntervalIntegrable
        (fun γ => (∑ z, max (γ * convolution q r z - convolution p r z) 0) / γ) MeasureTheory.volume 0 1 := by
      have h1 : ∀ z ∈ (Finset.univ : Finset G), IntervalIntegrable
          (fun γ => max (γ * convolution q r z - convolution p r z) 0 / γ) MeasureTheory.volume 0 1 := fun z _ => by
        have hz : 0 < convolution q r z := hqr_pos z
        exact ((intervalIntegrable_left_kernel (convolution p r z / convolution q r z)
          (div_nonneg (hpr.1 z) hz.le)).const_mul (convolution q r z)).congr
          fun γ _ => mul_max_sub_div_eq (convolution q r z) (convolution p r z) γ hz
      refine (intervalIntegrable_sum' _ _ 0 1 h1).congr fun γ _ => ?_
      rw [Finset.sum_div]
    have hintL_p : IntervalIntegrable
        (fun γ => (∑ x, max (γ * q x - p x) 0) / γ) MeasureTheory.volume 0 1 := by
      have h1 : ∀ x ∈ (Finset.univ : Finset G), IntervalIntegrable
          (fun γ => max (γ * q x - p x) 0 / γ) MeasureTheory.volume 0 1 := fun x _ => by
        have hx : 0 < q x := hq_pos x
        exact ((intervalIntegrable_left_kernel (p x / q x)
          (div_nonneg (hp.1 x) hx.le)).const_mul (q x)).congr
          fun γ _ => mul_max_sub_div_eq (q x) (p x) γ hx
      refine (intervalIntegrable_sum' _ _ 0 1 h1).congr fun γ _ => ?_
      rw [Finset.sum_div]
    have hintR_pr : IntervalIntegrable
        (fun γ => (∑ z, max (convolution p r z - γ * convolution q r z) 0) / γ) MeasureTheory.volume 1 B := by
      have h1 : ∀ z ∈ (Finset.univ : Finset G), IntervalIntegrable
          (fun γ => max (convolution p r z - γ * convolution q r z) 0 / γ) MeasureTheory.volume 1 B := fun z _ => by
        have hz : 0 < convolution q r z := hqr_pos z
        exact ((intervalIntegrable_right_kernel (convolution p r z / convolution q r z) B hB1).const_mul
          (convolution q r z)).congr
          fun γ _ => mul_max_div_sub_eq (convolution q r z) (convolution p r z) γ hz
      refine (intervalIntegrable_sum' _ _ 1 B h1).congr fun γ _ => ?_
      rw [Finset.sum_div]
    have hintR_p : IntervalIntegrable
        (fun γ => (∑ x, max (p x - γ * q x) 0) / γ) MeasureTheory.volume 1 B := by
      have h1 : ∀ x ∈ (Finset.univ : Finset G), IntervalIntegrable
          (fun γ => max (p x - γ * q x) 0 / γ) MeasureTheory.volume 1 B := fun x _ => by
        have hx : 0 < q x := hq_pos x
        exact ((intervalIntegrable_right_kernel (p x / q x) B hB1).const_mul (q x)).congr
          fun γ _ => mul_max_div_sub_eq (q x) (p x) γ hx
      refine (intervalIntegrable_sum' _ _ 1 B h1).congr fun γ _ => ?_
      rw [Finset.sum_div]
    refine add_le_add ?_ ?_
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num) hintL_pr (hintL_p.const_mul _) hL_pt
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hB1 hintR_pr (hintR_p.const_mul _) hR_pt
  · intro c hc
    let p : ZMod 2 → ℝ := fun x => if x = 0 then 3 / 4 else 1 / 4
    let q : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 4 else 3 / 4
    let rOf (δ : ℝ) : ZMod 2 → ℝ := fun x => if x = 0 then 1 - δ else δ
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hZ2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      fin_cases x
      · left; rfl
      · right; rfl
    have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hsumZ2 : ∀ g : ZMod 2 → ℝ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g => by
      rw [hZ2, Finset.sum_pair h10.symm]
    have hp_pmf : IsPMF p := ⟨fun x => by
      rcases hZ2_cases x with rfl | rfl <;> simp [p, h10] <;> norm_num, by
        rw [hsumZ2]; simp [p, h10]; norm_num⟩
    have hq_pmf : IsPMF q := ⟨fun x => by
      rcases hZ2_cases x with rfl | rfl <;> simp [q, h10] <;> norm_num, by
        rw [hsumZ2]; simp [q, h10]; norm_num⟩
    have hkl_pos : 0 < kl p q := by
      have hkl_eq : kl p q = (1 / 2) * Real.log 3 := by
        rw [kl, hsumZ2]
        simp [p, q, h10]
        rw [show (4⁻¹ : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
        ring
      rw [hkl_eq]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    let f : ℝ → ℝ := fun δ => kl (convolution p (rOf δ)) (convolution q (rOf δ))
    have hconv_p : ∀ δ, convolution p (rOf δ) 0 = (3 / 4) * (1 - δ) + (1 / 4) * δ ∧
        convolution p (rOf δ) 1 = (3 / 4) * δ + (1 / 4) * (1 - δ) := fun δ => by
      constructor
      · simp [convolution, hsumZ2, p, rOf, h10]
      · simp [convolution, hsumZ2, p, rOf, h10]
    have hconv_q : ∀ δ, convolution q (rOf δ) 0 = (1 / 4) * (1 - δ) + (3 / 4) * δ ∧
        convolution q (rOf δ) 1 = (1 / 4) * δ + (3 / 4) * (1 - δ) := fun δ => by
      constructor
      · simp [convolution, hsumZ2, q, rOf, h10]
      · simp [convolution, hsumZ2, q, rOf, h10]
    have hf0 : f 0 = kl p q := by
      have hpr0 : convolution p (rOf 0) = p := by
        ext x
        rcases hZ2_cases x with rfl | rfl
        · rw [(hconv_p 0).1]; simp [p]
        · rw [(hconv_p 0).2]; simp [p, h10]
      have hqr0 : convolution q (rOf 0) = q := by
        ext x
        rcases hZ2_cases x with rfl | rfl
        · rw [(hconv_q 0).1]; simp [q]
        · rw [(hconv_q 0).2]; simp [q, h10]
      simp [f, hpr0, hqr0]
    have hf_cont : ContinuousAt f 0 := by
      have hpr_c : ∀ x : ZMod 2, ContinuousAt (fun δ => convolution p (rOf δ) x) 0 := fun x => by
        rcases hZ2_cases x with rfl | rfl
        · simp only [funext fun δ => (hconv_p δ).1]; fun_prop
        · simp only [funext fun δ => (hconv_p δ).2]; fun_prop
      have hqr_c : ∀ x : ZMod 2, ContinuousAt (fun δ => convolution q (rOf δ) x) 0 := fun x => by
        rcases hZ2_cases x with rfl | rfl
        · simp only [funext fun δ => (hconv_q δ).1]; fun_prop
        · simp only [funext fun δ => (hconv_q δ).2]; fun_prop
      have hqr_ne : ∀ x : ZMod 2, convolution q (rOf 0) x ≠ 0 := fun x => by
        rcases hZ2_cases x with rfl | rfl
        · rw [(hconv_q 0).1]; norm_num
        · rw [(hconv_q 0).2]; norm_num
      have hpr_pos : ∀ x : ZMod 2, convolution p (rOf 0) x ≠ 0 := fun x => by
        rcases hZ2_cases x with rfl | rfl
        · rw [(hconv_p 0).1]; norm_num
        · rw [(hconv_p 0).2]; norm_num
      have hterm_c : ∀ x : ZMod 2, ContinuousAt
          (fun δ => convolution p (rOf δ) x * Real.log (convolution p (rOf δ) x / convolution q (rOf δ) x)) 0 :=
        fun x => by
          have hdiv_c : ContinuousAt (fun δ => convolution p (rOf δ) x / convolution q (rOf δ) x) 0 :=
            (hpr_c x).div (hqr_c x) (hqr_ne x)
          have hlog_c : ContinuousAt
              (fun δ => Real.log (convolution p (rOf δ) x / convolution q (rOf δ) x)) 0 :=
            hdiv_c.log (div_ne_zero (hpr_pos x) (hqr_ne x))
          exact (hpr_c x).mul hlog_c
      change Tendsto (fun δ => ∑ x : ZMod 2, convolution p (rOf δ) x *
          Real.log (convolution p (rOf δ) x / convolution q (rOf δ) x)) (𝓝 0)
        (𝓝 (∑ x : ZMod 2, convolution p (rOf 0) x *
          Real.log (convolution p (rOf 0) x / convolution q (rOf 0) x)))
      exact tendsto_finsetSum Finset.univ fun x _ => hterm_c x
    have hgt : c * kl p q < f 0 := by rw [hf0]; nlinarith
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), c * kl p q < f δ := hf_cont.eventually (eventually_gt_nhds hgt)
    rcases (nhds_basis_Ioo_pos (0 : ℝ)).eventually_iff.mp hev with ⟨ε, hε, hIoo⟩
    let δ : ℝ := min (ε / 2) (1 / 8)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδlt18 : δ ≤ 1 / 8 := min_le_right _ _
    have hlt := hIoo ⟨show 0 - ε < δ by linarith, show δ < 0 + ε by linarith⟩
    let r := rOf δ
    have hr_pmf : IsPMF r := ⟨fun x => by
      rcases hZ2_cases x with rfl | rfl <;> simp [r, rOf, h10] <;> linarith, by
        rw [hsumZ2]; simp [r, rOf, h10]⟩
    refine ⟨p, q, r, hp_pmf, hq_pmf, hr_pmf, ?_, ?_, ?_, ?_, hlt⟩
    · intro x
      rcases hZ2_cases x with rfl | rfl <;> simp [p, q, r, rOf, h10] <;> linarith
    · intro h
      have := congrFun h 0
      norm_num [p, q] at this
    · intro h
      have := congrFun h 0
      simp [p, r, rOf] at this
      linarith
    · intro h
      have := congrFun h 0
      simp [q, r, rOf] at this
      linarith

end OMA.P_mo_272457

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := @OMA.P_mo_272457.proof_main
