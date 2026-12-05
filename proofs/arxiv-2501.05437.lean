import OMAStatements.S_arxiv_2501_05437

namespace OMA.P_arxiv_2501_05437

open OMA.S_arxiv_2501_05437
open Filter Topology

theorem solution : ∀ (f f' : ℝ → ℝ) (ν a : ℝ), 1 < ν →
    (∀ᶠ t in atTop, HasDerivAt f (f' t) t) →
    Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a) →
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧
      Tendsto (fun t => t ^ (ν - 1) * (f t - L)) atTop (𝓝 (a / (1 - ν))) := by
  intro f f' ν a hν hderiv htend
  have hν_sub_pos : 0 < ν - 1 := by linarith
  have h1_sub_ν_neg : 1 - ν < 0 := by linarith
  have h1_sub_ν_ne : 1 - ν ≠ 0 := by linarith
  let M : ℝ := |a| + 1
  have hM_pos : 0 < M := by positivity
  have hbound_ev : ∀ᶠ t in atTop, |t ^ ν * f' t| ≤ M := by
    have hlt := (Metric.tendsto_nhds.mp htend) 1 zero_lt_one
    filter_upwards [hlt] with t ht
    rw [Real.dist_eq] at ht
    have htri : |t ^ ν * f' t| ≤ |t ^ ν * f' t - a| + |a| := by
      simpa [sub_add_cancel] using abs_add_le (t ^ ν * f' t - a) a
    linarith
  have hall_ev : ∀ᶠ t in atTop, 1 < t ∧ HasDerivAt f (f' t) t ∧ |t ^ ν * f' t| ≤ M :=
    (eventually_gt_atTop (1 : ℝ)).and (hderiv.and hbound_ev)
  rw [eventually_atTop] at hall_ev
  rcases hall_ev with ⟨T₀, hT₀⟩
  let C : ℝ := M / (ν - 1)
  have hC_pos : 0 < C := div_pos hM_pos hν_sub_pos
  let u : ℝ → ℝ := fun t => f t + C * t ^ (1 - ν)
  let v : ℝ → ℝ := fun t => f t - C * t ^ (1 - ν)
  have hrpow_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => s ^ (1 - ν)) ((1 - ν) * t ^ (-ν)) t := by
    intro t ht
    have h := Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl ht.ne')
    convert h using 2
    ring
  have hC_mul : C * (1 - ν) = -M := by
    dsimp [C]
    field_simp [hν_sub_pos.ne']
    ring
  have hderiv_u : ∀ t ≥ T₀, HasDerivAt u (f' t - M * t ^ (-ν)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one (hT₀ t ht).1
    have h := (hT₀ t ht).2.1.add ((hrpow_deriv t ht_pos).const_mul C)
    have heq : f' t + C * ((1 - ν) * t ^ (-ν)) = f' t - M * t ^ (-ν) := by
      rw [← mul_assoc, hC_mul]; ring
    rwa [heq] at h
  have hderiv_v : ∀ t ≥ T₀, HasDerivAt v (f' t + M * t ^ (-ν)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one (hT₀ t ht).1
    have h := (hT₀ t ht).2.1.sub ((hrpow_deriv t ht_pos).const_mul C)
    have heq : f' t - C * ((1 - ν) * t ^ (-ν)) = f' t + M * t ^ (-ν) := by
      rw [← mul_assoc, hC_mul]; ring
    rwa [heq] at h
  have hf'_bound : ∀ t ≥ T₀, |f' t| ≤ M * t ^ (-ν) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one (hT₀ t ht).1
    have hpow_pos : 0 < t ^ ν := Real.rpow_pos_of_pos ht_pos ν
    have hb := (hT₀ t ht).2.2
    rw [abs_mul, abs_of_pos hpow_pos] at hb
    rw [Real.rpow_neg ht_pos.le]
    rw [← le_div_iff₀' hpow_pos, div_eq_mul_inv] at hb
    exact hb
  have hu_anti : AntitoneOn u (Set.Ici T₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T₀)
    · exact fun t ht => (hderiv_u t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_u t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv_u t ht.le).deriv]
      have hb := hf'_bound t ht.le
      linarith [(abs_le.mp hb).2]
  have hv_mono : MonotoneOn v (Set.Ici T₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T₀)
    · exact fun t ht => (hderiv_v t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_v t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv_v t ht.le).deriv]
      have hb := hf'_bound t ht.le
      linarith [(abs_le.mp hb).1]
  have hv_bdd : BddAbove (v '' Set.Ici T₀) := by
    refine ⟨u T₀, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have ht_pos : 0 < t := lt_trans zero_lt_one (hT₀ t ht).1
    have hpow_pos : 0 < t ^ (1 - ν) := Real.rpow_pos_of_pos ht_pos (1 - ν)
    have hvu : v t ≤ u t := by dsimp [u, v]; nlinarith
    exact hvu.trans (hu_anti (Set.mem_Ici.mpr le_rfl) ht ht)
  let L : ℝ := sSup (v '' Set.Ici T₀)
  have hv_tendsto : Tendsto v atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne : (v '' Set.Ici T₀).Nonempty := ⟨v T₀, T₀, Set.mem_Ici.mpr le_rfl, rfl⟩
    rcases exists_lt_of_lt_csSup hne (sub_lt_self L hε) with ⟨y, ⟨T₁, hT₁, rfl⟩, hlt⟩
    rw [eventually_atTop]
    refine ⟨max T₀ T₁, fun t ht => ?_⟩
    have hle1 : v T₁ ≤ v t := hv_mono hT₁ (le_trans (le_max_left _ _) ht) (le_trans (le_max_right _ _) ht)
    have hle2 : v t ≤ L := le_csSup hv_bdd ⟨t, le_trans (le_max_left _ _) ht, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hrpow_zero : Tendsto (fun t : ℝ => t ^ (1 - ν)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hν_sub_pos |> fun h => by
      convert h using 1
      funext t
      congr 1
      ring
  have hf_tendsto : Tendsto f atTop (𝓝 L) := by
    have hsum : Tendsto (fun t => v t + C * t ^ (1 - ν)) atTop (𝓝 (L + C * 0)) :=
      hv_tendsto.add (hrpow_zero.const_mul C)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun t => ?_)
    dsimp [v]
    ring
  refine ⟨L, hf_tendsto, ?_⟩
  have hlhop : Tendsto (fun t : ℝ => (f t - L) / t ^ (1 - ν)) atTop (𝓝 (a / (1 - ν))) := by
    apply HasDerivAt.lhopital_zero_atTop (f' := f') (g' := fun t => (1 - ν) * t ^ (-ν))
    · filter_upwards [hderiv] with t ht using ht.sub_const L
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hrpow_deriv t ht
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_ne_zero h1_sub_ν_ne (Real.rpow_pos_of_pos ht (-ν)).ne'
    · simpa using hf_tendsto.sub_const L
    · exact hrpow_zero
    · have hdiv : Tendsto (fun t : ℝ => (t ^ ν * f' t) / (1 - ν)) atTop (𝓝 (a / (1 - ν))) :=
        htend.div_const (1 - ν)
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_neg ht.le]
      field_simp [(Real.rpow_pos_of_pos ht ν).ne', h1_sub_ν_ne]
  refine hlhop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hneg : 1 - ν = -(ν - 1) := by ring
  rw [hneg, Real.rpow_neg ht.le, div_inv_eq_mul, mul_comm]

end OMA.P_arxiv_2501_05437

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := OMA.P_arxiv_2501_05437.solution
