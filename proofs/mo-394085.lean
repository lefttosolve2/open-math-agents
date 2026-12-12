import OMAStatements.S_mo_394085
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_394085
open scoped ENNReal RealInnerProductSpace

private theorem large {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hg : ∀ n, P.map (Z n) = gaussianReal 0 1)
    (hi : iIndepFun Z P) (c : ℝ) : ∀ᵐ ω ∂P, ∃ n, c < Z n ω := by
  let A := fun n => Z n ⁻¹' Ioi c
  have ha (n : ℕ) : MeasurableSet (A n) := hm n measurableSet_Ioi
  have hind : iIndepSet A P := by
    refine (iIndepSet_iff_meas_biInter ha).mpr fun s => ?_
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi s
      (sets := fun _ => Ioi c) fun _ _ => measurableSet_Ioi
  have hp : gaussianReal 0 1 (Ioi c) ≠ 0 := by
    intro hz
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    simp at this
  have he (n : ℕ) : P (A n) = gaussianReal 0 1 (Ioi c) := by
    rw [← hg n, Measure.map_apply (hm n) measurableSet_Ioi]
  have hsum : (∑' n, P (A n)) = ∞ := by
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp
  have hs : ∀ᵐ ω ∂P, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup ha)).mpr
      (measure_limsup_eq_one ha hind hsum)
  exact hs.mono fun ω hω => (mem_limsup_iff_frequently_mem.mp hω).exists

theorem OMA.solution : type_of% @OMA.S_mo_394085.main := by
  intro H Ω _ _ _ P _ G Z e hiso hv he hm hg hi
  have hn (x : H) : ‖G x‖ = ‖x‖ := by
    have h := hiso x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (G x), norm_nonneg x]
  have hI : Isometry G := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
  refine ⟨hI,hI.continuous,?_⟩
  let c := fun m : ℕ => (m:ℝ) + 1
  have hscale (m n : ℕ) : Z ((c m)⁻¹ • e n) =ᵐ[P] fun ω => (c m)⁻¹ * Z (e n) ω := by
    have h := hv ((c m)⁻¹ • e n)
    rw [map_smul] at h
    filter_upwards [h, Lp.coeFn_smul (c m)⁻¹ (G (e n)), hv (e n)] with ω h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hz : Z 0 =ᵐ[P] fun _ => 0 := by
    have h := hv 0
    rw [map_zero] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 P)
  have hl (m : ℕ) := large P (fun n => Z (e n)) hm hg hi (c m)
  filter_upwards [ae_all_iff.mpr hl, ae_all_iff.mpr (fun m => ae_all_iff.mpr (hscale m)), hz]
    with ω hlarge hlin hzero
  intro hcont
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  obtain ⟨m,hm'⟩ := exists_nat_gt δ⁻¹
  obtain ⟨n,hg'⟩ := hlarge m
  have hc : 0 < c m := by unfold c; positivity
  have hs : dist ((c m)⁻¹ • e n) 0 < δ := by
    rw [dist_zero_right, norm_smul, he.1, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc)]
    exact (inv_lt_comm₀ hc hd).mpr (by unfold c; linarith)
  have ho := h hs
  rw [hzero, dist_zero_right, hlin m n, Real.norm_eq_abs] at ho
  have hgt : 1 < (c m)⁻¹ * Z (e n) ω := by
    rw [inv_mul_eq_div, one_lt_div hc]
    exact hg'
  exact (not_lt_of_ge (le_abs_self _)) (ho.trans hgt)
