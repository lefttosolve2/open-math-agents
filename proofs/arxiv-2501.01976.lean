import OMAStatements.S_arxiv_2501_01976
import Mathlib

open Filter Topology MeasureTheory Set

namespace OMA.S_arxiv_2501_01976

lemma cumulative_eq (α γ : ℝ) :
    cumulative α γ = fun t : ℝ => 1 - ((1 + t / γ) ^ α)⁻¹ := by
  funext s
  simp [cumulative, one_div]

lemma hasDerivAt_cumulative (α γ t : ℝ) (hγ : 0 < γ) (hb : 0 < 1 + t / γ) :
    HasDerivAt (cumulative α γ) (density α γ t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t / γ) (1 / γ) t :=
    ((hasDerivAt_id t).div_const γ).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => (1 + t / γ) ^ α)
      ((1 / γ) * α * (1 + t / γ) ^ (α - 1)) t :=
    h1.rpow_const (Or.inl (ne_of_gt hb))
  have hpos : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos hb α
  have h3 : HasDerivAt (fun t : ℝ => 1 - ((1 + t / γ) ^ α)⁻¹)
      (-(-((1 / γ) * α * (1 + t / γ) ^ (α - 1)) / ((1 + t / γ) ^ α) ^ 2)) t :=
    (h2.inv (ne_of_gt hpos)).const_sub 1
  rw [cumulative_eq]
  convert h3 using 1
  unfold density
  have hγ' : γ ≠ 0 := ne_of_gt hγ
  have hb' : 1 + t / γ ≠ 0 := ne_of_gt hb
  have hpos' : (1 + t / γ) ^ α ≠ 0 := ne_of_gt hpos
  rw [Real.rpow_sub hb, Real.rpow_add hb, Real.rpow_one]
  field_simp

lemma tendsto_cumulative (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (cumulative α γ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => 1 + t / γ) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hγ)
  have h2 : Tendsto (fun t : ℝ => (1 + t / γ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp h1
  have h3 : Tendsto (fun t : ℝ => ((1 + t / γ) ^ α)⁻¹) atTop (𝓝 0) :=
    h2.inv_tendsto_atTop
  have h4 : Tendsto (fun t : ℝ => 1 - ((1 + t / γ) ^ α)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h3
  rw [sub_zero] at h4
  rw [cumulative_eq]
  exact h4

end OMA.S_arxiv_2501_01976

open OMA.S_arxiv_2501_01976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _ hγ
  have hb : ∀ t : ℝ, 0 ≤ t → 0 < 1 + t / γ := fun t ht => by positivity
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (cumulative α γ) (density α γ t) t :=
    fun t ht => hasDerivAt_cumulative α γ t hγ (hb t ht)
  have h0 : cumulative α γ 0 = 0 := by simp [cumulative]
  have hlim := tendsto_cumulative α γ hα hγ
  have hint : IntegrableOn (density α γ) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hd x hx)
      (fun x hx => div_nonneg (div_nonneg hα.le hγ.le)
        (Real.rpow_nonneg (hb x (le_of_lt hx)).le _)) hlim
  refine ⟨h0, fun t ht => hd t (le_of_lt ht), hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hd x hx) hint hlim, h0, sub_zero]
