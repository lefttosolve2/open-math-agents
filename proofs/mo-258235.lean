import OMAStatements.S_mo_258235
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace OMA.X_mo_258235

open OMA.S_mo_258235

theorem cdf_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : cdf (betaMeasure a b) 1 = 1 := by
  have := isProbabilityMeasureBeta ha hb
  have h1 : betaMeasure a b (Ioi 1) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi (fun x (hx : 1 < x) => betaPDF_eq_zero_of_one_le hx.le)
  have h2 : betaMeasure a b (Iic 1) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic, compl_Iic]; exact h1
  have := ofReal_cdf (betaMeasure a b) 1
  rw [h2] at this
  have h0 := cdf_le_one (betaMeasure a b) 1
  have h3 := (ENNReal.ofReal_eq_one).mp this
  exact h3

theorem mem_one (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 1) :
    (1:ℝ) ∈ {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [cdf_one a b ha hb]; exact ht⟩

theorem q_nonneg (a b t : ℝ) : 0 ≤ quantile a b t := by
  unfold quantile
  rcases Set.eq_empty_or_nonempty {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x} with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h (fun x hx => hx.1.1)

theorem q_le_one (a b t : ℝ) : quantile a b t ≤ 1 := by
  unfold quantile
  rcases Set.eq_empty_or_nonempty {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x} with h | h
  · rw [h, Real.sInf_empty]; norm_num
  · obtain ⟨y, hy⟩ := h
    exact (csInf_le ⟨0, fun x hx => hx.1.1⟩ hy).trans hy.1.2

theorem q_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : MonotoneOn (quantile a b) (Iic 1) := by
  intro t _ t' ht' htt'
  unfold quantile
  apply csInf_le_csInf ⟨0, fun x hx => hx.1.1⟩ ⟨1, mem_one a b t' ha hb ht'⟩
  intro x hx
  exact ⟨hx.1, htt'.trans hx.2⟩

theorem main' : ∀ (a₁ b₁ a₂ b₂ : ℝ) (n : ℕ), 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ → 0 < n →
    let f := fun t => quantile a₁ b₁ t * quantile a₂ b₂ t
    let L := (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n
    let R := (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
    L ≤ (∫ t in (0 : ℝ)..1, f t) ∧ (∫ t in (0 : ℝ)..1, f t) ≤ R ∧ R - L ≤ 1 / n := by
  intro a₁ b₁ a₂ b₂ n ha1 hb1 ha2 hb2 hn f L R
  have hf : MonotoneOn f (Iic 1) := by
    intro x hx y hy hxy
    exact mul_le_mul (q_mono a₁ b₁ ha1 hb1 hx hy hxy) (q_mono a₂ b₂ ha2 hb2 hx hy hxy)
      (q_nonneg _ _ _) (q_nonneg _ _ _)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set g : ℝ → ℝ := fun x => f (x / n) with hg
  have hgm : MonotoneOn g (Icc (0:ℝ) (0 + n)) := by
    intro x hx y hy hxy
    refine hf ?_ ?_ (div_le_div_of_nonneg_right hxy hnR.le)
    · simp only [mem_Iic]; rw [div_le_one hnR]; simpa using hx.2
    · simp only [mem_Iic]; rw [div_le_one hnR]; simpa using hy.2
  have hint : (∫ x in (0:ℝ)..(0 + n), g x) = n * ∫ t in (0:ℝ)..1, f t := by
    simp only [hg, zero_add]
    rw [intervalIntegral.integral_comp_div f hnR.ne', zero_div, div_self hnR.ne', smul_eq_mul]
  have h1 := hgm.sum_le_integral
  have h2 := hgm.integral_le_sum
  rw [hint] at h1 h2
  simp only [hg, zero_add] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [L]; rw [div_le_iff₀ hnR]; linarith
  · simp only [R]; rw [le_div_iff₀ hnR]; push_cast at h2; linarith
  · simp only [L, R]
    rw [← sub_div, div_le_div_iff_of_pos_right hnR]
    have tele := Finset.sum_range_succ_sub_sum (fun i : ℕ => f ((i:ℝ) / n)) (n := n)
    have e1 : (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) = ∑ i ∈ Finset.range (n+1), f ((i:ℝ) / n) - f 0 := by
      rw [Finset.sum_range_succ']; push_cast; simp
    rw [e1, Finset.sum_range_succ]
    have hf1 : f ((n:ℝ) / n) ≤ 1 := by
      simp only [f]
      exact mul_le_one₀ (q_le_one _ _ _) (q_nonneg _ _ _) (q_le_one _ _ _)
    have hf0 : 0 ≤ f 0 := mul_nonneg (q_nonneg _ _ _) (q_nonneg _ _ _)
    linarith

end OMA.X_mo_258235

theorem OMA.solution : type_of% @OMA.S_mo_258235.main := OMA.X_mo_258235.main'
