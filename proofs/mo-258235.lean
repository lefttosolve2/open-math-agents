import OMAStatements.S_mo_258235
import Mathlib

namespace OMA.S_mo_258235

open MeasureTheory ProbabilityTheory Set

/-- The beta measure gives full mass to `Iic 1`, so its cdf equals one at one. -/
lemma cdf_beta_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : cdf (betaMeasure a b) 1 = 1 := by
  haveI := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real]
  have h0 : betaMeasure a b (Iic 1)ᶜ = 0 := by
    rw [compl_Iic, betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi
      (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx))
  have h1 : betaMeasure a b (Iic 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).1 h0
  simp [Measure.real, h1]

lemma one_mem_quantile_set {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : t ≤ 1) :
    (1 : ℝ) ∈ {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
  ⟨⟨zero_le_one, le_refl _⟩, by rw [cdf_beta_one ha hb]; exact ht⟩

lemma quantile_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : t ≤ 1) :
    quantile a b t ∈ Icc (0 : ℝ) 1 := by
  have hne := one_mem_quantile_set ha hb ht
  constructor
  · exact le_csInf ⟨1, hne⟩ (fun x hx => hx.1.1)
  · exact csInf_le ⟨0, fun x hx => hx.1.1⟩ hne

lemma quantile_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) :
    quantile a b s ≤ quantile a b t := by
  have hne := one_mem_quantile_set ha hb ht
  exact csInf_le_csInf ⟨0, fun x hx => hx.1.1⟩ ⟨1, hne⟩ (fun x hx => ⟨hx.1, hst.trans hx.2⟩)

/-- Left and right Riemann sums with `n` equal steps enclose the integral of a function that is
monotone on the unit interval. -/
lemma riemann_bounds (g : ℝ → ℝ) (hg : MonotoneOn g (Icc 0 1)) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, g ((i : ℝ) / n)) / n ≤ (∫ t in (0 : ℝ)..1, g t) ∧
    (∫ t in (0 : ℝ)..1, g t) ≤ (∑ i ∈ Finset.range n, g (((i : ℝ) + 1) / n)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmono : MonotoneOn (fun x : ℝ => g (x / n)) (Icc (0 : ℝ) (0 + (n : ℕ))) := by
    intro x hx y hy hxy
    apply hg
    · exact ⟨div_nonneg hx.1 hn'.le, by rw [div_le_one hn']; simpa using hx.2⟩
    · exact ⟨div_nonneg hy.1 hn'.le, by rw [div_le_one hn']; simpa using hy.2⟩
    · exact div_le_div_of_nonneg_right hxy hn'.le
  have hint : (∫ x in (0 : ℝ)..(0 + (n : ℕ)), g (x / n)) = n * ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_div (fun t => g t) hn'.ne']
    simp [hn'.ne']
  have h1 := MonotoneOn.sum_le_integral hmono
  have h2 := MonotoneOn.integral_le_sum hmono
  rw [hint] at h1 h2
  constructor
  · rw [div_le_iff₀ hn']
    simpa [mul_comm] using h1
  · rw [le_div_iff₀ hn']
    simpa [mul_comm] using h2

end OMA.S_mo_258235

open OMA.S_mo_258235 in
theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn
  intro f L R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : MonotoneOn f (Set.Icc 0 1) := by
    intro s hs t ht hst
    exact mul_le_mul (quantile_mono ha₁ hb₁ hst ht.2) (quantile_mono ha₂ hb₂ hst ht.2)
      (quantile_mem ha₂ hb₂ hs.2).1 (quantile_mem ha₁ hb₁ ht.2).1
  obtain ⟨h1, h2⟩ := riemann_bounds f hf n hn
  refine ⟨h1, h2, ?_⟩
  have htel : R - L = (f 1 - f 0) / n := by
    have h := Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) / n)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hn'.ne'] at h
    show (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
      - (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n = _
    rw [← sub_div, ← Finset.sum_sub_distrib, h]
  rw [htel]
  have hf1 : f 1 ≤ 1 := by
    have h1 := quantile_mem ha₁ hb₁ (le_refl (1 : ℝ))
    have h2 := quantile_mem ha₂ hb₂ (le_refl (1 : ℝ))
    exact mul_le_one₀ h1.2 h2.1 h2.2
  have hf0 : 0 ≤ f 0 :=
    mul_nonneg (quantile_mem ha₁ hb₁ zero_le_one).1 (quantile_mem ha₂ hb₂ zero_le_one).1
  have hle : f 1 - f 0 ≤ 1 := by linarith
  exact div_le_div_of_nonneg_right hle hn'.le
