import OMAStatements.S_arxiv_2201_04832
import Mathlib

namespace OMA.PMoment

open MeasureTheory Set

theorem ratio_bounds (f : ℝ → ℝ) (y x : ℝ) (hy : 0 < y)
    (hfpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x) (hfmono : MonotoneOn f (Ioi 0))
    (hx : x ∈ Ioo 0 y) : 0 < f x / f y ∧ f x / f y ≤ 1 := by
  have hfx := hfpos x hx.1
  have hfy := hfpos y hy
  have hle : f x ≤ f y := hfmono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hy) hx.2.le
  exact ⟨div_pos hfx hfy, (div_le_one hfy).mpr hle⟩

end OMA.PMoment

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y α₀ hy hα₀ hfpos hfmono hb hint
  have hr : ∀ x ∈ Set.Ioo 0 y, 0 < f x / f y ∧ f x / f y ≤ 1 :=
    fun x hx => OMA.PMoment.ratio_bounds f y x hy hfpos hfmono hx
  constructor
  · intro α hα β hβ hab
    unfold OMA.S_arxiv_2201_04832.normalizedMoment
    apply MeasureTheory.setIntegral_mono_on (hint β hβ) (hint α hα) measurableSet_Ioo
    intro x hx
    unfold OMA.S_arxiv_2201_04832.momentDensity
    obtain ⟨h1, h2⟩ := hr x hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge h1 h2 hab) (hb x hx)
  · refine ⟨convex_Ioi α₀, ?_⟩
    intro α hα β hβ a c ha hc hac
    have hmem : a * α + c * β ∈ Set.Ioi α₀ := by
      simpa only [smul_eq_mul] using convex_Ioi α₀ hα hβ ha hc hac
    unfold OMA.S_arxiv_2201_04832.normalizedMoment
    simp only [smul_eq_mul]
    have iA : MeasureTheory.Integrable
        (fun x => a * OMA.S_arxiv_2201_04832.momentDensity f b y α x)
        (MeasureTheory.volume.restrict (Set.Ioo 0 y)) :=
      MeasureTheory.Integrable.const_mul (hint α hα) a
    have iC : MeasureTheory.Integrable
        (fun x => c * OMA.S_arxiv_2201_04832.momentDensity f b y β x)
        (MeasureTheory.volume.restrict (Set.Ioo 0 y)) :=
      MeasureTheory.Integrable.const_mul (hint β hβ) c
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add iA iC]
    apply MeasureTheory.setIntegral_mono_on (hint _ hmem) (iA.add iC) measurableSet_Ioo
    intro x hx
    unfold OMA.S_arxiv_2201_04832.momentDensity
    obtain ⟨h1, h2⟩ := hr x hx
    have hconv := (convexOn_rpow_left h1).2 (Set.mem_univ α) (Set.mem_univ β) ha hc hac
    simp only [smul_eq_mul] at hconv
    have hbx := hb x hx
    calc (f x / f y) ^ (a * α + c * β) * b x
        ≤ (a * (f x / f y) ^ α + c * (f x / f y) ^ β) * b x :=
          mul_le_mul_of_nonneg_right hconv hbx
      _ = a * ((f x / f y) ^ α * b x) + c * ((f x / f y) ^ β * b x) := by ring
