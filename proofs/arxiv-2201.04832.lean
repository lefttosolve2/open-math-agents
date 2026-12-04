import OMAStatements.S_arxiv_2201_04832
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2201_04832

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y t hy ht hf hm hb hi
  constructor
  · intro u hu v hv huv
    apply setIntegral_mono_on (hi v hv) (hi u hu) measurableSet_Ioo
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hb x hx)
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp
      (div_pos (hf x hx.1) (hf y hy)).le
      ((div_le_one (hf y hy)).2 (hm hx.1 hy hx.2.le)) huv
      (by intro h _; exact False.elim (ne_of_gt (div_pos (hf x hx.1) (hf y hy)) h))
  · refine ⟨convex_Ioi _, ?_⟩
    intro u hu v hv a c ha hc hac
    have hw : a * u + c * v ∈ Ioi t := (convex_Ioi t) hu hv ha hc hac
    unfold normalizedMoment
    have hleft : (∫ x in Ioo 0 y, momentDensity f b y (a • u + c • v) x) ≤
        ∫ x in Ioo 0 y, (a • momentDensity f b y u x + c • momentDensity f b y v x) := by
      apply setIntegral_mono_on (hi _ hw)
        (((hi u hu).smul a).add ((hi v hv).smul c)) measurableSet_Ioo
      intro x hx
      let r : ℝ := f x / f y
      have hr : 0 < r := div_pos (hf x hx.1) (hf y hy)
      change r ^ (a * u + c * v) * b x ≤ a * (r ^ u * b x) + c * (r ^ v * b x)
      rw [show a * (r ^ u * b x) + c * (r ^ v * b x) = (a * r ^ u + c * r ^ v) * b x by ring]
      apply mul_le_mul_of_nonneg_right _ (hb x hx)
      rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
      rw [show Real.log r * (a * u + c * v) = a * (Real.log r * u) + c * (Real.log r * v) by ring]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac
    calc
      _ ≤ ∫ x in Ioo 0 y, (a • momentDensity f b y u x + c • momentDensity f b y v x) := hleft
      _ = a • (∫ x in Ioo 0 y, momentDensity f b y u x) +
          c • (∫ x in Ioo 0 y, momentDensity f b y v x) := by
        rw [MeasureTheory.integral_add]
        · rw [MeasureTheory.integral_smul, MeasureTheory.integral_smul]
        · exact (hi u hu).smul a
        · exact (hi v hv).smul c
