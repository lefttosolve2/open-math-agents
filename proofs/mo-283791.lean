import OMAStatements.S_mo_283791
import Mathlib

namespace OMA.S_mo_283791

open MeasureTheory Set

def T1 : Set (ℝ × ℝ) := regionBetween (fun _ => (1:ℝ) / 2) (fun x => x + 1 / 2) (Ioo 0 (1 / 2))

lemma eqU : triangleCuts = T1 ∪ (Prod.swap ⁻¹' T1) := by
  ext ⟨x, y⟩
  simp only [triangleCuts, T1, regionBetween, mem_setOf_eq, mem_union, mem_preimage, Prod.swap,
    mem_Ioo, mem_Icc]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩, h1, h2, h3⟩; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩, h1, h2, h3⟩; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

lemma vT1 : volume T1 = ENNReal.ofReal (1 / 8) := by
  have hf : IntegrableOn (fun _ : ℝ => (1:ℝ) / 2) (Ioo 0 (1 / 2)) :=
    (continuous_const.integrableOn_Icc (a := 0) (b := 1 / 2)).mono_set Ioo_subset_Icc_self
  have hg : IntegrableOn (fun x : ℝ => x + 1 / 2) (Ioo 0 (1 / 2)) :=
    ((continuous_id.add continuous_const).integrableOn_Icc (a := 0) (b := 1 / 2)).mono_set Ioo_subset_Icc_self
  rw [Measure.volume_eq_prod, T1, volume_regionBetween_eq_integral hf hg
    measurableSet_Ioo (fun x hx => by linarith [hx.1])]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [integral_id]; norm_num

theorem sol : type_of% @OMA.S_mo_283791.main := by
  have hm : MeasurableSet T1 := measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo
  have hdisj : Disjoint T1 (Prod.swap ⁻¹' T1) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨_, h2⟩, h3, _⟩ ⟨⟨_, h5⟩, h6, _⟩
    simp only [Prod.swap] at *
    linarith
  have hs : volume (Prod.swap ⁻¹' T1) = volume T1 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage hm.nullMeasurableSet
  rw [eqU, measure_union hdisj (measurable_swap hm), hs, vT1,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  rw [show (1 / 8 + 1 / 8 : ℝ) = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

end OMA.S_mo_283791

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := OMA.S_mo_283791.sol
