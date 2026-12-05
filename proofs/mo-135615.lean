import OMAStatements.S_mo_135615
import Mathlib

open MeasureTheory

namespace OMAaux135615

open OMA.S_mo_135615

lemma shift_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (shift a μ) := by
  unfold shift
  exact Measure.isProbabilityMeasure_map (measurable_add_const a).aemeasurable

lemma shift_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (hL2 : MemLp (fun x : ℝ => x) 2 μ) : MemLp (fun x : ℝ => x) 2 (shift a μ) := by
  unfold shift
  refine (memLp_map_measure_iff (g := fun x : ℝ => x) (f := fun x : ℝ => x + a)
    (measurable_id.aestronglyMeasurable) (measurable_add_const a).aemeasurable).2 ?_
  exact hL2.add (memLp_const a)

lemma mean_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (hL2 : MemLp (fun x : ℝ => x) 2 μ) : mean (shift a μ) = mean μ + a := by
  have hint : Integrable (fun x : ℝ => x) μ := hL2.integrable (by norm_num)
  unfold mean shift
  rw [integral_map (measurable_add_const a).aemeasurable (f := fun x => x)
    (measurable_id.aestronglyMeasurable)]
  rw [integral_add hint (integrable_const a)]
  simp

lemma shift_shift (μ : Measure ℝ) (a b : ℝ) : shift b (shift a μ) = shift (a + b) μ := by
  unfold shift
  rw [Measure.map_map (measurable_add_const b) (measurable_add_const a)]
  congr 1
  funext x
  simp [add_assoc]

lemma shift_zero (μ : Measure ℝ) : shift 0 μ = μ := by
  unfold shift
  simp

end OMAaux135615

open OMA.S_mo_135615 OMAaux135615 in
theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  refine ⟨?_, ?_⟩
  · intro μ hP
    obtain ⟨hprob, hL2⟩ := hP
    have := hprob
    have hm : mean (feedback μ) = mean μ + mean μ := mean_shift μ (mean μ) hL2
    refine ⟨⟨shift_prob μ _, shift_memLp μ _ hL2⟩, ?_, ?_, ?_⟩
    · intro a
      rw [mean_shift μ a hL2]
      constructor <;> intro h <;> linarith
    · have h1 : -(mean (feedback μ)) / 2 = -mean μ := by rw [hm]; ring
      rw [h1]
      unfold feedback
      rw [shift_shift, add_neg_cancel, shift_zero]
    · have h2 : mean (shift (-(mean μ) / 2) μ) = mean μ / 2 := by
        rw [mean_shift μ _ hL2]; ring
      unfold feedback
      rw [h2, shift_shift]
      have h3 : -(mean μ) / 2 + mean μ / 2 = 0 := by ring
      rw [h3, shift_zero]
  · intro Ω _ P _ X V hX hV hX2 hV2
    have hXint : Integrable X P := hX2.integrable (by norm_num)
    have hVint : Integrable V P := hV2.integrable (by norm_num)
    have key : (fun t : ℝ => mean (P.map (fun ω => X ω + t * V ω)))
        = fun t => (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      funext t
      unfold mean
      have hmeas : Measurable (fun ω => X ω + t * V ω) := hX.add (hV.const_mul t)
      rw [integral_map (φ := fun ω => X ω + t * V ω) hmeas.aemeasurable (f := fun x => x)
        (measurable_id.aestronglyMeasurable)]
      rw [integral_add hXint (hVint.const_mul t), integral_const_mul]
    rw [key]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P)
