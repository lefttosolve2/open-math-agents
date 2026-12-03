import OMAStatements.S_mo_272682
import Mathlib

namespace W209c
open MeasureTheory ProbabilityTheory Set

lemma memLp_B {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (v : NNReal) (h : P.map Y = gaussianReal 0 v) : MemLp Y 2 P := by
  have h1 : MemLp id 2 (P.map Y) := by rw [h]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).1 h1

lemma int_B {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (v : NNReal) (h : P.map Y = gaussianReal 0 v) : ∫ ω, Y ω ∂P = 0 := by
  have := integral_map (μ := P) (f := id) hY.aemeasurable aestronglyMeasurable_id
  rw [h] at this
  simp only [id] at this
  rw [integral_id_gaussianReal] at this
  exact this.symm

end W209c

open MeasureTheory ProbabilityTheory Set W209c in
theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hLs : ∀ i, MemLp (B i s) 2 P := fun i => memLp_B P _ (hmeas i s) _ (hmarg i s hs)
  have hLt : ∀ i, MemLp (B i t) 2 P := fun i => memLp_B P _ (hmeas i t) _ (hmarg i t ht)
  have hcov : covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [covariance_fun_sum_fun_sum (X := fun i ω => w i s * B i s ω)
      (Y := fun i ω => w i t * B i t ω) (fun i => (hLs i).const_mul _) (fun i => (hLt i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  refine ⟨?_, hcov, ?_⟩
  · show ∫ ω, ∑ i, w i s * B i s ω ∂P = 0
    rw [integral_finsetSum _ fun i _ => ((hLs i).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, int_B P _ (hmeas i s) _ (hmarg i s hs), mul_zero]
  · intro hInd hdiag
    show covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P = _
    rw [hcov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag i]; ring
    · intro j _ hji
      have hI : IndepFun (B i s) (B j t) P :=
        (hInd.indepFun (Ne.symm hji)).comp measurable_fst measurable_snd
      rw [hI.covariance_eq_zero (hLs i) (hLt j), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

