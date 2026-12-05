import OMAStatements.S_mo_467391
import Mathlib

/-!
# Proof of Fourier transform and discontinuity of indicator at zero (`mo-467391`)

The indicator function `f = fun x => if x = 0 then 1 else 0` vanishes outside the
Lebesgue-null singleton `{0}`, so its Fourier integral vanishes for every `ξ : ℝ`,
while `f` is discontinuous at `0`.
-/

namespace OMA.P_mo_467391

open MeasureTheory

private lemma solve_main :
    let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
    (∀ ξ : ℝ, (∫ x : ℝ, (f x : ℂ) * Complex.exp (-(ξ * x) * Complex.I)) = 0) ∧
    ¬ Continuous f := by
  intro f
  refine ⟨?_, ?_⟩
  · intro ξ
    have hne_ae : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ a ≠ 0} = ({0} : Set ℝ) := by
        ext a
        simp
      rw [hset]
      exact measure_singleton 0
    exact integral_eq_zero_of_ae (hne_ae.mono fun x hx => by simp [f, hx])
  · intro hcont
    have hf0 : (1 / 2 : ℝ) < f 0 := by
      simp only [f, ↓reduceIte]
      norm_num
    have hnhds : f ⁻¹' Set.Ioi (1 / 2 : ℝ) ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hf0)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hy_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hy : (1 / 2 : ℝ) < f (ε / 2) := hball hy_mem
    have hne : ε / 2 ≠ 0 := ne_of_gt (half_pos hε)
    simp only [f, hne, ↓reduceIte] at hy
    norm_num at hy

end OMA.P_mo_467391

theorem OMA.solution : type_of% @OMA.S_mo_467391.main :=
  OMA.P_mo_467391.solve_main
