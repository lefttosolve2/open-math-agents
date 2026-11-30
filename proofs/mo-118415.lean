-- Adapted from lefttosolve2/open-math-agents#68289 (Apache-2.0); modified.
import OMAStatements.S_mo_118415
import Mathlib

open OMA.S_mo_118415

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_118415.main := by
  classical
  intro d n μ _ r
  let ν := Measure.pi (fun _ : Fin n => μ)
  have bound (x : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ s, residual x s ∂ν) ≤ r^2 + (edist x 0)^2 * μ (Metric.eball x r)ᶜ ^ n := by
    let A : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      Set.univ.pi (fun _ => (Metric.eball x r)ᶜ)
    have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ => Metric.isOpen_eball.measurableSet.compl
    calc
      _ ≤ ∫⁻ s, r^2 + A.indicator (fun _ => (edist x 0)^2) s ∂ν := by
        apply lintegral_mono
        intro s
        dsimp only
        by_cases hs : s ∈ A
        · rw [Set.indicator_of_mem hs]
          apply le_trans _ (le_add_self)
          simpa [OMA.S_mo_118415.residual] using (iInf_le (fun c : Fin n → ℝ => edist x (∑ i, c i • s i)^2) (fun _ => 0))
        · rw [Set.indicator_of_notMem hs,add_zero]
          have hi : ∃ i, s i ∈ Metric.eball x r := by
            by_contra! hn
            exact hs (fun j _ => hn j)
          obtain ⟨j,hj⟩ := hi
          have hdist : edist x (s j) ≤ r := by
            rw [edist_comm]; exact (Metric.mem_eball.mp hj).le
          apply le_trans _ (pow_le_pow_left' hdist 2)
          simpa [OMA.S_mo_118415.residual,ite_smul] using
            (iInf_le (fun c : Fin n → ℝ => edist x (∑ i, c i • s i)^2)
              (fun i => if i = j then 1 else 0))
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_const hA]
        simp [ν,A]
  calc
    _ ≤ ∫⁻ x, r^2 + (edist x 0)^2 * μ (Metric.eball x r)ᶜ ^ n ∂μ := lintegral_mono bound
    _ = _ := by rw [lintegral_add_left measurable_const]; simp
