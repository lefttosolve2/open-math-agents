import OMAStatements.S_mo_149352

open MeasureTheory
open Set
open scoped ENNReal

namespace OMA.S_mo_149352

lemma cube_oscillation_const_one (n : ℕ) (c : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    (⨍⁻ y, ENNReal.ofReal |(fun _ => (1 : ℝ)) y -
        ⨍ z, (fun _ => (1 : ℝ)) z ∂(volume.restrict (Metric.ball c r))|
      ∂(volume.restrict (Metric.ball c r))) = 0 := by
  have hvolpos : 0 < volume (Metric.ball c r) := by
    rw [Real.volume_pi_ball c hr]
    exact ENNReal.ofReal_pos.mpr (pow_pos (mul_pos zero_lt_two hr) _)
  have hvolne : volume (Metric.ball c r) ≠ ⊤ := by
    rw [Real.volume_pi_ball c hr]
    exact ENNReal.ofReal_ne_top
  have : NeZero (volume (Metric.ball c r)) := ⟨ne_of_gt hvolpos⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvolne.lt_top⟩
  have havg : ⨍ z, (fun _ => (1 : ℝ)) z ∂(volume.restrict (Metric.ball c r)) = 1 :=
    average_const _ _
  rw [havg]
  simp

lemma sharpMaximal_const_one (n : ℕ) (x : Fin n → ℝ) :
    sharpMaximal (fun _ => (1 : ℝ)) x = 0 := by
  unfold sharpMaximal
  simp only [Metric.mem_ball, ENNReal.iSup_eq_zero]
  intro c r hr _hx
  exact cube_oscillation_const_one n c r hr

lemma volume_univ_euclidean_infinite (n : ℕ) (hn : 1 ≤ n) :
    volume (Set.univ : Set (Fin n → ℝ)) = ∞ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact measure_univ_of_isAddLeftInvariant volume

end OMA.S_mo_149352

open OMA.S_mo_149352

theorem OMA.solution : type_of% @OMA.S_mo_149352.main := by
  intro n hn p hp
  refine ⟨fun _ => (1 : ℝ), locallyIntegrable_const (1 : ℝ), ?_, ?_⟩
  · have hppos : 0 < p := lt_trans zero_lt_one hp
    have hfun : (fun x : Fin n → ℝ => sharpMaximal (fun _ => (1 : ℝ)) x ^ p) =
        fun _ => (0 : ℝ≥0∞) := by
      funext x
      rw [sharpMaximal_const_one]
      exact ENNReal.zero_rpow_of_pos hppos
    rw [hfun]
    simp
  · intro hmem
    have hppos : 0 < p := lt_trans zero_lt_one hp
    have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hppos)
    have hpinf : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcases :=
      (memLp_const_iff (μ := (volume : Measure (Fin n → ℝ))) (p := ENNReal.ofReal p)
        (c := (1 : ℝ)) hp0 hpinf).mp hmem
    rcases hcases with hzero | hfinite
    · norm_num at hzero
    · have hvolinf : volume (Set.univ : Set (Fin n → ℝ)) = ∞ :=
        volume_univ_euclidean_infinite n hn
      rw [hvolinf] at hfinite
      exact (lt_irrefl (∞ : ℝ≥0∞)) hfinite
