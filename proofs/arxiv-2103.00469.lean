import OMAStatements.S_arxiv_2103_00469
import Mathlib

namespace OMA.PFrechet

open MeasureTheory

lemma mix_formula {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (m : M) (κ : ℝ) (h0 : 0 < κ) (h1 : κ < 1)
    (hint : ∀ p : M, Integrable (fun x : M ↦ dist x p ^ 2) μ) (p : M) :
    OMA.S_arxiv_2103_00469.frechet (OMA.S_arxiv_2103_00469.mixAt μ m κ) p =
      κ * dist p m ^ 2 + (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p := by
  unfold OMA.S_arxiv_2103_00469.frechet OMA.S_arxiv_2103_00469.mixAt
  have hd : Integrable (fun x : M ↦ dist x p ^ 2) (Measure.dirac m) :=
    integrable_dirac (by simp)
  rw [integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
      ((hint p).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (by linarith), dist_comm]
  simp [smul_eq_mul]

end OMA.PFrechet

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ h0 h1 hint hmin
  have hf := fun p => OMA.PFrechet.mix_formula μ m κ h0 h1 hint p
  refine ⟨hf, ?_, ?_⟩
  · intro p hp
    rw [hf m, hf p]
    have h2 : 0 < dist p m := dist_pos.mpr hp
    have h3 := hmin p hp
    simp only [dist_self]
    have h4 : 0 < κ * dist p m ^ 2 := by positivity
    have h5 : (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ m <
        (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p :=
      mul_lt_mul_of_pos_left h3 (by linarith)
    nlinarith
  · rw [hf m]
    simp
