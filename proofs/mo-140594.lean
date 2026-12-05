import OMAStatements.S_mo_140594
import Mathlib

namespace OMA.P140594
open OMA.S_mo_140594 MeasureTheory Set Metric Bornology
open scoped ENNReal

theorem loc_add {n : ℕ} (μ ν σ : RadonDifference n) (hp : σ.pos = μ.pos + ν.pos)
    (hn : σ.neg = μ.neg + ν.neg) (B : Set (Space n)) (hB : IsBounded B) :
    σ.localize hB = μ.localize hB + ν.localize hB := by
  have := μ.pos_finite
  have := μ.neg_finite
  have := ν.pos_finite
  have := ν.neg_finite
  have := finiteRestriction μ.pos hB
  have := finiteRestriction μ.neg hB
  have := finiteRestriction ν.pos hB
  have := finiteRestriction ν.neg hB
  simp only [RadonDifference.localize, hp, hn, Measure.restrict_add, Measure.toSignedMeasure_add]
  abel

theorem loc_restrict {n : ℕ} (σ : RadonDifference n) (A B : Set (Space n)) (hA : IsBounded A)
    (hB : IsBounded B) (hAm : MeasurableSet A) (hAB : A ⊆ B) :
    (σ.localize hB).restrict A = σ.localize hA := by
  have := σ.pos_finite
  have := σ.neg_finite
  have := finiteRestriction σ.pos hB
  have := finiteRestriction σ.neg hB
  simp only [RadonDifference.localize, VectorMeasure.restrict_sub,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure (σ.pos.restrict B) A hAm,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure (σ.neg.restrict B) A hAm,
    Measure.restrict_restrict hAm, Set.inter_eq_self_of_subset_left hAB]

end OMA.P140594

open OMA.S_mo_140594 MeasureTheory Set Metric Bornology
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have hpf : IsFiniteMeasureOnCompacts (μ.pos + ν.pos) := by
    have := μ.pos_finite
    have := ν.pos_finite
    exact ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hnf : IsFiniteMeasureOnCompacts (μ.neg + ν.neg) := by
    have := μ.neg_finite
    have := ν.neg_finite
    exact ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  obtain ⟨σ, hσp, hσn⟩ : ∃ σ : RadonDifference n,
      σ.pos = μ.pos + ν.pos ∧ σ.neg = μ.neg + ν.neg := ⟨⟨_, _, hpf, hnf⟩, rfl, rfl⟩
  have h1 := OMA.P140594.loc_add μ ν σ hσp hσn
  have h3 : morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν := by
    unfold morreyNorm
    refine iSup_le fun x => iSup_le fun r => ?_
    rw [h1]
    have hv : (μ.localize (isBounded_ball (x := x) (r := r)) +
        ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) ≤
        (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) +
        (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) := by
      have h := Measure.le_iff'.1 (VectorMeasure.variation_add_le
        (μ := μ.localize (isBounded_ball (x := x) (r := r)))
        (ν := ν.localize (isBounded_ball (x := x) (r := r)))) (ball x r)
      rwa [Measure.add_apply] at h
    calc morreyWeight n p r * (μ.localize (isBounded_ball (x := x) (r := r)) +
          ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
        ≤ morreyWeight n p r *
          ((μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) +
          (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) := by gcongr
      _ = _ := mul_add _ _ _
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine le_trans ?_ (le_iSup _ x)
          exact le_iSup (fun r : {r : ℝ // 0 < r} => morreyWeight n p r *
            (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) r
        · refine le_trans ?_ (le_iSup _ x)
          exact le_iSup (fun r : {r : ℝ // 0 < r} => morreyWeight n p r *
            (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) r
  exact ⟨σ, h1, fun A B hA hB hAm hAB => OMA.P140594.loc_restrict σ A B hA hB hAm hAB, h3,
    lt_of_le_of_lt h3 (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)⟩
