import OMAStatements.S_mo_326294
import Mathlib

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hp1 hp2 hf
  have key : ∀ n : ℕ, ∃ g : OMA.S_mo_326294.Euclidean d → OMA.S_mo_326294.BallLp d R,
      HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (f - g) p volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    hf.exist_eLpNorm_sub_le hp2.ne hp1.le (by positivity)
  choose g hg1 hg2 hg3 using key
  refine ⟨g, fun n => ⟨hg1 n, (hg2 n).of_le (by decide), ?_⟩, ?_⟩
  · intro k _
    have hc : Continuous (fun x => iteratedFDeriv ℝ k (g n) x) :=
      (hg2 n).continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    exact hc.bounded_above_of_compact_support ((hg1 n).iteratedFDeriv k)
  · have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hg3 n
