import OMAStatements.S_mo_326294
open MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_326294
namespace OMAAux_S_mo_326294

theorem main_aux : ∀ (d : ℕ) (R : ℝ) (p : ℝ≥0∞) (f : Euclidean d → BallLp d R),
  1 < p → p < ∞ → MemLp f p volume →
    ∃ g : ℕ → Euclidean d → BallLp d R,
      (∀ n, HasCompactSupport (g n) ∧ ContDiff ℝ 2 (g n) ∧
        ∀ k ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ C) ∧
      Tendsto (fun n => eLpNorm (g n - f) p volume) atTop (𝓝 0)  := by
  intro d R p f hp hpt hf
  have step : ∀ n : ℕ, ∃ g : Euclidean d → BallLp d R,
      HasCompactSupport g ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
        eLpNorm (f - g) p volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => MeasureTheory.MemLp.exist_eLpNorm_sub_le hpt.ne hp.le hf Nat.one_div_pos_of_nat
  choose g hc hs hn using step
  refine ⟨g, fun n => ?_, ?_⟩
  · have h2 : ContDiff ℝ 2 (g n) := (hs n).of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨hc n, h2, fun k hk => ?_⟩
    exact ((hc n).iteratedFDeriv k).exists_bound_of_continuous
      (h2.continuous_iteratedFDeriv (by exact_mod_cast hk))
  · have lim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun n => zero_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hn n
end OMAAux_S_mo_326294

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by exact @OMAAux_S_mo_326294.main_aux
