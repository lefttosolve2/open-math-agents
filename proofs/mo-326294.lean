import OMAStatements.S_mo_326294

open MeasureTheory Filter OMA.S_mo_326294 in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f h₁ hp hf
  obtain ⟨ε,_,hε,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hcompact hsmooth hbound using fun n =>
    hf.exist_eLpNorm_sub_le hp.ne h₁.le (show 0 < ε n from hε n)
  refine ⟨g,fun n => ⟨hcompact n,(hsmooth n).of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top),?_⟩,?_⟩
  · intro k _
    exact ((hcompact n).iteratedFDeriv k).exists_bound_of_continuous
      ((hsmooth n).continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  · have lim : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds lim (fun _ => bot_le)
    intro n
    change eLpNorm (g n - f) p volume ≤ _
    rw [eLpNorm_sub_comm]
    exact hbound n
