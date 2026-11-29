import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1

-- Credit: @Oceanswave
/-! Supremum and rational-constant bridge (`Erdos854.erdos_854.parts.ii.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R1.H1 := by
  rintro ⟨D, hD1, hev⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨(1 : ℝ) / (D : ℝ), div_pos one_pos hDpos, ?_⟩
  filter_upwards [hev] with k hk
  have hmax : Erdos854.maxGap (Erdos854.kthPrimorial k) ≤
      D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card := by
    unfold Erdos854.maxGap
    exact Finset.sup_le fun g hg => hk g hg
  have hreal : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (D : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hmax
  rw [one_div_mul_eq_div, div_le_iff₀ hDpos]
  linarith
