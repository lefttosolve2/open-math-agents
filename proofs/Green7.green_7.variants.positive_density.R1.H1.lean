import OMAReductions.R_Green7_green_7_variants_positive_density_R1
import Mathlib

-- READY step Green7.green_7.variants.positive_density.R1.H1 | PR 116039 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Green7_green_7_variants_positive_density_R1.H1 := by
  intro h a ha
  obtain ⟨m, hm, h2⟩ := h a ha
  set S : Set ℕ := Set.range a with hS
  have hI : ∀ N : ℕ, (Set.Iio N).ncard = N := fun N => by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hpd : ∀ N : ℕ, S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N; simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
  have hle1 : ∀ N : ℕ, S.partialDensity Set.univ N ≤ 1 := fun N => Set.partialDensity_le_one _ _ _
  have hba : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => S.partialDensity Set.univ N) :=
    isBoundedUnder_of ⟨1, fun N => hle1 N⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hup : 1 / (m : ℝ) ≤ S.upperDensity := by
    apply Filter.le_limsup_of_frequently_le _ hba
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hN1, hc⟩ := h2 N₀
    refine ⟨N, hN, ?_⟩
    rw [hpd]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hcR : (N : ℝ) ≤ (m : ℝ) * ((S ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hc
    rw [div_le_div_iff₀ hmR hNpos]
    linarith
  exact lt_of_lt_of_le (by positivity) hup
