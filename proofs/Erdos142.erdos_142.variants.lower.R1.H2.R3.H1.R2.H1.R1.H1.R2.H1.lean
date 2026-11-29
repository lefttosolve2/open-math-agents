import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2
-- Credit: @joffewilliam

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2.H1 := by
  intro f g hg N
  have hnn : ∀ i ∈ Finset.Ico 2 N, 0 ≤ |f i| / g i :=
    fun i hi => div_nonneg (abs_nonneg _) (hg i (Finset.mem_Ico.1 hi).1).le
  refine ⟨1 + ∑ i ∈ Finset.Ico 2 N, |f i| / g i, ?_, ?_⟩
  · have := Finset.sum_nonneg hnn
    linarith
  · intro m hm hmN
    have h1 : |f m| / g m ≤ ∑ i ∈ Finset.Ico 2 N, |f i| / g i :=
      Finset.single_le_sum (f := fun i => |f i| / g i) hnn (Finset.mem_Ico.2 ⟨hm, hmN⟩)
    have h2 : |f m| / g m ≤ 1 + ∑ i ∈ Finset.Ico 2 N, |f i| / g i := by linarith
    rw [div_le_iff₀ (hg m hm)] at h2
    exact (le_abs_self _).trans h2
