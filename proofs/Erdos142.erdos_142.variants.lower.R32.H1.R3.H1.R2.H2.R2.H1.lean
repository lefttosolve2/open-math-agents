import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2

-- Credit: @NathanNT
open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2.H1 := by
  refine ⟨2, by decide, ?_⟩
  intro N t ht A hA hmany
  have ht0 : 0 < t := by linarith
  have cap : (N : ℝ)^2 / t < A.card * (N : ℝ) := by
    refine hmany.trans_le ?_
    have h := card_filter_le (A ×ˢ Icc 1 N)
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have density : (N : ℝ) ≤ t * A.card := by
    by_cases h : N = 0
    · rw [h, Nat.cast_zero]
      positivity
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < N by positivity)
    linarith only [(div_lt_iff₀ ht0).mp cap]
  have sums : (A + A).card ≤ 2 * N := by
    have sub : A + A ⊆ Icc 1 (2 * N) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨_, _⟩ := mem_Icc.mp (hA ha)
      obtain ⟨_, _⟩ := mem_Icc.mp (hA hb)
      exact mem_Icc.mpr (by omega)
    simpa [Nat.card_Icc] using card_le_card sub
  have bound : 2 * (N : ℝ) ≤ t^2 * A.card := by
    have h := mul_le_mul ht density (Nat.cast_nonneg N) ht0.le
    linarith only [h]
  exact ⟨A, Subset.rfl, (div_le_iff₀ (by positivity : 0 < t^2)).mpr
    (by linarith only [bound, Nat.cast_nonneg (α := ℝ) N]),
    le_trans (by exact_mod_cast sums : ((A+A).card : ℝ) ≤ 2 * N) bound⟩
