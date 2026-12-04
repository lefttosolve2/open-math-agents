import OMAReductions.R_Erdos741_erdos_741_variants_lower_R1
import Mathlib

-- Proof of Erdos741.erdos_741.variants.lower.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos741.erdos_741.variants.lower.R1.H1`

Proves monotonicity of `Set.lowerDensity` with respect to set inclusion, proves that any finite
set $S \subseteq \mathbb{N}$ has `lowerDensity S = 0` (forcing `A.Infinite` whenever
`0 < lowerDensity (A + A)`), and extends any disjoint pair $B_1, B_2 \subseteq A$ to the exact
partition $(B_1, A \setminus B_1)$.
-/

namespace OMA.P_Erdos741_erdos_741_variants_lower_R1_H1

open scoped Pointwise
open Filter Set Erdos741

private lemma partialDensity_nonneg (S : Set ℕ) (n : ℕ) :
    0 ≤ S.partialDensity Set.univ n := by
  simp only [Set.partialDensity]
  positivity

private lemma partialDensity_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    S.partialDensity Set.univ n ≤ T.partialDensity Set.univ n := by
  simp only [Set.partialDensity]
  have hfin : (T ∩ Set.univ ∩ Set.Iio n).Finite :=
    (Set.finite_lt_nat n).subset fun x hx => hx.2
  have hcard : (S ∩ Set.univ ∩ Set.Iio n).ncard ≤ (T ∩ Set.univ ∩ Set.Iio n).ncard :=
    Set.ncard_le_ncard (fun x hx => ⟨⟨hST hx.1.1, hx.1.2⟩, hx.2⟩) hfin
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private lemma lowerDensity_mono {S T : Set ℕ} (hST : S ⊆ T) :
    S.lowerDensity ≤ T.lowerDensity := by
  unfold Set.lowerDensity
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n => partialDensity_mono hST n) ?_ ?_
  · exact Filter.isBoundedUnder_of ⟨0, fun n => partialDensity_nonneg S n⟩
  · exact (Filter.isBoundedUnder_of ⟨1, fun n => Set.partialDensity_le_one T Set.univ n⟩).isCoboundedUnder_ge

private lemma lowerDensity_eq_zero_of_finite {S : Set ℕ} (hS : S.Finite) :
    S.lowerDensity = 0 := by
  have hle : S.lowerDensity ≤ 0 := by
    obtain ⟨M, hM⟩ := hS.bddAbove
    have hbound : ∀ n : ℕ, 0 < n → S.partialDensity Set.univ n ≤ ((M + 1 : ℕ) : ℝ) / (n : ℝ) := by
      intro n _
      simp only [Set.partialDensity]
      have hcard_num : (S ∩ Set.univ ∩ Set.Iio n).ncard ≤ M + 1 := by
        have hsub : S ∩ Set.univ ∩ Set.Iio n ⊆ ↑(Finset.range (M + 1)) := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_range]
          have := hM hx.1.1
          omega
        calc (S ∩ Set.univ ∩ Set.Iio n).ncard
            ≤ (↑(Finset.range (M + 1)) : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = M + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
      have hcard_den : (Set.univ ∩ Set.Iio n).ncard = n := by
        rw [Set.univ_inter]
        have hEq : Set.Iio n = ↑(Finset.range n) := by ext x; simp
        rw [hEq, Set.ncard_coe_finset, Finset.card_range]
      rw [hcard_den]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_num) (by positivity)
    have htend : Tendsto (fun n : ℕ => ((M + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : atTop.liminf (fun n : ℕ => ((M + 1 : ℕ) : ℝ) / (n : ℝ)) = 0 :=
      htend.liminf_eq
    unfold Set.lowerDensity
    rw [← hlim]
    refine Filter.liminf_le_liminf ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using hbound n hn
    · exact Filter.isBoundedUnder_of ⟨0, fun n => partialDensity_nonneg S n⟩
    · exact htend.isBoundedUnder_le.isCoboundedUnder_ge
  exact le_antisymm hle (Set.lowerDensity_nonneg S)

theorem proof : OMA.R_Erdos741_erdos_741_variants_lower_R1.H1 := by
  constructor
  · intro h A _ hpos
    obtain ⟨A₁, A₂, hunion, hdisj, h1, h2⟩ := h A hpos
    refine ⟨A₁, A₂, ?_, ?_, hdisj, h1, h2⟩
    · rw [hunion]; exact Set.subset_union_left
    · rw [hunion]; exact Set.subset_union_right
  · intro h A hpos
    have hinf : A.Infinite := by
      intro hfin
      have hsum_fin : (A + A).Finite := hfin.add hfin
      have h0 := lowerDensity_eq_zero_of_finite hsum_fin
      linarith
    obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, h1, h2⟩ := h A hinf hpos
    refine ⟨B₁, A \ B₁, ?_, disjoint_sdiff_self_right, h1, ?_⟩
    · exact (Set.union_diff_cancel hB₁).symm
    · have hB₂_sub : B₂ ⊆ A \ B₁ := fun x hx =>
        ⟨hB₂ hx, fun hx1 => Set.disjoint_left.mp hdisj hx1 hx⟩
      have hsum_sub : B₂ + B₂ ⊆ (A \ B₁) + (A \ B₁) := Set.add_subset_add hB₂_sub hB₂_sub
      exact lt_of_lt_of_le h2 (lowerDensity_mono hsum_sub)

end OMA.P_Erdos741_erdos_741_variants_lower_R1_H1

theorem OMA.solution : OMA.R_Erdos741_erdos_741_variants_lower_R1.H1 :=
  OMA.P_Erdos741_erdos_741_variants_lower_R1_H1.proof
