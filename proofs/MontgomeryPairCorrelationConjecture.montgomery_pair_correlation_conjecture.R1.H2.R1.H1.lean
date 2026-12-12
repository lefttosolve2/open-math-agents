import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H2.R1.H1`

Proves disjoint-slice superadditivity of `zetaPairCorrelationCount`: for `1 < T` and `a ≤ r < b`,
the critical-line zero sets corresponding to spacing intervals `[a, r]` and `{b}` are disjoint
subsets of the spacing interval `[a, b]`. Applying `zeroCountOn_riemannZeta_union_inter` and
`zeroCountOn_riemannZeta_mono` fibrewise over each ordinate `γ₂ ∈ (0, T]`, then summing via
`finsum_mem_add_distrib'` and `finsum_ordinate_le`, yields
`count(T, a, r) + count(T, b, b) ≤ count(T, a, b)`.
-/

namespace OMA.MontgomeryPairCorrelationDisjointSliceH1

open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
  (criticalStrip_isBounded finite_mul_ordinate_support finsum_ordinate_le
    zeroCountOn_riemannZeta_mono zeroCountOn_riemannZeta_union_inter)

private lemma disjoint_slice_superadd (T a r b : ℝ) (hT : 1 < T) (har : a ≤ r) (hrb : r < b) :
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T a r +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T b b ≤
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T a b := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 < 2 * Real.pi := by positivity
  have har_div : 2 * Real.pi * a / Real.log T ≤ 2 * Real.pi * r / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left har hpi.le) hlog.le
  have hrb_div : 2 * Real.pi * r / Real.log T < 2 * Real.pi * b / Real.log T :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrb hpi) hlog
  let S (u v γ₂ : ℝ) : Set ℂ :=
    {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
      2 * Real.pi * u / Real.log T ≤ s.im - γ₂ ∧
      s.im - γ₂ ≤ 2 * Real.pi * v / Real.log T}
  have hS_bdd : ∀ u v γ₂ : ℝ, Bornology.IsBounded (S u v γ₂) := fun u v γ₂ ↦
    (criticalStrip_isBounded T).subset (fun s hs ↦ ⟨hs.1, hs.2.1⟩)
  have hzero_empty : Complex.zeroCountOn riemannZeta ∅ = 0 := by
    unfold Complex.zeroCountOn
    simp
  have hptwise (γ₂ : ℝ) :
      Complex.zeroCountOn riemannZeta (S a r γ₂) +
          Complex.zeroCountOn riemannZeta (S b b γ₂) ≤
        Complex.zeroCountOn riemannZeta (S a b γ₂) := by
    have hdisj : S a r γ₂ ∩ S b b γ₂ = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, h2, _⟩⟩
      linarith
    have hsub : S a r γ₂ ∪ S b b γ₂ ⊆ S a b γ₂ := by
      rintro s (⟨hre, him, h1, h2⟩ | ⟨hre, him, h1, h2⟩)
      · exact ⟨hre, him, h1, h2.trans hrb_div.le⟩
      · exact ⟨hre, him, (har_div.trans hrb_div.le).trans h1, h2⟩
    have hadd := zeroCountOn_riemannZeta_union_inter (hS_bdd a r γ₂) (hS_bdd b b γ₂)
    rw [hdisj, hzero_empty, add_zero] at hadd
    rw [← hadd]
    exact zeroCountOn_riemannZeta_mono hsub (hS_bdd a b γ₂)
  unfold MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount
  have hfin_ar :=
    finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S a r γ₂))
  have hfin_bb :=
    finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S b b γ₂))
  change (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S a r γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S b b γ₂)) ≤
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
        Complex.zeroCountOn riemannZeta (S a b γ₂))
  rw [← finsum_mem_add_distrib' hfin_ar hfin_bb]
  have hmerge :
      (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
        (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
            Complex.zeroCountOn riemannZeta (S a r γ₂) +
          MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
            Complex.zeroCountOn riemannZeta (S b b γ₂))) =
      (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          (Complex.zeroCountOn riemannZeta (S a r γ₂) +
            Complex.zeroCountOn riemannZeta (S b b γ₂))) :=
    finsum_mem_congr rfl (fun γ₂ _ ↦ (mul_add _ _ _).symm)
  rw [hmerge]
  exact finsum_ordinate_le (fun γ₂ _ ↦ hptwise γ₂)

end OMA.MontgomeryPairCorrelationDisjointSliceH1

theorem OMA.solution :
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1.H1 :=
  OMA.MontgomeryPairCorrelationDisjointSliceH1.disjoint_slice_superadd
