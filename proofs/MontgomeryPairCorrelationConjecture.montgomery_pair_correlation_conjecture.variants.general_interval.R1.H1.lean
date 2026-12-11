import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1

-- Step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R1.H1
-- Credit: @MatEE404
-- Adjacent windows: inclusion-exclusion of zero counts on bounded sets; separated windows:
-- the two layers are disjoint subsets of the outer layer.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.lean (via LTS Wiki)

namespace OMA.MontgomeryGeneralIntervalH1

open MontgomeryPairCorrelationConjecture

theorem finite_support_analyticOrder_riemannZeta {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
  refine hS.finite_riemannZeta_zeros.subset (fun s ⟨hsS, hs_supp⟩ ↦ ⟨hsS, ?_⟩)
  by_contra hnz
  exact hs_supp (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz)

theorem zeroCountOn_riemannZeta_mono {A B : Set ℂ} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B := by
  have hfinB := finite_support_analyticOrder_riemannZeta hB
  have hfinA : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ hAB)
  have hfinDiff : ((B \ A) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  unfold Complex.zeroCountOn
  conv_rhs => rw [hunion]
  rw [finsum_mem_union' disjoint_sdiff_self_right hfinA hfinDiff]
  omega

theorem zeroCountOn_riemannZeta_union_inter {A B : Set ℂ}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Complex.zeroCountOn riemannZeta (A ∪ B) + Complex.zeroCountOn riemannZeta (A ∩ B) =
      Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B := by
  have hfinA := finite_support_analyticOrder_riemannZeta hA
  have hfinB := finite_support_analyticOrder_riemannZeta hB
  unfold Complex.zeroCountOn
  exact finsum_mem_union_inter' hfinA hfinB

theorem criticalStrip_isBounded (T : ℝ) :
    Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨1 + max T 0, fun s ⟨hre, him0, himT⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im s
  have habs_re : |s.re| = 1 / 2 := by rw [hre]; norm_num
  have habs_im : |s.im| = s.im := abs_of_pos him0
  have him_le : s.im ≤ max T 0 := le_trans himT (le_max_left T 0)
  linarith

theorem finite_ordinate_support (T : ℝ) :
    ({γ ∈ Set.Ioc 0 T | zetaCriticalZeroMultiplicity γ ≠ 0}).Finite := by
  let φ : ℝ → ℂ := fun γ ↦ (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have him := congrArg Complex.im h
    simpa [φ] using him
  have hfin_zeros := (criticalStrip_isBounded T).finite_riemannZeta_zeros
  have himg_sub : φ '' {γ ∈ Set.Ioc 0 T | zetaCriticalZeroMultiplicity γ ≠ 0} ⊆
      {s ∈ {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} | riemannZeta s = 0} := by
    rintro s ⟨γ, ⟨hγ_Ioc, hγ_mult⟩, rfl⟩
    refine ⟨⟨by simp [φ], by simpa [φ] using hγ_Ioc⟩, ?_⟩
    by_contra hnz
    exact hγ_mult (zetaCriticalZeroMultiplicity_eq_zero_of_ne_zero hnz)
  exact (hfin_zeros.subset himg_sub).of_finite_image hφ_inj.injOn

theorem finite_mul_ordinate_support (T : ℝ) (g : ℝ → ℕ) :
    (Set.Ioc 0 T ∩
      Function.support (fun γ ↦ zetaCriticalZeroMultiplicity γ * g γ)).Finite := by
  refine (finite_ordinate_support T).subset (fun γ ⟨hγ_Ioc, hγ_supp⟩ ↦ ⟨hγ_Ioc, ?_⟩)
  intro hzero
  apply hγ_supp
  simp [hzero]

theorem finsum_ordinate_le {T : ℝ} {g₁ g₂ : ℝ → ℕ}
    (hle : ∀ γ ∈ Set.Ioc 0 T, g₁ γ ≤ g₂ γ) :
    (∑ᶠ γ ∈ Set.Ioc 0 T, zetaCriticalZeroMultiplicity γ * g₁ γ) ≤
      (∑ᶠ γ ∈ Set.Ioc 0 T, zetaCriticalZeroMultiplicity γ * g₂ γ) := by
  let d : ℝ → ℕ := fun γ ↦ g₂ γ - g₁ γ
  have hfin₁ := finite_mul_ordinate_support T g₁
  have hfin_d := finite_mul_ordinate_support T d
  have heq : (∑ᶠ γ ∈ Set.Ioc 0 T, zetaCriticalZeroMultiplicity γ * g₂ γ) =
      (∑ᶠ γ ∈ Set.Ioc 0 T,
        (zetaCriticalZeroMultiplicity γ * g₁ γ + zetaCriticalZeroMultiplicity γ * d γ)) := by
    refine finsum_mem_congr rfl (fun γ hγ ↦ ?_)
    rw [← mul_add, Nat.add_sub_of_le (hle γ hγ)]
  rw [heq, finsum_mem_add_distrib' hfin₁ hfin_d]
  omega

theorem inclusion_exclusion {T α β γ : ℝ}
    (hT : 1 < T) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    zetaPairCorrelationCount T α γ + zetaPairCorrelationCount T β β =
      zetaPairCorrelationCount T α β + zetaPairCorrelationCount T β γ := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hαβ_div : 2 * Real.pi * α / Real.log T ≤ 2 * Real.pi * β / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ hpi) hlog.le
  have hβγ_div : 2 * Real.pi * β / Real.log T ≤ 2 * Real.pi * γ / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβγ hpi) hlog.le
  unfold zetaPairCorrelationCount
  let S (a b γ₂ : ℝ) : Set ℂ :=
    {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
      2 * Real.pi * a / Real.log T ≤ s.im - γ₂ ∧
      s.im - γ₂ ≤ 2 * Real.pi * b / Real.log T}
  have hS_bdd : ∀ a b γ₂ : ℝ, Bornology.IsBounded (S a b γ₂) := fun a b γ₂ ↦
    (criticalStrip_isBounded T).subset (fun s hs ↦ ⟨hs.1, hs.2.1⟩)
  have hunion : ∀ γ₂ : ℝ, S α β γ₂ ∪ S β γ γ₂ = S α γ γ₂ := by
    intro γ₂
    ext s
    simp only [S, Set.mem_union, Set.mem_setOf]
    constructor
    · rintro (⟨hre, him, h1, h2⟩ | ⟨hre, him, h1, h2⟩)
      · exact ⟨hre, him, h1, h2.trans hβγ_div⟩
      · exact ⟨hre, him, hαβ_div.trans h1, h2⟩
    · rintro ⟨hre, him, h1, h2⟩
      rcases le_total (s.im - γ₂) (2 * Real.pi * β / Real.log T) with hle | hge
      · exact Or.inl ⟨hre, him, h1, hle⟩
      · exact Or.inr ⟨hre, him, hge, h2⟩
  have hinter : ∀ γ₂ : ℝ, S α β γ₂ ∩ S β γ γ₂ = S β β γ₂ := by
    intro γ₂
    ext s
    simp only [S, Set.mem_inter_iff, Set.mem_setOf]
    constructor
    · rintro ⟨⟨hre, him, _, h2⟩, ⟨_, _, h3, _⟩⟩
      exact ⟨hre, him, h3, h2⟩
    · rintro ⟨hre, him, h1, h2⟩
      exact ⟨⟨hre, him, hαβ_div.trans h1, h2⟩, ⟨hre, him, h1, h2.trans hβγ_div⟩⟩
  have hfin_αγ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S α γ γ₂))
  have hfin_ββ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S β β γ₂))
  have hfin_αβ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S α β γ₂))
  have hfin_βγ := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S β γ γ₂))
  change (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S α γ γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S β β γ₂)) =
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S α β γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S β γ γ₂))
  rw [← finsum_mem_add_distrib' hfin_αγ hfin_ββ, ← finsum_mem_add_distrib' hfin_αβ hfin_βγ]
  refine finsum_mem_congr rfl (fun γ₂ _ ↦ ?_)
  rw [← mul_add, ← mul_add, ← hunion γ₂, ← hinter γ₂,
    zeroCountOn_riemannZeta_union_inter (hS_bdd α β γ₂) (hS_bdd β γ γ₂)]

theorem separated {T a b c d : ℝ} (hT : 1 < T) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    zetaPairCorrelationCount T a b + zetaPairCorrelationCount T c d ≤
      zetaPairCorrelationCount T a d := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 < 2 * Real.pi := by positivity
  have hab_div : 2 * Real.pi * a / Real.log T ≤ 2 * Real.pi * b / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hpi.le) hlog.le
  have hbc_div : 2 * Real.pi * b / Real.log T < 2 * Real.pi * c / Real.log T :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbc hpi) hlog
  have hcd_div : 2 * Real.pi * c / Real.log T ≤ 2 * Real.pi * d / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcd hpi.le) hlog.le
  unfold zetaPairCorrelationCount
  let S (a b γ₂ : ℝ) : Set ℂ :=
    {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
      2 * Real.pi * a / Real.log T ≤ s.im - γ₂ ∧
      s.im - γ₂ ≤ 2 * Real.pi * b / Real.log T}
  have hS_bdd : ∀ a b γ₂ : ℝ, Bornology.IsBounded (S a b γ₂) := fun a b γ₂ ↦
    (criticalStrip_isBounded T).subset (fun s hs ↦ ⟨hs.1, hs.2.1⟩)
  have hlayer : ∀ γ₂ : ℝ,
      Complex.zeroCountOn riemannZeta (S a b γ₂) + Complex.zeroCountOn riemannZeta (S c d γ₂) ≤
        Complex.zeroCountOn riemannZeta (S a d γ₂) := by
    intro γ₂
    have hinter : S a b γ₂ ∩ S c d γ₂ = ∅ := by
      ext z
      simp only [S, Set.mem_inter_iff, Set.mem_setOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, h2, _⟩⟩
      linarith
    have hunion_sub : S a b γ₂ ∪ S c d γ₂ ⊆ S a d γ₂ := by
      rintro z (⟨hre, him, hlo, hhi⟩ | ⟨hre, him, hlo, hhi⟩)
      · exact ⟨hre, him, hlo, le_trans hhi (le_trans hbc_div.le hcd_div)⟩
      · exact ⟨hre, him, le_trans (le_trans hab_div hbc_div.le) hlo, hhi⟩
    have hadd := zeroCountOn_riemannZeta_union_inter (hS_bdd a b γ₂) (hS_bdd c d γ₂)
    rw [hinter, Complex.zeroCountOn_empty, add_zero] at hadd
    rw [← hadd]
    exact zeroCountOn_riemannZeta_mono hunion_sub (hS_bdd a d γ₂)
  have hfin_ab := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S a b γ₂))
  have hfin_cd := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S c d γ₂))
  change (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S a b γ₂)) +
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S c d γ₂)) ≤
    (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
      zetaCriticalZeroMultiplicity γ₂ * Complex.zeroCountOn riemannZeta (S a d γ₂))
  rw [← finsum_mem_add_distrib' hfin_ab hfin_cd]
  have hle := finsum_ordinate_le (T := T)
    (g₁ := fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S a b γ₂) +
      Complex.zeroCountOn riemannZeta (S c d γ₂))
    (g₂ := fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S a d γ₂)) (fun γ₂ _ ↦ hlayer γ₂)
  simpa only [mul_add] using hle

end OMA.MontgomeryGeneralIntervalH1

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1.H1 := by
  refine ⟨fun T a b c hT hab hbc ↦ ?_, fun T a b c d hT hab hbc hcd ↦ ?_⟩
  · have h := OMA.MontgomeryGeneralIntervalH1.inclusion_exclusion hT hab hbc
    omega
  · exact OMA.MontgomeryGeneralIntervalH1.separated hT hab hbc hcd
