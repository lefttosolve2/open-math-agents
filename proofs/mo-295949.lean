import OMAStatements.S_mo_295949
import Mathlib

namespace OMA.S_mo_295949.Proof

noncomputable section

private def MSet : Set (Fin 2 → ℂ) :=
  {w | w ≠ 0 ∧ ¬ (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 4 ∧ w 1 = 0)}

private def actFun (g : Circle) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun j => ((g⁻¹ : Circle) : ℂ) * w j

private def muFun (w : Fin 2 → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (((w 0).re ^ 2 + (w 0).im ^ 2) + ((w 1).re ^ 2 + (w 1).im ^ 2))

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma muFun_eq_norm (w : Fin 2 → ℂ) :
    muFun w = (1 / 2 : ℝ) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
  simp only [muFun, norm_sq_eq]

private lemma isOpen_MSet : IsOpen MSet := by
  have h1 : IsOpen {w : Fin 2 → ℂ | w ≠ 0} := isClosed_singleton.isOpen_compl
  have h2 : IsClosed {w : Fin 2 → ℂ | ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 4} :=
    isClosed_eq
      (((continuous_norm.comp (continuous_apply 0)).pow 2).add
        ((continuous_norm.comp (continuous_apply 1)).pow 2))
      continuous_const
  have h3 : IsClosed {w : Fin 2 → ℂ | w 1 = 0} :=
    isClosed_eq (continuous_apply 1) continuous_const
  exact h1.inter (h2.inter h3).isOpen_compl

private lemma mem_MSet_of_snd_ne_zero {w : Fin 2 → ℂ} (h : w 1 ≠ 0) : w ∈ MSet := by
  refine ⟨fun hw => h (by rw [hw]; rfl), fun ⟨_, h0⟩ => h h0⟩

private lemma joinedIn_nonzero_complex (z : ℂ) (hz : z ≠ 0) :
    JoinedIn ({0}ᶜ : Set ℂ) z 1 := by
  by_cases him : z.im ≠ 0
  · refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1, ?_⟩, ?_, ?_⟩, ?_⟩
    · fun_prop
    · simp
    · simp
    · intro t ht0
      change ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1 = 0 at ht0
      have hre : (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1).im = 0 := by
        rw [ht0]; simp
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, zero_mul, mul_zero, add_zero] at hre
      have ht1 : (t : ℝ) = 1 := by
        rcases mul_eq_zero.mp hre with h1 | h2
        · linarith
        · exact absurd h2 him
      rw [ht1] at ht0
      norm_num at ht0
  · push Not at him
    have hre : z.re ≠ 0 := by
      intro h0
      exact hz (Complex.ext h0 him)
    have hseg1 : JoinedIn ({0}ᶜ : Set ℂ) z Complex.I := by
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I, ?_⟩, ?_, ?_⟩, ?_⟩
      · fun_prop
      · simp
      · simp
      · intro t ht0
        change ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I = 0 at ht0
        have h1 : (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I).im = 0 := by
          rw [ht0]; simp
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, him, mul_zero, zero_mul, add_zero, mul_one, zero_add] at h1
        have h2 : (((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I).re = 0 := by
          rw [ht0]; simp
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, him, mul_zero, zero_mul, sub_zero, add_zero] at h2
        rw [h1, sub_zero, one_mul] at h2
        exact hre h2
    have hseg2 : JoinedIn ({0}ᶜ : Set ℂ) Complex.I 1 := by
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1, ?_⟩, ?_, ?_⟩, ?_⟩
      · fun_prop
      · simp
      · simp
      · intro t ht0
        change ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1 = 0 at ht0
        have h1 : (((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1).re = 0 := by
          rw [ht0]; simp
        have h2 : (((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1).im = 0 := by
          rw [ht0]; simp
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add, mul_one] at h1
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one] at h2
        linarith
    exact hseg1.trans hseg2

private lemma joinedIn_MSet_of_snd_ne_zero {w : Fin 2 → ℂ} (hw1 : w 1 ≠ 0) :
    JoinedIn MSet w ![0, 1] := by
  have h1 : JoinedIn MSet w ![0, w 1] := by
    refine ⟨⟨⟨fun t => ![((1 - (t : ℝ) : ℝ) : ℂ) * w 0, w 1], ?_⟩, ?_, ?_⟩, ?_⟩
    · refine continuous_pi fun j => ?_
      fin_cases j <;> dsimp <;> fun_prop
    · ext j; fin_cases j <;> simp
    · ext j; fin_cases j <;> simp
    · intro t
      exact mem_MSet_of_snd_ne_zero hw1
  obtain ⟨γ, hγ⟩ := joinedIn_nonzero_complex (w 1) hw1
  have h2 : JoinedIn MSet ![0, w 1] ![0, 1] := by
    refine ⟨⟨⟨fun t => ![0, γ t], ?_⟩, ?_, ?_⟩, ?_⟩
    · refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact γ.continuous
    · ext j; fin_cases j <;> simp [γ.source]
    · ext j; fin_cases j <;> simp [γ.target]
    · intro t
      exact mem_MSet_of_snd_ne_zero (hγ t)
  exact h1.trans h2

private lemma isConnected_MSet : IsConnected MSet := by
  have hpc : IsPathConnected MSet := by
    refine ⟨![0, 1], mem_MSet_of_snd_ne_zero one_ne_zero, fun w hw => ?_⟩
    by_cases hw1 : w 1 ≠ 0
    · exact (joinedIn_MSet_of_snd_ne_zero hw1).symm
    · push Not at hw1
      have h0 : JoinedIn MSet w ![w 0, 1] := by
        refine ⟨⟨⟨fun t => ![w 0, ((t : ℝ) : ℂ)], ?_⟩, ?_, ?_⟩, ?_⟩
        · refine continuous_pi fun j => ?_
          fin_cases j <;> dsimp <;> fun_prop
        · ext j; fin_cases j <;> simp [hw1]
        · ext j; fin_cases j <;> simp
        · intro t
          change (![w 0, ((t : ℝ) : ℂ)] : Fin 2 → ℂ) ∈ MSet
          by_cases ht : (t : ℝ) = 0
          · have heq : (![w 0, ((t : ℝ) : ℂ)] : Fin 2 → ℂ) = w := by
              ext j; fin_cases j <;> simp [ht, hw1]
            rwa [heq]
          · exact mem_MSet_of_snd_ne_zero (Complex.ofReal_ne_zero.mpr ht)
      exact (h0.trans (joinedIn_MSet_of_snd_ne_zero one_ne_zero)).symm
  exact hpc.isConnected

private def actCLM (g : Circle) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := actFun g
      map_add' := fun u v => by ext j; simp [actFun, mul_add]
      map_smul' := fun r u => by ext j; simp [actFun, Complex.real_smul]; ring }

private lemma actCLM_apply (g : Circle) (w : Fin 2 → ℂ) : actCLM g w = actFun g w :=
  rfl

private lemma hasDerivAt_act_flow (w : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => actFun (Circle.exp t) w) (fun j => -Complex.I * w j) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have hfun : (fun t : ℝ => actFun (Circle.exp t) w j) =
      fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I) * w j := by
    ext t
    simp only [actFun, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => (-(t : ℂ)) * Complex.I) (-Complex.I) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h0.neg.mul_const Complex.I)
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I))
      (Complex.exp (-(0 : ℂ) * Complex.I) * (-Complex.I)) 0 :=
    HasDerivAt.cexp h1
  simpa using h2.mul_const (w j)

private def coordReCLM (j : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j)

private def coordImCLM (j : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j)

private def muDerivCLM (w : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v =>
        ((w 0).re * (v 0).re + (w 0).im * (v 0).im) +
          ((w 1).re * (v 1).re + (w 1).im * (v 1).im)
       map_add' := fun u v => by simp; ring
       map_smul' := fun r v => by
         simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
           Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
           RingHom.id_apply, smul_eq_mul]
         ring } : (Fin 2 → ℂ) →ₗ[ℝ] ℝ)

private lemma hasFDerivAt_muFun (w : Fin 2 → ℂ) :
    HasFDerivAt muFun (muDerivCLM w) w := by
  have hcoord : ∀ j : Fin 2,
      HasFDerivAt (fun x : Fin 2 → ℂ => (x j).re ^ 2 + (x j).im ^ 2)
        ((2 * (w j).re) • coordReCLM j + (2 * (w j).im) • coordImCLM j) w := by
    intro j
    have hre : HasFDerivAt (fun x : Fin 2 → ℂ => (x j).re) (coordReCLM j) w :=
      (coordReCLM j).hasFDerivAt
    have him : HasFDerivAt (fun x : Fin 2 → ℂ => (x j).im) (coordImCLM j) w :=
      (coordImCLM j).hasFDerivAt
    have hre2 := hre.pow 2
    have him2 := him.pow 2
    have hadd := hre2.add him2
    have heq :
        ((2 • (w j).re ^ (2 - 1)) • coordReCLM j +
            (2 • (w j).im ^ (2 - 1)) • coordImCLM j) =
          (2 * (w j).re) • coordReCLM j + (2 * (w j).im) • coordImCLM j := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
      norm_num
    rw [heq] at hadd
    exact hadd
  have hsum : HasFDerivAt muFun
      ((1 / 2 : ℝ) •
        (((2 * (w 0).re) • coordReCLM 0 + (2 * (w 0).im) • coordImCLM 0) +
          ((2 * (w 1).re) • coordReCLM 1 + (2 * (w 1).im) • coordImCLM 1))) w :=
    ((hcoord 0).add (hcoord 1)).const_mul (1 / 2 : ℝ)
  have hclm :
      (1 / 2 : ℝ) •
          (((2 * (w 0).re) • coordReCLM 0 + (2 * (w 0).im) • coordImCLM 0) +
            ((2 * (w 1).re) • coordReCLM 1 + (2 * (w 1).im) • coordImCLM 1)) =
        muDerivCLM w := by
    ext v
    simp only [muDerivCLM, coordReCLM, coordImCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  rwa [hclm] at hsum

private def counterEx : FreeHamiltonianCircleAction 2 where
  M := MSet
  isOpen_M := isOpen_MSet
  isConnected_M := isConnected_MSet
  act := actFun
  act_mem g {w} hw := by
    have hnorm : ∀ j, ‖actFun g w j‖ = ‖w j‖ := fun j => by
      simp [actFun, Circle.norm_coe]
    refine ⟨?_, ?_⟩
    · intro h0
      apply hw.1
      ext j
      have hj := congrFun h0 j
      simp only [actFun, Pi.zero_apply, mul_eq_zero, Circle.coe_ne_zero, false_or] at hj
      exact hj
    · rintro ⟨h4, h1⟩
      apply hw.2
      refine ⟨?_, ?_⟩
      · simpa [hnorm] using h4
      · simp only [actFun, mul_eq_zero, Circle.coe_ne_zero, false_or] at h1
        exact h1
  act_one {w} _ := by
    ext j
    simp [actFun]
  act_mul g h {w} _ := by
    ext j
    simp [actFun]
    ring
  act_free g {w} hw hfix := by
    have hne : ∃ j : Fin 2, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.1 (funext h)
    obtain ⟨j, hj⟩ := hne
    have hmul : ((g⁻¹ : Circle) : ℂ) * w j = 1 * w j := by
      simpa [actFun] using congrFun hfix j
    have hinv : ((g⁻¹ : Circle) : ℂ) = 1 := mul_right_cancel₀ hj hmul
    have hg1 : g⁻¹ = 1 := Circle.coe_eq_one.mp hinv
    simpa using congrArg Inv.inv hg1
  act_smooth_space g := (actCLM g).contDiff.contDiffOn
  act_smooth_flow {w} _ := by
    refine contDiff_pi.mpr fun j => ?_
    have hfun : (fun t : ℝ => actFun (Circle.exp t) w j) =
        fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I) * w j := by
      ext t
      simp only [actFun, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg]
    rw [hfun]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (-(t : ℂ)) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.neg).mul contDiff_const
    exact (Complex.contDiff_exp.comp h1).mul contDiff_const
  act_symplectic g {w} _ u v := by
    have hf : fderiv ℝ (actFun g) w = actCLM g := (actCLM g).hasFDerivAt.fderiv
    rw [hf]
    simp only [stdSympForm, actCLM_apply, actFun, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hunit : (starRingEnd ℂ ((g⁻¹ : Circle) : ℂ)) * ((g⁻¹ : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, inv_inv, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have hprod :
        starRingEnd ℂ ((g⁻¹ : Circle) : ℂ) * starRingEnd ℂ (u j) *
            (((g⁻¹ : Circle) : ℂ) * v j) =
          (starRingEnd ℂ ((g⁻¹ : Circle) : ℂ) * ((g⁻¹ : Circle) : ℂ)) *
            (starRingEnd ℂ (u j) * v j) := by
      ring
    rw [hprod, hunit, one_mul]
  mu := muFun
  mu_smooth := by
    have hre : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℂ => (w j).re) := fun j =>
      (coordReCLM j).contDiff
    have him : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℂ => (w j).im) := fun j =>
      (coordImCLM j).contDiff
    have htot : ContDiff ℝ (⊤ : ℕ∞) muFun :=
      contDiff_const.mul
        ((((hre 0).pow 2).add ((him 0).pow 2)).add (((hre 1).pow 2).add ((him 1).pow 2)))
    exact htot.contDiffOn
  mu_invariant g {w} _ := by
    simp only [muFun_eq_norm, actFun, norm_mul, Circle.norm_coe, one_mul]
  moment_eq {w} _ v := by
    rw [(hasDerivAt_act_flow w).deriv, (hasFDerivAt_muFun w).fderiv]
    simp only [stdSympForm, muDerivCLM, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_neg, Complex.conj_I, neg_neg]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring

private lemma nonempty_red_one : Nonempty (Reduction counterEx 1) := by
  refine ⟨Quotient.mk (levelSetoid counterEx 1) ⟨![1, 1], ?_, ?_⟩⟩
  · exact mem_MSet_of_snd_ne_zero one_ne_zero
  · change muFun ![1, 1] = 1
    simp [muFun]
    norm_num

private lemma nonempty_red_two : Nonempty (Reduction counterEx (2 * 1)) := by
  refine ⟨Quotient.mk (levelSetoid counterEx (2 * 1)) ⟨![0, 2], ?_, ?_⟩⟩
  · exact mem_MSet_of_snd_ne_zero (by norm_num)
  · change muFun ![0, 2] = 2 * 1
    simp [muFun]
    norm_num

private lemma compact_red_one : CompactSpace (Reduction counterEx 1) := by
  have hsub : CompactSpace (LevelSet counterEx 1) := by
    change CompactSpace ↥{w : Fin 2 → ℂ | w ∈ counterEx.M ∧ counterEx.mu w = 1}
    rw [← isCompact_iff_compactSpace]
    have hset : {w : Fin 2 → ℂ | w ∈ counterEx.M ∧ counterEx.mu w = 1} =
        {w : Fin 2 → ℂ | ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 2} := by
      ext w
      change (w ∈ MSet ∧ muFun w = 1) ↔ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 2
      rw [muFun_eq_norm]
      constructor
      · rintro ⟨_, h⟩; linarith
      · intro h
        refine ⟨⟨?_, ?_⟩, by linarith⟩
        · intro h0
          rw [h0] at h
          norm_num at h
        · rintro ⟨h4, _⟩
          linarith
    have hclosed : IsClosed {w : Fin 2 → ℂ | w ∈ counterEx.M ∧ counterEx.mu w = 1} := by
      rw [hset]
      exact isClosed_eq
        (((continuous_norm.comp (continuous_apply 0)).pow 2).add
          ((continuous_norm.comp (continuous_apply 1)).pow 2))
        continuous_const
    have hball : {w : Fin 2 → ℂ | w ∈ counterEx.M ∧ counterEx.mu w = 1} ⊆
        Metric.closedBall (0 : Fin 2 → ℂ) 2 := by
      rw [hset]
      intro w hw
      change ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 2 at hw
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      have hsq : ‖w j‖ ^ 2 ≤ 4 := by
        fin_cases j
        · change ‖w 0‖ ^ 2 ≤ 4
          have : 0 ≤ ‖w 1‖ ^ 2 := sq_nonneg _
          linarith
        · change ‖w 1‖ ^ 2 ≤ 4
          have : 0 ≤ ‖w 0‖ ^ 2 := sq_nonneg _
          linarith
      nlinarith [norm_nonneg (w j)]
    exact (isCompact_closedBall (0 : Fin 2 → ℂ) 2).of_isClosed_subset hclosed hball
  exact Quotient.compactSpace

private lemma not_compact_red_two : ¬ CompactSpace (Reduction counterEx (2 * 1)) := by
  intro hcomp
  let fRaw : LevelSet counterEx (2 * 1) → ℝ := fun w => ‖w.1 0‖ / ‖w.1 1‖
  have hne : ∀ w : LevelSet counterEx (2 * 1), ‖w.1 1‖ ≠ 0 := by
    intro w h0
    have hw1 : w.1 1 = 0 := norm_eq_zero.mp h0
    have hmu : ‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2 = 4 := by
      have hm := w.2.2
      change muFun w.1 = 2 * 1 at hm
      rw [muFun_eq_norm] at hm
      linarith
    exact w.2.1.2 ⟨hmu, hw1⟩
  have hfRaw_cont : Continuous fRaw :=
    (continuous_norm.comp ((continuous_apply 0).comp continuous_subtype_val)).div
      (continuous_norm.comp ((continuous_apply 1).comp continuous_subtype_val))
      hne
  let f : Reduction counterEx (2 * 1) → ℝ :=
    Quotient.lift fRaw fun x y ⟨g, hg⟩ => by
      simp only [fRaw, hg]
      change ‖x.1 0‖ / ‖x.1 1‖ = ‖actFun g x.1 0‖ / ‖actFun g x.1 1‖
      simp [actFun, Circle.norm_coe]
  have hf_cont : Continuous f := hfRaw_cont.quotient_lift _
  have hbdd : BddAbove (Set.range f) := (isCompact_range hf_cont).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  let r : ℝ := max (B + 1) 0
  have hr_nonneg : 0 ≤ r := le_max_right _ _
  have hr_gt : B < r := lt_of_lt_of_le (lt_add_one B) (le_max_left _ _)
  let s : ℝ := Real.sqrt (1 + r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let a : ℝ := 2 / s
  have ha_pos : 0 < a := div_pos (by norm_num) hs_pos
  let w : Fin 2 → ℂ := ![((r * a : ℝ) : ℂ), (a : ℂ)]
  have hw_norm : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 4 := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hs2 : s ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hcalc : (r * a) ^ 2 + a ^ 2 = a ^ 2 * (1 + r ^ 2) := by ring
    rw [hcalc, ← hs2]
    dsimp only [a]
    field_simp [hs_pos.ne']
    ring
  have hw_mem : w ∈ counterEx.M ∧ counterEx.mu w = 2 * 1 := by
    refine ⟨mem_MSet_of_snd_ne_zero ?_, ?_⟩
    · simp [w, ha_pos.ne']
    · change muFun w = 2 * 1
      rw [muFun_eq_norm, hw_norm]
      norm_num
  have hval : f (Quotient.mk (levelSetoid counterEx (2 * 1)) ⟨w, hw_mem⟩) = r := by
    change ‖w 0‖ / ‖w 1‖ = r
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nonneg ha_pos.le),
      abs_of_pos ha_pos]
    exact mul_div_cancel_right₀ r ha_pos.ne'
  have hle : r ≤ B := by
    rw [← hval]
    exact hB ⟨Quotient.mk (levelSetoid counterEx (2 * 1)) ⟨w, hw_mem⟩, rfl⟩
  linarith

end

end OMA.S_mo_295949.Proof

theorem OMA.solution : type_of% @OMA.S_mo_295949.main := by
  intro h
  obtain ⟨e⟩ := h 2 OMA.S_mo_295949.Proof.counterEx 1 2 (by norm_num)
    OMA.S_mo_295949.Proof.nonempty_red_one OMA.S_mo_295949.Proof.nonempty_red_two
  have := OMA.S_mo_295949.Proof.compact_red_one
  exact OMA.S_mo_295949.Proof.not_compact_red_two e.compactSpace
