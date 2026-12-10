import OMAStatements.S_mo_470397

-- Problem: Torsion in terms of parallel transport
-- Upstream: formal-conjectures statements/mo-470397.lean:0 (declaration OMA.S_mo_470397.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo470397Proof

open OMA.S_mo_470397 MeasureTheory Filter Topology

/-! ### Part 1: Global existence via Peano–Baker series -/

private noncomputable def pbTerm {n : ℕ} (A : ℝ → End n) : ℕ → ℝ → End n
  | 0, _ => ContinuousLinearMap.id ℝ (E n)
  | k + 1, t => ∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u)

private lemma pbTerm_continuous {n : ℕ} {A : ℝ → End n} (hA : Continuous A) :
    ∀ k : ℕ, Continuous (pbTerm A k)
  | 0 => continuous_const
  | k + 1 => by
    have hcomp : Continuous (fun u => (pbTerm A k u).comp (A u)) :=
      ContinuousLinearMap.compL ℝ (E n) (E n) (E n) |>.continuous₂.comp
        ((pbTerm_continuous hA k).prodMk hA)
    exact intervalIntegral.continuous_primitive (fun a b => hcomp.intervalIntegrable a b) 0

private lemma integral_abs_pow_nonneg {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, |u| ^ k = t ^ (k + 1) / (k + 1 : ℝ) := by
  have hcongr : Set.EqOn (fun u : ℝ => |u| ^ k) (fun u : ℝ => u ^ k) (Set.uIcc 0 t) := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    dsimp only
    rw [abs_of_nonneg hu.1]
  rw [intervalIntegral.integral_congr hcongr, integral_pow]
  simp

private lemma integral_abs_pow_nonpos {k : ℕ} {t : ℝ} (ht : t ≤ 0) :
    ∫ u in t..(0 : ℝ), |u| ^ k = (-t) ^ (k + 1) / (k + 1 : ℝ) := by
  have hcongr : Set.EqOn (fun u : ℝ => |u| ^ k) (fun u : ℝ => (-u) ^ k) (Set.uIcc t 0) := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    dsimp only
    rw [abs_of_nonpos hu.2]
  rw [intervalIntegral.integral_congr hcongr]
  have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => u ^ k) (a := t) (b := 0)
  rw [neg_zero] at hsub
  rw [hsub, integral_pow]
  simp

private lemma pbTerm_norm_le {n : ℕ} {A : ℝ → End n} (hA : Continuous A)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hAM : ∀ u ∈ Set.Icc (-R) R, ‖A u‖ ≤ M) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc (-R) R,
      ‖pbTerm A k t‖ ≤ ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * |t|) ^ k / (k.factorial : ℝ)
  | 0, t, _ => by simp [pbTerm]
  | k + 1, t, ht => by
    have hcont_k : Continuous (pbTerm A k) := pbTerm_continuous hA k
    have hcont_prod : Continuous (fun u => (pbTerm A k u).comp (A u)) :=
      (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp (hcont_k.prodMk hA)
    have hpoint : ∀ u ∈ Set.Icc (-R) R,
        ‖(pbTerm A k u).comp (A u)‖ ≤
          (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k := by
      intro u hu
      have h1 : ‖(pbTerm A k u).comp (A u)‖ ≤ ‖pbTerm A k u‖ * ‖A u‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h2 := pbTerm_norm_le hA hR hM hAM k u hu
      have h3 := hAM u hu
      have h4 : ‖pbTerm A k u‖ * ‖A u‖ ≤
          (‖ContinuousLinearMap.id ℝ (E n)‖ * (M * |u|) ^ k / (k.factorial : ℝ)) * M :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      calc ‖(pbTerm A k u).comp (A u)‖
          ≤ (‖ContinuousLinearMap.id ℝ (E n)‖ * (M * |u|) ^ k / (k.factorial : ℝ)) * M :=
            le_trans h1 h4
        _ = (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k := by
            rw [mul_pow, pow_succ]
            ring
    have hC_int : ∀ a b : ℝ, IntervalIntegrable
        (fun u : ℝ => (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k)
        volume a b := fun a b =>
      (continuous_const.mul (continuous_abs.pow k)).intervalIntegrable a b
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * (k + 1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rcases le_total 0 t with ht0 | ht0
    · have hsub : Set.Ioc 0 t ⊆ Set.Icc (-R) R := fun u hu => ⟨by linarith [hu.1], le_trans hu.2 ht.2⟩
      have hnorm : ‖∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u)‖ ≤
          ∫ u in (0 : ℝ)..t,
            (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k :=
        intervalIntegral.norm_integral_le_of_norm_le ht0
          (ae_of_all _ fun u hu => hpoint u (hsub hu)) (hC_int 0 t)
      rw [pbTerm]
      calc ‖∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u)‖
          ≤ ∫ u in (0 : ℝ)..t,
              (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k := hnorm
        _ = (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) *
              ∫ u in (0 : ℝ)..t, |u| ^ k := intervalIntegral.integral_const_mul _ _
        _ = (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) *
              (t ^ (k + 1) / (k + 1 : ℝ)) := by rw [integral_abs_pow_nonneg ht0]
        _ = ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [abs_of_nonneg ht0, mul_pow, hfac, div_mul_div_comm]
            ring
    · have hsub : Set.Ioc t 0 ⊆ Set.Icc (-R) R := fun u hu => ⟨le_trans ht.1 (le_of_lt hu.1), by linarith [hu.2]⟩
      have hnorm : ‖∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u)‖ ≤
          ∫ u in t..(0 : ℝ),
            (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k := by
        rw [intervalIntegral.integral_symm, norm_neg]
        exact intervalIntegral.norm_integral_le_of_norm_le ht0
          (ae_of_all _ fun u hu => hpoint u (hsub hu)) (hC_int t 0)
      rw [pbTerm]
      calc ‖∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u)‖
          ≤ ∫ u in t..(0 : ℝ),
              (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) * |u| ^ k := hnorm
        _ = (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) *
              ∫ u in t..(0 : ℝ), |u| ^ k := intervalIntegral.integral_const_mul _ _
        _ = (‖ContinuousLinearMap.id ℝ (E n)‖ * M ^ (k + 1) / (k.factorial : ℝ)) *
              ((-t) ^ (k + 1) / (k + 1 : ℝ)) := by rw [integral_abs_pow_nonpos ht0]
        _ = ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [abs_of_nonpos ht0, mul_pow, hfac, div_mul_div_comm]
            ring

private lemma exists_linear_ode {n : ℕ} (A : ℝ → End n) (hA : Continuous A) :
    ∃ Q : ℝ → End n, Q 0 = ContinuousLinearMap.id ℝ (E n) ∧
      ∀ t : ℝ, HasDerivAt Q ((Q t).comp (A t)) t := by
  let Q : ℝ → End n := fun t => ∑' k : ℕ, pbTerm A k t
  have hbound_on : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ (∀ u ∈ Set.Icc (-R) R, ‖A u‖ ≤ M) ∧
      Summable (fun k : ℕ => ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * R) ^ k / (k.factorial : ℝ)) ∧
      ∀ k : ℕ, ∀ t ∈ Set.Icc (-R) R,
        ‖pbTerm A k t‖ ≤ ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * R) ^ k / (k.factorial : ℝ) := by
    intro R hR
    obtain ⟨t₀, _, hmaxA⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (-R) R)
      ⟨0, ⟨by linarith, hR⟩⟩ hA.norm.continuousOn
    let M : ℝ := ‖A t₀‖
    have hM : 0 ≤ M := norm_nonneg _
    have hAM : ∀ u ∈ Set.Icc (-R) R, ‖A u‖ ≤ M := fun u hu => hmaxA hu
    have hsum : Summable (fun k : ℕ => ‖ContinuousLinearMap.id ℝ (E n)‖ * (M * R) ^ k / (k.factorial : ℝ)) := by
      have h1 := (Real.summable_pow_div_factorial (M * R)).mul_left ‖ContinuousLinearMap.id ℝ (E n)‖
      simpa [mul_div_assoc] using h1
    refine ⟨M, hM, hAM, hsum, fun k t ht => ?_⟩
    have h1 := pbTerm_norm_le hA hR hM hAM k t ht
    have htR : |t| ≤ R := abs_le.mpr ht
    have hpow : (M * |t|) ^ k ≤ (M * R) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htR hM) k
    exact le_trans h1 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity))
  have hsummable : ∀ t : ℝ, Summable (fun k : ℕ => pbTerm A k t) := by
    intro t
    obtain ⟨M, _, _, hsum, hle⟩ := hbound_on |t| (abs_nonneg t)
    exact Summable.of_norm_bounded hsum (fun k => hle k t (abs_le.mp le_rfl))
  have hQ0 : Q 0 = ContinuousLinearMap.id ℝ (E n) := by
    dsimp [Q]
    rw [tsum_eq_single 0]
    · rfl
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp [pbTerm]
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let R : ℝ := |t₀| + 1
    obtain ⟨M, _, _, hsum, hle⟩ := hbound_on R (by positivity)
    have hcontOn : ContinuousOn Q (Set.Icc (-R) R) := by
      refine continuousOn_tsum (fun k => (pbTerm_continuous hA k).continuousOn) hsum
        (fun k t ht => hle k t ht)
    have hmem : Set.Icc (-R) R ∈ 𝓝 t₀ :=
      Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀])
    exact hcontOn.continuousAt hmem
  have hQ_int : ∀ t : ℝ, Q t = ContinuousLinearMap.id ℝ (E n) + ∫ u in (0 : ℝ)..t, (Q u).comp (A u) := by
    intro t
    let R : ℝ := |t| + 1
    obtain ⟨M, hM, hAM, hsum, hle⟩ := hbound_on R (by positivity)
    have hsub : ∀ u, u ∈ Set.uIoc 0 t → u ∈ Set.Icc (-R) R := by
      intro u hu
      have hu' := Set.uIoc_subset_uIcc hu
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIcc_of_le ht0] at hu'
        exact ⟨by linarith [hu'.1, abs_nonneg t], by linarith [hu'.2, le_abs_self t]⟩
      · rw [Set.uIcc_of_ge ht0] at hu'
        exact ⟨by linarith [hu'.1, neg_abs_le t], by linarith [hu'.2, abs_nonneg t]⟩
    have hbound_sum : Summable (fun k : ℕ =>
        (‖ContinuousLinearMap.id ℝ (E n)‖ * (M * R) ^ k / (k.factorial : ℝ)) * M) :=
      hsum.mul_right M
    have hhasSum_int : HasSum (fun k : ℕ => ∫ u in (0 : ℝ)..t, (pbTerm A k u).comp (A u))
        (∫ u in (0 : ℝ)..t, (Q u).comp (A u)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => (‖ContinuousLinearMap.id ℝ (E n)‖ * (M * R) ^ k / (k.factorial : ℝ)) * M)
        (fun k => ((ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp
          ((pbTerm_continuous hA k).prodMk hA)).aestronglyMeasurable)
        (fun k => ae_of_all _ fun u hu => by
          have huR := hsub u hu
          exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
            (mul_le_mul (hle k u huR) (hAM u huR) (norm_nonneg _) (by positivity)))
        (ae_of_all _ fun _ _ => hbound_sum)
        intervalIntegrable_const
        (ae_of_all _ fun u _ => by
          let L : End n →L[ℝ] End n := (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).flip (A u)
          exact (hsummable u).hasSum.map L L.continuous)
    have hhasSum_shift : HasSum (fun k : ℕ => pbTerm A (k + 1) t)
        (Q t - ContinuousLinearMap.id ℝ (E n)) := by
      have h1 : HasSum (fun k : ℕ => pbTerm A (k + 1) t)
          (Q t - ∑ i ∈ Finset.range 1, pbTerm A i t) :=
        (hasSum_nat_add_iff' 1).mpr (hsummable t).hasSum
      simpa [Finset.sum_range_one, pbTerm] using h1
    have heq : Q t - ContinuousLinearMap.id ℝ (E n) = ∫ u in (0 : ℝ)..t, (Q u).comp (A u) :=
      hhasSum_shift.unique hhasSum_int
    exact eq_add_of_sub_eq' heq
  refine ⟨Q, hQ0, fun t => ?_⟩
  have hcomp_cont : Continuous (fun u => (Q u).comp (A u)) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp (hQ_cont.prodMk hA)
  have hderiv : HasDerivAt (fun x => ContinuousLinearMap.id ℝ (E n) + ∫ u in (0 : ℝ)..x, (Q u).comp (A u))
      ((Q t).comp (A t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcomp_cont.intervalIntegrable 0 t)
      (hcomp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hcomp_cont.continuousAt).const_add
        (ContinuousLinearMap.id ℝ (E n))
  have hfun : Q = fun x => ContinuousLinearMap.id ℝ (E n) + ∫ u in (0 : ℝ)..x, (Q u).comp (A u) :=
    funext hQ_int
  rwa [← hfun] at hderiv

/-! ### Part 2: Second-order Taylor expansion and torsion formula -/

private lemma integral_torsion_eq {n : ℕ} (Γ : Connection n) (p : E n) (γ : ℝ → E n)
    (hγ : ContDiff ℝ 2 γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0) :
    ∫ t in (0 : ℝ)..1, Γ p (γ t) (deriv γ t) =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t) := by
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by norm_num) t).hasDerivAt
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun u => Γ p (γ u) (γ u))
        (Γ p (γ t) (deriv γ t) + Γ p (deriv γ t) (γ t)) t := by
    intro t
    have h1 : HasDerivAt (fun u => Γ p (γ u)) (Γ p (deriv γ t)) t :=
      (Γ p).hasFDerivAt.comp_hasDerivAt t (hγ_diff t)
    simpa [add_comm] using h1.clm_apply (hγ_diff t)
  have hcont1 : Continuous (fun t => Γ p (γ t) (deriv γ t)) :=
    ((Γ p).continuous.comp hγ_cont).clm_apply hγ'_cont
  have hcont2 : Continuous (fun t => Γ p (deriv γ t) (γ t)) :=
    ((Γ p).continuous.comp hγ'_cont).clm_apply hγ_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg_deriv t) ((hcont1.add hcont2).intervalIntegrable 0 1)
  have hzero : ∫ t in (0 : ℝ)..1, (Γ p (γ t) (deriv γ t) + Γ p (deriv γ t) (γ t)) = 0 := by
    rw [hftc, hγ0, hγ1]
    simp
  have hadd : ∫ t in (0 : ℝ)..1, (Γ p (γ t) (deriv γ t) + Γ p (deriv γ t) (γ t)) =
      (∫ t in (0 : ℝ)..1, Γ p (γ t) (deriv γ t)) +
      (∫ t in (0 : ℝ)..1, Γ p (deriv γ t) (γ t)) :=
    intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)
  have hsub : ∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t) =
      (∫ t in (0 : ℝ)..1, Γ p (γ t) (deriv γ t)) -
      (∫ t in (0 : ℝ)..1, Γ p (deriv γ t) (γ t)) :=
    intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)
  set I₁ := ∫ t in (0 : ℝ)..1, Γ p (γ t) (deriv γ t)
  set I₂ := ∫ t in (0 : ℝ)..1, Γ p (deriv γ t) (γ t)
  have hI2 : I₂ = -I₁ := eq_neg_of_add_eq_zero_right (hadd.symm.trans hzero)
  rw [hsub, hI2, sub_neg_eq_add, ← two_smul ℝ I₁, smul_smul]
  norm_num

private lemma development_bound_step {n : ℕ} (Γ : Connection n) (p : E n) (γ : ℝ → E n)
    (hΓ : ContDiff ℝ 1 Γ) (hγ : ContDiff ℝ 2 γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0)
    {Mγ Mγ' MΓ LΓ C₁ C₂ C δ : ℝ}
    (hMγ_nn : 0 ≤ Mγ) (hMγ'_nn : 0 ≤ Mγ') (hMΓ_nn : 0 ≤ MΓ) (hLΓ_nn : 0 ≤ LΓ)
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hMγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ Mγ)
    (hMγ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ Mγ')
    (hMΓ : ∀ x ∈ Metric.closedBall p (Mγ + 1), ‖Γ x‖ ≤ MΓ)
    (hΓ_lip : ∀ x ∈ Metric.closedBall p (Mγ + 1), ‖Γ x - Γ p‖ ≤ LΓ * ‖x - p‖)
    (hC₁_def : C₁ = MΓ * Mγ') (hC₂_def : C₂ = 2 * C₁ ^ 2 + LΓ * Mγ * Mγ')
    (hC_def : C = C₂ * Mγ' + 1) (hδ_le1 : δ ≤ 1) (hC₁δ : C₁ * δ ≤ 1 / 2)
    (s : ℝ) (Q : ℝ → End n) (hs : |s| < δ) (hQ : inverseTransport Γ p γ s Q) :
    ‖development γ s Q -
      (s ^ 2 / 2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t))‖
      ≤ C * |s| ^ 3 := by
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by norm_num) t).hasDerivAt
  obtain ⟨hQ0, hQderiv⟩ := hQ
  have hQ_cont : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQderiv t).continuousAt
  let A : ℝ → End n := fun t => Γ (p + s • γ t) (s • deriv γ t)
  have hA_cont : Continuous A :=
    (hΓ.continuous.comp ((hγ_cont.const_smul s).const_add p)).clm_apply (hγ'_cont.const_smul s)
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + s • γ t ∈ Metric.closedBall p (Mγ + 1) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |s| ≤ 1 := le_trans (le_of_lt hs) hδ_le1
    have h2 : |s| * ‖γ t‖ ≤ 1 * Mγ := mul_le_mul h1 (hMγ t ht) (norm_nonneg _) zero_le_one
    linarith
  have hA_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖A t‖ ≤ C₁ * |s| := by
    intro t ht
    have h1 : ‖A t‖ ≤ ‖Γ (p + s • γ t)‖ * ‖s • deriv γ t‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖Γ (p + s • γ t)‖ ≤ MΓ := hMΓ _ (hball t ht)
    have h3 : ‖s • deriv γ t‖ ≤ |s| * Mγ' := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMγ' t ht) (abs_nonneg s)
    calc ‖A t‖ ≤ MΓ * (|s| * Mγ') := le_trans h1 (mul_le_mul h2 h3 (norm_nonneg _) hMΓ_nn)
      _ = C₁ * |s| := by rw [hC₁_def]; ring
  have hQ_int : ∀ t : ℝ, Q t - ContinuousLinearMap.id ℝ (E n) = ∫ u in (0 : ℝ)..t, (Q u).comp (A u) := by
    intro t
    have hcomp_cont : Continuous (fun u => (Q u).comp (A u)) :=
      (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp (hQ_cont.prodMk hA_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hQderiv u) (hcomp_cont.intervalIntegrable 0 t)
    rw [hQ0] at hftc
    exact hftc.symm
  -- Step 1: Uniform bound ‖Q t‖ ≤ 2 on [0, 1]
  have hQ_le2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Q t‖ ≤ 2 := by
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (continuous_norm.comp hQ_cont).continuousOn
    set M := ‖Q t₀‖
    have hleM : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖Q u‖ ≤ M := fun u hu => hmax hu
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hsub_t₀ : ‖Q t₀ - ContinuousLinearMap.id ℝ (E n)‖ ≤ M * (C₁ * |s|) := by
      rw [hQ_int t₀]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => (Q u).comp (A u)) (a := 0) (b := t₀)
        (C := M * (C₁ * |s|)) fun u hu => by
          have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le ht₀.1] at hu
            exact ⟨le_of_lt hu.1, le_trans hu.2 ht₀.2⟩
          exact le_trans (ContinuousLinearMap.opNorm_comp_le (Q u) (A u))
            (mul_le_mul (hleM u hu') (hA_norm u hu') (norm_nonneg _) hM_nn)
      have ht₀_abs : |t₀ - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg ht₀.1]
        exact ht₀.2
      calc ‖∫ u in (0 : ℝ)..t₀, (Q u).comp (A u)‖
          ≤ M * (C₁ * |s|) * |t₀ - 0| := h1
        _ ≤ M * (C₁ * |s|) * 1 := mul_le_mul_of_nonneg_left ht₀_abs (by positivity)
        _ = M * (C₁ * |s|) := mul_one _
    have hCs : C₁ * |s| ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (le_of_lt hs) hC₁_nn) hC₁δ
    have hid_le : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hM_le : M ≤ 1 + (1 / 2) * M := by
      have htri : M ≤ ‖ContinuousLinearMap.id ℝ (E n)‖ + ‖Q t₀ - ContinuousLinearMap.id ℝ (E n)‖ := by
        have : Q t₀ = ContinuousLinearMap.id ℝ (E n) + (Q t₀ - ContinuousLinearMap.id ℝ (E n)) := by abel
        calc M = ‖Q t₀‖ := rfl
          _ ≤ ‖ContinuousLinearMap.id ℝ (E n)‖ + ‖Q t₀ - ContinuousLinearMap.id ℝ (E n)‖ := by
              conv_lhs => rw [this]
              exact norm_add_le _ _
      have h2 : M * (C₁ * |s|) ≤ (1 / 2) * M := by nlinarith
      linarith
    intro t ht
    linarith [hleM t ht]
  -- Step 2: ‖Q t - I‖ ≤ 2 * C₁ * |s| on [0, 1]
  have hQ_sub_I : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Q t - ContinuousLinearMap.id ℝ (E n)‖ ≤ 2 * C₁ * |s| := by
    intro t ht
    rw [hQ_int t]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => (Q u).comp (A u)) (a := 0) (b := t)
      (C := 2 * (C₁ * |s|)) fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le ht.1] at hu
          exact ⟨le_of_lt hu.1, le_trans hu.2 ht.2⟩
        exact le_trans (ContinuousLinearMap.opNorm_comp_le (Q u) (A u))
          (mul_le_mul (hQ_le2 u hu') (hA_norm u hu') (norm_nonneg _) zero_le_two)
    have ht_abs : |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    calc ‖∫ u in (0 : ℝ)..t, (Q u).comp (A u)‖
        ≤ 2 * (C₁ * |s|) * |t - 0| := h1
      _ ≤ 2 * (C₁ * |s|) * 1 := mul_le_mul_of_nonneg_left ht_abs (by positivity)
      _ = 2 * C₁ * |s| := by ring
  -- Step 3: ‖Q t - I - s • Γ p (γ t)‖ ≤ C₂ * |s|^2 on [0, 1]
  let Rfun : ℝ → End n := fun t => Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)
  let Rrhs : ℝ → End n := fun t =>
    (Q t - ContinuousLinearMap.id ℝ (E n)).comp (A t) + (A t - Γ p (s • deriv γ t))
  have hR_deriv : ∀ t : ℝ, HasDerivAt Rfun (Rrhs t) t := by
    intro t
    have h1 : HasDerivAt (fun u => Q u - ContinuousLinearMap.id ℝ (E n)) ((Q t).comp (A t)) t :=
      (hQderiv t).sub_const _
    have h2 : HasDerivAt (fun u => s • Γ p (γ u)) (s • Γ p (deriv γ t)) t :=
      ((Γ p).hasFDerivAt.comp_hasDerivAt t (hγ_diff t)).const_smul s
    have h3 := h1.sub h2
    have heq : (Q t).comp (A t) - s • Γ p (deriv γ t) = Rrhs t := by
      apply ContinuousLinearMap.ext; intro v
      simp only [Rrhs, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, map_smul]
      abel
    rwa [heq] at h3
  have hR_cont : Continuous Rrhs := by
    have hc1 : Continuous (fun u => (Q u - ContinuousLinearMap.id ℝ (E n)).comp (A u)) :=
      (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp
        ((hQ_cont.sub continuous_const).prodMk hA_cont)
    have hc2 : Continuous (fun u => A u - Γ p (s • deriv γ u)) :=
      hA_cont.sub ((Γ p).continuous.comp (hγ'_cont.const_smul s))
    exact hc1.add hc2
  have hR_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Rfun t‖ ≤ C₂ * |s| ^ 2 := by
    intro t ht
    have hR0 : Rfun 0 = 0 := by
      ext v
      simp [Rfun, hQ0, hγ0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hR_deriv u) (hR_cont.intervalIntegrable 0 t)
    rw [hR0, sub_zero] at hftc
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := C₂ * |s| ^ 2) fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le ht.1] at hu
          exact ⟨le_of_lt hu.1, le_trans hu.2 ht.2⟩
        have hb1 : ‖(Q u - ContinuousLinearMap.id ℝ (E n)).comp (A u)‖ ≤ 2 * C₁ ^ 2 * |s| ^ 2 := by
          calc ‖(Q u - ContinuousLinearMap.id ℝ (E n)).comp (A u)‖
              ≤ ‖Q u - ContinuousLinearMap.id ℝ (E n)‖ * ‖A u‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (2 * C₁ * |s|) * (C₁ * |s|) :=
                mul_le_mul (hQ_sub_I u hu') (hA_norm u hu') (norm_nonneg _) (by positivity)
            _ = 2 * C₁ ^ 2 * |s| ^ 2 := by ring
        have hb2 : ‖A u - Γ p (s • deriv γ u)‖ ≤ LΓ * Mγ * Mγ' * |s| ^ 2 := by
          have hsub_eq : A u - Γ p (s • deriv γ u) = (Γ (p + s • γ u) - Γ p) (s • deriv γ u) := rfl
          rw [hsub_eq]
          have hlip := hΓ_lip (p + s • γ u) (hball u hu')
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
          have hlip' : ‖Γ (p + s • γ u) - Γ p‖ ≤ LΓ * (|s| * Mγ) :=
            le_trans hlip (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMγ u hu') (abs_nonneg s)) hLΓ_nn)
          have hdv : ‖s • deriv γ u‖ ≤ |s| * Mγ' := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hMγ' u hu') (abs_nonneg s)
          calc ‖(Γ (p + s • γ u) - Γ p) (s • deriv γ u)‖
              ≤ ‖Γ (p + s • γ u) - Γ p‖ * ‖s • deriv γ u‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (LΓ * (|s| * Mγ)) * (|s| * Mγ') :=
                mul_le_mul hlip' hdv (norm_nonneg _) (by positivity)
            _ = LΓ * Mγ * Mγ' * |s| ^ 2 := by ring
        calc ‖Rrhs u‖
            ≤ ‖(Q u - ContinuousLinearMap.id ℝ (E n)).comp (A u)‖ +
                ‖A u - Γ p (s • deriv γ u)‖ := norm_add_le _ _
          _ ≤ 2 * C₁ ^ 2 * |s| ^ 2 + LΓ * Mγ * Mγ' * |s| ^ 2 := add_le_add hb1 hb2
          _ = C₂ * |s| ^ 2 := by rw [hC₂_def]; ring
    have ht_abs : |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    calc ‖∫ u in (0 : ℝ)..t, Rrhs u‖
        ≤ C₂ * |s| ^ 2 * |t - 0| := h1
      _ ≤ C₂ * |s| ^ 2 * 1 := mul_le_mul_of_nonneg_left ht_abs (by positivity)
      _ = C₂ * |s| ^ 2 := mul_one _
  -- Step 4: Decompose development and bound the remainder by C * |s|^3
  have hdev_split : development γ s Q -
      (s ^ 2 / 2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t)) =
      ∫ t in (0 : ℝ)..1, Rfun t (s • deriv γ t) := by
    have hcont_Q : Continuous (fun t => Q t (s • deriv γ t)) :=
      hQ_cont.clm_apply (hγ'_cont.const_smul s)
    have hcont_I : Continuous (fun t => s • deriv γ t) :=
      hγ'_cont.const_smul s
    have hcont_G : Continuous (fun t => (s • Γ p (γ t)) (s • deriv γ t)) :=
      (((Γ p).continuous.comp hγ_cont).const_smul s).clm_apply (hγ'_cont.const_smul s)
    have hpt : ∀ t, Rfun t (s • deriv γ t) =
        Q t (s • deriv γ t) - s • deriv γ t - (s • Γ p (γ t)) (s • deriv γ t) := fun t => by
      simp only [Rfun, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
    have hloop : ∫ t in (0 : ℝ)..1, s • deriv γ t = 0 := by
      rw [intervalIntegral.integral_smul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hγ_diff t) (hγ'_cont.intervalIntegrable 0 1)
      rw [hftc, hγ0, hγ1, sub_self, smul_zero]
    have hquad : ∫ t in (0 : ℝ)..1, (s • Γ p (γ t)) (s • deriv γ t) =
        (s ^ 2 / 2) • ∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t) := by
      have hsimp : (fun t => (s • Γ p (γ t)) (s • deriv γ t)) =
          fun t => s ^ 2 • Γ p (γ t) (deriv γ t) := by
        ext t
        simp [map_smul, smul_smul, pow_two]
      rw [hsimp, intervalIntegral.integral_smul,
        integral_torsion_eq Γ p γ hγ hγ0 hγ1, smul_smul]
      congr 1
      ring
    simp_rw [hpt]
    have hsub1 := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      ((hcont_Q.sub hcont_I).intervalIntegrable 0 1) (hcont_G.intervalIntegrable 0 1)
    have hsub2 := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      (hcont_Q.intervalIntegrable 0 1) (hcont_I.intervalIntegrable 0 1)
    change ∫ t in (0 : ℝ)..1,
        (Q t (s • deriv γ t) - s • deriv γ t) - (s • Γ p (γ t)) (s • deriv γ t) =
      (∫ t in (0 : ℝ)..1, Q t (s • deriv γ t) - s • deriv γ t) -
        ∫ t in (0 : ℝ)..1, (s • Γ p (γ t)) (s • deriv γ t) at hsub1
    change ∫ t in (0 : ℝ)..1, Q t (s • deriv γ t) - s • deriv γ t = _ at hsub2
    rw [hsub1, hsub2, hloop, sub_zero, hquad]
    rfl
  rw [hdev_split]
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := C₂ * Mγ' * |s| ^ 3) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact ⟨le_of_lt ht.1, ht.2⟩
      have hdv : ‖s • deriv γ t‖ ≤ |s| * Mγ' := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMγ' t ht') (abs_nonneg s)
      calc ‖Rfun t (s • deriv γ t)‖
          ≤ ‖Rfun t‖ * ‖s • deriv γ t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₂ * |s| ^ 2) * (|s| * Mγ') :=
            mul_le_mul (hR_norm t ht') hdv (norm_nonneg _) (by positivity)
        _ = C₂ * Mγ' * |s| ^ 3 := by ring
  have h1 : |((1 : ℝ) - 0)| = 1 := by norm_num
  rw [h1, mul_one] at hfinal
  have hle : C₂ * Mγ' * |s| ^ 3 ≤ C * |s| ^ 3 := by
    have : 0 ≤ |s| ^ 3 := by positivity
    rw [hC_def]
    nlinarith
  exact le_trans hfinal hle

private lemma development_bound {n : ℕ} (Γ : Connection n) (p : E n) (γ : ℝ → E n)
    (hΓ : ContDiff ℝ 1 Γ) (hγ : ContDiff ℝ 2 γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (s : ℝ) (Q : ℝ → End n), |s| < δ → inverseTransport Γ p γ s Q →
        ‖development γ s Q -
          (s ^ 2 / 2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t))‖
          ≤ C * |s| ^ 3 := by
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  obtain ⟨tγ, _, htγ⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (continuous_norm.comp hγ_cont).continuousOn
  obtain ⟨tγ', _, htγ'⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (continuous_norm.comp hγ'_cont).continuousOn
  let Mγ : ℝ := ‖γ tγ‖
  let Mγ' : ℝ := ‖deriv γ tγ'‖
  have hMγ_nn : 0 ≤ Mγ := norm_nonneg _
  have hMγ'_nn : 0 ≤ Mγ' := norm_nonneg _
  have hMγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ Mγ := fun t ht => htγ ht
  have hMγ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ Mγ' := fun t ht => htγ' ht
  let r : ℝ := Mγ + 1
  have hr_pos : 0 < r := by positivity
  have hΓ_norm_cont : Continuous (fun x : E n => ‖Γ x‖) :=
    (continuous_norm (E := E n →L[ℝ] End n)).comp (hΓ.continuous : Continuous (fun x : E n => Γ x))
  obtain ⟨xΓ, _, hxΓ⟩ := (isCompact_closedBall p r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (le_of_lt hr_pos)) hΓ_norm_cont.continuousOn
  obtain ⟨K, hK⟩ := hΓ.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall p r) (isCompact_closedBall p r)
  let MΓ : ℝ := ‖Γ xΓ‖
  let LΓ : ℝ := (K : ℝ)
  have hMΓ_nn : 0 ≤ MΓ := norm_nonneg (Γ xΓ)
  have hLΓ_nn : 0 ≤ LΓ := K.coe_nonneg
  have hMΓ : ∀ x ∈ Metric.closedBall p r, ‖Γ x‖ ≤ MΓ := fun x hx => hxΓ hx
  have hΓ_lip : ∀ x ∈ Metric.closedBall p r, ‖Γ x - Γ p‖ ≤ LΓ * ‖x - p‖ := fun x hx => by
    simpa [dist_eq_norm] using hK.dist_le_mul x hx p (Metric.mem_closedBall_self (le_of_lt hr_pos))
  let C₁ : ℝ := MΓ * Mγ'
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let δ : ℝ := min 1 (1 / (2 * (C₁ + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hC₁δ : C₁ * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (C₁ + 1)) := min_le_right _ _
    have h2 : 0 < 2 * (C₁ + 1) := by positivity
    calc C₁ * δ ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁_nn
      _ = C₁ / (2 * (C₁ + 1)) := by ring
      _ ≤ (C₁ + 1) / (2 * (C₁ + 1)) := div_le_div_of_nonneg_right (by linarith) (le_of_lt h2)
      _ = 1 / 2 := by field_simp [ne_of_gt (show 0 < C₁ + 1 by positivity)]
  let C₂ : ℝ := 2 * C₁ ^ 2 + LΓ * Mγ * Mγ'
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let C : ℝ := C₂ * Mγ' + 1
  have hC_pos : 0 < C := by positivity
  exact ⟨C, δ, hC_pos, hδ_pos, fun s Q hs hQ =>
    development_bound_step Γ p γ hΓ hγ hγ0 hγ1 hMγ_nn hMγ'_nn hMΓ_nn hLΓ_nn hC₁_nn hC₂_nn
      hMγ hMγ' hMΓ hΓ_lip rfl rfl rfl hδ_le1 hC₁δ s Q hs hQ⟩

end OMA.Mo470397Proof

theorem OMA.solution : type_of% @OMA.S_mo_470397.main := by
  intro n Γ p γ hΓ hγ hγ0 hγ1
  refine ⟨fun s => ?_, OMA.Mo470397Proof.development_bound Γ p γ hΓ hγ hγ0 hγ1⟩
  have h1 : Continuous (fun t : ℝ => Γ (p + s • γ t)) :=
    hΓ.continuous.comp ((hγ.continuous.const_smul s).const_add p)
  have h2 : Continuous (fun t : ℝ => s • deriv γ t) :=
    (hγ.continuous_deriv (by norm_num)).const_smul s
  exact OMA.Mo470397Proof.exists_linear_ode _ (h1.clm_apply h2)
