import OMAStatements.S_mo_345205

namespace OMA_mo_345205

open OMA.S_mo_345205 Complex Metric Set Filter Topology MeasureTheory

private def X0 : Set (Fin 2 → ℂ) :=
  {x | ¬ (‖x 0‖ = 1 ∧ x 1 = 0)}

private def L0 (x y : Fin 2 → ℂ) : ℂ :=
  (1 - x 0 * star (y 0)) ^ 2 + x 1 * star (y 1)

private lemma isOpen_X0 : IsOpen X0 := by
  have hclosed : IsClosed {x : Fin 2 → ℂ | ‖x 0‖ = 1 ∧ x 1 = 0} := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq ((continuous_apply 0).norm) continuous_const
    · exact isClosed_eq (continuous_apply 1) continuous_const
  exact hclosed.isOpen_compl

private lemma mem_X0_of_norm_ne_one {z b : ℂ} (hz : ‖z‖ ≠ 1) :
    (![z, b] : Fin 2 → ℂ) ∈ X0 := by
  intro h
  exact hz h.1

private lemma mem_X0_of_snd_ne_zero {z b : ℂ} (hb : b ≠ 0) :
    (![z, b] : Fin 2 → ℂ) ∈ X0 := by
  intro h
  exact hb h.2

private lemma zero_mem_X0 : (0 : Fin 2 → ℂ) ∈ X0 := by
  intro h
  have : (0 : ℝ) = 1 := by simpa using h.1
  norm_num at this

private lemma joinedIn_X0_zero (x : Fin 2 → ℂ) (hx : x ∈ X0) :
    JoinedIn X0 x 0 := by
  have hseg : ∀ (p q : Fin 2 → ℂ),
      (∀ t : unitInterval, (1 - (t : ℝ)) • p + (t : ℝ) • q ∈ X0) →
      JoinedIn X0 p q := by
    intro p q hmem
    refine ⟨⟨⟨fun t : unitInterval => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩,
      by simp, by simp⟩, fun t => hmem t⟩
  have h0b : ∀ b : ℂ, JoinedIn X0 ![0, b] 0 := by
    intro b
    refine hseg ![0, b] 0 (fun t => ?_)
    intro h
    have h0 : (1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (0 : ℂ) = 0 := by simp
    have hnorm : ‖((1 - (t : ℝ)) • (![0, b] : Fin 2 → ℂ) + (t : ℝ) • 0) 0‖ = 0 := by
      simp
    have h1 := h.1
    rw [hnorm] at h1
    norm_num at h1
  have hzb_to_0b : ∀ (z b : ℂ), b ≠ 0 → JoinedIn X0 ![z, b] ![0, b] := by
    intro z b hb
    refine hseg ![z, b] ![0, b] (fun t => ?_)
    intro h
    have hsnd : ((1 - (t : ℝ)) • (![z, b] : Fin 2 → ℂ) + (t : ℝ) • ![0, b]) 1 = b := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.real_smul]
      push_cast
      ring
    exact hb (hsnd ▸ h.2)
  have hx_eq : x = ![x 0, x 1] := by
    ext i; fin_cases i <;> rfl
  rw [hx_eq]
  by_cases hb : x 1 = 0
  · rw [hb]
    have hne : ‖x 0‖ ≠ 1 := fun h1 => hx ⟨h1, hb⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hseg ![x 0, 0] 0 (fun t => ?_)
      intro h
      have h0 : ‖((1 - (t : ℝ)) • (![x 0, 0] : Fin 2 → ℂ) + (t : ℝ) • 0) 0‖ < 1 := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero,
          Matrix.cons_val_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        nlinarith [norm_nonneg (x 0)]
      exact ne_of_lt h0 h.1
    · have h1 : JoinedIn X0 ![x 0, 0] ![x 0, 1] := by
        refine hseg ![x 0, 0] ![x 0, 1] (fun t => ?_)
        intro h
        have hfst : ((1 - (t : ℝ)) • (![x 0, 0] : Fin 2 → ℂ) + (t : ℝ) • ![x 0, 1]) 0 = x 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Complex.real_smul]
          push_cast
          ring
        have h1' := h.1
        rw [hfst] at h1'
        linarith
      exact h1.trans ((hzb_to_0b (x 0) 1 one_ne_zero).trans (h0b 1))
  · exact (hzb_to_0b (x 0) (x 1) hb).trans (h0b (x 1))

private lemma isConnected_X0 : IsConnected X0 := by
  have hpc : IsPathConnected X0 :=
    ⟨0, zero_mem_X0, fun x hx => (joinedIn_X0_zero x hx).symm⟩
  exact hpc.isConnected

private lemma L0_diag_pos (x : Fin 2 → ℂ) (hx : x ∈ X0) : 0 < (L0 x x).re := by
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : (L0 x x).re = (1 - ‖x 0‖ ^ 2) ^ 2 + ‖x 1‖ ^ 2 := by
    simp only [L0, hmul]
    norm_cast
  rw [hre]
  have h1 : 0 ≤ (1 - ‖x 0‖ ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖x 1‖ ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hz1 : (1 - ‖x 0‖ ^ 2) ^ 2 = 0 := by linarith
  have hz2 : ‖x 1‖ ^ 2 = 0 := by linarith
  have hnorm0 : ‖x 0‖ = 1 := by
    have hsq : ‖x 0‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg (x 0)]
  have hx1 : x 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x 1)])
  exact hx ⟨hnorm0, hx1⟩

private lemma L0_symm (x y : Fin 2 → ℂ) : L0 y x = star (L0 x y) := by
  simp only [L0, star_add, star_pow, star_sub, star_one, star_mul, star_star]

private lemma L0_diff (y : Fin 2 → ℂ) : DifferentiableOn ℂ (fun x => L0 x y) X0 := by
  have hd : Differentiable ℂ (fun x : Fin 2 → ℂ => L0 x y) := by
    unfold L0
    fun_prop
  exact hd.differentiableOn

private theorem main_disproof : ¬ type_of% @OMA.S_mo_345205.main := by
  intro hmain
  obtain ⟨H, _, _, _, f, hf_diff, hf_ne, hf_orth⟩ :=
    hmain 2 X0 L0 isOpen_X0 isConnected_X0 L0_diag_pos
      (fun x _ y _ => L0_symm x y) (fun y _ => L0_diff y)
  have hf_cont : ContinuousOn f X0 := hf_diff.continuousOn
  let F : ℂ → H := fun z => Real.circleAverage (fun ζ => f ![z, ζ]) 0 1
  have hF_eq : ∀ z : ℂ, ‖z‖ ≠ 1 → F z = f ![z, 0] := by
    intro z hz
    have hdiff_z : Differentiable ℂ (fun ζ : ℂ => f ![z, ζ]) := by
      intro ζ
      have hmem : (![z, ζ] : Fin 2 → ℂ) ∈ X0 := mem_X0_of_norm_ne_one hz
      have hf_at : DifferentiableAt ℂ f ![z, ζ] := hf_diff.differentiableAt (isOpen_X0.mem_nhds hmem)
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![z, w] : Fin 2 → ℂ)) ζ := by
        refine differentiableAt_pi.mpr (fun i => ?_)
        fin_cases i
        · exact differentiableAt_const z
        · exact differentiableAt_id
      exact hf_at.comp ζ hmap
    exact hdiff_z.diffContOnCl.circleAverage
  have hcont_pair : Continuous (fun p : ℂ × ℝ => f ![p.1, circleMap 0 1 p.2]) := by
    have hpair : Continuous (fun p : ℂ × ℝ => (![p.1, circleMap 0 1 p.2] : Fin 2 → ℂ)) := by
      refine continuous_pi (fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact (continuous_circleMap 0 1).comp continuous_snd
    exact hf_cont.comp_continuous hpair (fun p => mem_X0_of_snd_ne_zero (by
      have hnorm : ‖circleMap 0 1 p.2‖ = 1 := by simp [circleMap]
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm))
  have hF_cont : Continuous F := by
    have hF_def : F = fun z => (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f ![z, circleMap 0 1 θ] := by
      ext z
      simp [F, Real.circleAverage_def]
    rw [hF_def]
    refine Continuous.const_smul ?_ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_pair 0 (2 * Real.pi)
  have hF_unit : ∀ w : ℂ, ‖w‖ = 1 → F w = 0 := by
    intro w hw
    let a : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have ha_pos : ∀ k : ℕ, 0 < a k := by
      intro k
      have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      simp only [a]; linarith
    have ha_lt1 : ∀ k : ℕ, a k < 1 := by
      intro k
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      simp only [a]; linarith
    have ha_lim : Tendsto a atTop (nhds 1) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr (fun k => ?_)
        dsimp only [Function.comp_apply]
        push_cast
        ring
      simpa [a] using tendsto_const_nhds.sub h0
    let zseq : ℕ → ℂ := fun k => ((a k : ℝ) : ℂ) * w
    let wseq : ℕ → ℂ := fun k => (((a k)⁻¹ : ℝ) : ℂ) * w
    have hz_lim : Tendsto zseq atTop (nhds w) := by
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp ha_lim).mul
        (tendsto_const_nhds (x := w))
      simpa [zseq] using h1
    have hw_lim : Tendsto wseq atTop (nhds w) := by
      have hinv : Tendsto (fun k => (a k)⁻¹) atTop (nhds 1) := by
        simpa using ha_lim.inv₀ one_ne_zero
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul
        (tendsto_const_nhds (x := w))
      simpa [wseq] using h1
    have hinner_zero : ∀ k : ℕ, inner ℂ (F (zseq k)) (F (wseq k)) = 0 := by
      intro k
      have hzn : ‖zseq k‖ ≠ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (ha_pos k)), hw, mul_one]
        exact ne_of_lt (ha_lt1 k)
      have hwn : ‖wseq k‖ ≠ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (ha_pos k))),
          hw, mul_one]
        exact ne_of_gt ((one_lt_inv₀ (ha_pos k)).mpr (ha_lt1 k))
      rw [hF_eq (zseq k) hzn, hF_eq (wseq k) hwn]
      refine (hf_orth ![zseq k, 0] (mem_X0_of_norm_ne_one hzn)
        ![wseq k, 0] (mem_X0_of_norm_ne_one hwn)).mpr ?_
      have hmulw : w * star w = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        norm_num
      have hprod : zseq k * star (wseq k) = 1 := by
        simp only [zseq, wseq, star_mul, RCLike.star_def, Complex.conj_ofReal]
        calc ((a k : ℝ) : ℂ) * w * (starRingEnd ℂ w * (((a k)⁻¹ : ℝ) : ℂ))
            = (((a k : ℝ) : ℂ) * (((a k)⁻¹ : ℝ) : ℂ)) * (w * star w) := by
              rw [RCLike.star_def]; ring
          _ = 1 := by
              rw [hmulw, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (ha_pos k)),
                Complex.ofReal_one]
      simp only [L0, Matrix.cons_val_zero, Matrix.cons_val_one, hprod, sub_self, sq, zero_mul,
        add_zero]
    have hinner_lim : Tendsto (fun k => inner ℂ (F (zseq k)) (F (wseq k))) atTop
        (nhds (inner ℂ (F w) (F w))) :=
      (hF_cont.continuousAt.tendsto.comp hz_lim).inner (hF_cont.continuousAt.tendsto.comp hw_lim)
    have hinner_const : Tendsto (fun k => inner ℂ (F (zseq k)) (F (wseq k))) atTop (nhds 0) := by
      simp_rw [hinner_zero]
      exact tendsto_const_nhds
    have hself : inner ℂ (F w) (F w) = 0 := tendsto_nhds_unique hinner_lim hinner_const
    exact inner_self_eq_zero.mp hself
  -- Now prove F 0 = 0 by Fubini + mean value property in the first variable
  have hf0_eq : f ![0, 0] = F 0 := (hF_eq 0 (by simp)).symm
  have hmv1 : ∀ θ : ℝ, f ![0, circleMap 0 1 θ] =
      (2 * Real.pi)⁻¹ • ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ![circleMap 0 1 ψ, circleMap 0 1 θ] := by
    intro θ
    have hdiff_θ : Differentiable ℂ (fun z : ℂ => f ![z, circleMap 0 1 θ]) := by
      intro z
      have hmem : (![z, circleMap 0 1 θ] : Fin 2 → ℂ) ∈ X0 := mem_X0_of_snd_ne_zero (by
        have hnorm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
      have hf_at : DifferentiableAt ℂ f ![z, circleMap 0 1 θ] :=
        hf_diff.differentiableAt (isOpen_X0.mem_nhds hmem)
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w, circleMap 0 1 θ] : Fin 2 → ℂ)) z := by
        refine differentiableAt_pi.mpr (fun i => ?_)
        fin_cases i
        · exact differentiableAt_id
        · exact differentiableAt_const _
      exact hf_at.comp z hmap
    have hca := hdiff_θ.diffContOnCl.circleAverage (c := 0) (R := 1)
    simpa [Real.circleAverage_def] using hca.symm
  have hF0_zero : F 0 = 0 := by
    have hF0_def : F 0 = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f ![0, circleMap 0 1 θ] := by
      simp [F, Real.circleAverage_def]
    rw [hF0_def]
    simp_rw [hmv1]
    rw [intervalIntegral.integral_smul]
    have hcont_sq : Continuous (fun p : ℝ × ℝ => f ![circleMap 0 1 p.2, circleMap 0 1 p.1]) :=
      hcont_pair.comp ((continuous_circleMap 0 1).comp continuous_snd |>.prodMk continuous_fst)
    have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ![circleMap 0 1 ψ, circleMap 0 1 θ]) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f ![circleMap 0 1 ψ, circleMap 0 1 θ] := by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le h2pi]
      simp_rw [intervalIntegral.integral_of_le h2pi]
      let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
      have hint : Integrable (fun p : ℝ × ℝ => f ![circleMap 0 1 p.2, circleMap 0 1 p.1])
          (μ.prod μ) := by
        have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
          isCompact_Icc.prod isCompact_Icc
        have hsub : Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
            Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
        have hci : IntegrableOn (fun p : ℝ × ℝ => f ![circleMap 0 1 p.2, circleMap 0 1 p.1])
            (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
          hcont_sq.continuousOn.integrableOn_compact hcomp
        have hio : IntegrableOn (fun p : ℝ × ℝ => f ![circleMap 0 1 p.2, circleMap 0 1 p.1])
            (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
          hci.mono_set hsub
        rwa [Measure.prod_restrict]
      exact integral_integral_swap hint
    rw [hswap]
    have hinner0 : ∀ ψ : ℝ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f ![circleMap 0 1 ψ, circleMap 0 1 θ] = 0 := by
      intro ψ
      have hFw := hF_unit (circleMap 0 1 ψ) (by simp [circleMap])
      simp only [F, Real.circleAverage_def] at hFw
      have h2pi_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      exact (smul_eq_zero.mp hFw).resolve_left h2pi_ne
    simp [hinner0]
  have hf00 : f ![0, 0] = 0 := hf0_eq.trans hF0_zero
  exact hf_ne ![0, 0] (mem_X0_of_norm_ne_one (by simp)) hf00

end OMA_mo_345205

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := OMA_mo_345205.main_disproof
