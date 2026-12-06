import OMAStatements.S_mo_374688

namespace OMA.S_mo_374688

section CounterexampleHelpers

private noncomputable def bumpRatio (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else x ^ 5 / (x ^ 4 + y ^ 2)

private lemma bumpRatio_pos_den {x y : ℝ} (h : ¬ (x = 0 ∧ y = 0)) :
    0 < x ^ 4 + y ^ 2 := by
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hy2 : 0 ≤ y ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hzero : x ^ 4 + y ^ 2 = 0 := le_antisymm hle (add_nonneg hx4 hy2)
  have hx4z : x ^ 4 = 0 := by linarith
  have hy2z : y ^ 2 = 0 := by linarith
  have hx2z : x ^ 2 = 0 := (mul_eq_zero.mp (by linarith [show x ^ 2 * x ^ 2 = x ^ 4 by ring])).elim id id
  have hx0 : x = 0 := (mul_eq_zero.mp (by linarith [show x * x = x ^ 2 by ring])).elim id id
  have hy0 : y = 0 := (mul_eq_zero.mp (by linarith [show y * y = y ^ 2 by ring])).elim id id
  exact h ⟨hx0, hy0⟩

private lemma bumpRatio_zero_right (x : ℝ) : bumpRatio x 0 = x := by
  by_cases hx : x = 0
  · simp [bumpRatio, hx]
  · simp [bumpRatio, hx]
    field_simp

private lemma abs_bumpRatio_le (x y : ℝ) : |bumpRatio x y| ≤ |x| := by
  by_cases h : x = 0 ∧ y = 0
  · simp [bumpRatio, h]
  · have hden : 0 < x ^ 4 + y ^ 2 := bumpRatio_pos_den h
    rw [bumpRatio, if_neg h, abs_div, abs_of_pos hden, abs_pow]
    refine div_le_of_le_mul₀ hden.le (abs_nonneg x) ?_
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [← abs_pow]
      exact abs_of_nonneg (by positivity)
    calc |x| ^ 5 = |x| * |x| ^ 4 := by ring
      _ = |x| * x ^ 4 := by rw [h4]
      _ ≤ |x| * (x ^ 4 + y ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
          linarith [sq_nonneg y]

private lemma bumpRatio_analyticAt_curve {x y : ℝ → ℝ} {t₀ : ℝ}
    (hx : AnalyticAt ℝ x t₀) (hy : AnalyticAt ℝ y t₀) :
    AnalyticAt ℝ (fun t => bumpRatio (x t) (y t)) t₀ := by
  by_cases h0 : x t₀ = 0 ∧ y t₀ = 0
  · by_cases hxz : ∀ᶠ t in nhds t₀, x t = 0
    · have hconst : (fun t => bumpRatio (x t) (y t)) =ᶠ[nhds t₀] fun _ => 0 := by
        filter_upwards [hxz] with t ht
        by_cases hy0 : y t = 0
        · simp [bumpRatio, ht, hy0]
        · simp [bumpRatio, ht, hy0]
      exact analyticAt_const.congr hconst.symm
    · obtain ⟨m, u, hu, hu0, hxu⟩ := hx.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hxz
      have hm_pos : 1 ≤ m := by
        by_contra hm
        have hm0 : m = 0 := by omega
        have hx0 := hxu.self_of_nhds
        simp [hm0, h0.1] at hx0
        exact hu0 hx0.symm
      by_cases hyz : ∀ᶠ t in nhds t₀, y t = 0
      · have heq : (fun t => bumpRatio (x t) (y t)) =ᶠ[nhds t₀] x := by
          filter_upwards [hyz] with t ht
          simp [ht, bumpRatio_zero_right]
        exact hx.congr heq.symm
      · obtain ⟨n, v, hv, hv0, hyv⟩ := hy.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hyz
        have hn_pos : 1 ≤ n := by
          by_contra hn
          have hn0 : n = 0 := by omega
          have hy0 := hyv.self_of_nhds
          simp [hn0, h0.2] at hy0
          exact hv0 hy0.symm
        let k : ℕ := min (2 * m) n
        have hk_pos : 1 ≤ k := le_min (by omega) hn_pos
        have hk1 : 2 * k ≤ 4 * m := by omega
        have hk2 : 2 * k ≤ 2 * n := by omega
        have hk3 : 2 * k ≤ 5 * m := by omega
        let W : ℝ → ℝ := fun t =>
          (t - t₀) ^ (4 * m - 2 * k) * u t ^ 4 + (t - t₀) ^ (2 * n - 2 * k) * v t ^ 2
        have hW_an : AnalyticAt ℝ W t₀ := by
          have hsub : AnalyticAt ℝ (fun t : ℝ => t - t₀) t₀ := analyticAt_id.sub analyticAt_const
          exact ((hsub.pow _).mul (hu.pow 4)).add ((hsub.pow _).mul (hv.pow 2))
        have hW_pos : 0 < W t₀ := by
          rcases min_cases (2 * m) n with ⟨hk_eq, _⟩ | ⟨hk_eq, _⟩
          · have hsub1 : 4 * m - 2 * k = 0 := by omega
            have h1 : (t₀ - t₀) ^ (4 * m - 2 * k) * u t₀ ^ 4 = u t₀ ^ 4 := by simp [hsub1]
            have h2 : 0 ≤ (t₀ - t₀) ^ (2 * n - 2 * k) * v t₀ ^ 2 := by rw [sub_self]; positivity
            have hu4 : 0 < u t₀ ^ 4 := by positivity
            dsimp only [W]
            linarith
          · have hsub2 : 2 * n - 2 * k = 0 := by omega
            have h1 : 0 ≤ (t₀ - t₀) ^ (4 * m - 2 * k) * u t₀ ^ 4 := by rw [sub_self]; positivity
            have h2 : (t₀ - t₀) ^ (2 * n - 2 * k) * v t₀ ^ 2 = v t₀ ^ 2 := by simp [hsub2]
            have hv2 : 0 < v t₀ ^ 2 := by positivity
            dsimp only [W]
            linarith
        have hW_ev : ∀ᶠ t in nhds t₀, 0 < W t :=
          hW_an.continuousAt.eventually (lt_mem_nhds hW_pos)
        have hu_ev : ∀ᶠ t in nhds t₀, u t ≠ 0 :=
          hu.continuousAt.eventually (isOpen_ne.mem_nhds hu0)
        have heq : (fun t => bumpRatio (x t) (y t)) =ᶠ[nhds t₀]
            fun t => (t - t₀) ^ (5 * m - 2 * k) * u t ^ 5 / W t := by
          filter_upwards [hxu, hyv, hW_ev, hu_ev] with t hxt hyt hWt hut
          simp only [smul_eq_mul] at hxt hyt
          by_cases ht : t = t₀
          · subst ht
            have hexp : 5 * m - 2 * k ≠ 0 := by omega
            simp [h0.1, h0.2, bumpRatio, hexp]
          · have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
            have hx_ne : x t ≠ 0 := by
              rw [hxt]
              exact mul_ne_zero (pow_ne_zero m hsub_ne) hut
            have hxy_ne : ¬ (x t = 0 ∧ y t = 0) := fun hc => hx_ne hc.1
            have hden_eq : x t ^ 4 + y t ^ 2 = (t - t₀) ^ (2 * k) * W t := by
              rw [hxt, hyt]
              dsimp only [W]
              have he1 : 4 * m = 2 * k + (4 * m - 2 * k) := by omega
              have he2 : 2 * n = 2 * k + (2 * n - 2 * k) := by omega
              calc ((t - t₀) ^ m * u t) ^ 4 + ((t - t₀) ^ n * v t) ^ 2
                  = (t - t₀) ^ (4 * m) * u t ^ 4 + (t - t₀) ^ (2 * n) * v t ^ 2 := by ring
                _ = (t - t₀) ^ (2 * k) * ((t - t₀) ^ (4 * m - 2 * k) * u t ^ 4) +
                      (t - t₀) ^ (2 * k) * ((t - t₀) ^ (2 * n - 2 * k) * v t ^ 2) := by
                    conv_lhs => rw [he1, he2, pow_add, pow_add]
                    ring
                _ = (t - t₀) ^ (2 * k) *
                      ((t - t₀) ^ (4 * m - 2 * k) * u t ^ 4 +
                        (t - t₀) ^ (2 * n - 2 * k) * v t ^ 2) := by ring
            have hnum_eq : x t ^ 5 = (t - t₀) ^ (2 * k) * ((t - t₀) ^ (5 * m - 2 * k) * u t ^ 5) := by
              rw [hxt]
              have he3 : 5 * m = 2 * k + (5 * m - 2 * k) := by omega
              calc ((t - t₀) ^ m * u t) ^ 5 = (t - t₀) ^ (5 * m) * u t ^ 5 := by ring
                _ = (t - t₀) ^ (2 * k) * ((t - t₀) ^ (5 * m - 2 * k) * u t ^ 5) := by
                    conv_lhs => rw [he3, pow_add]
                    ring
            rw [bumpRatio, if_neg hxy_ne, hnum_eq, hden_eq]
            have hpow_ne : (t - t₀) ^ (2 * k) ≠ 0 := pow_ne_zero _ hsub_ne
            field_simp [hpow_ne, hWt.ne']
        have hsub : AnalyticAt ℝ (fun t : ℝ => t - t₀) t₀ := analyticAt_id.sub analyticAt_const
        exact (((hsub.pow _).mul (hu.pow 5)).div hW_an hW_pos.ne').congr heq.symm
  · have hden_pos : 0 < x t₀ ^ 4 + y t₀ ^ 2 := bumpRatio_pos_den h0
    have hcont : ContinuousAt (fun t => x t ^ 4 + y t ^ 2) t₀ :=
      (hx.continuousAt.pow 4).add (hy.continuousAt.pow 2)
    have hev : ∀ᶠ t in nhds t₀, 0 < x t ^ 4 + y t ^ 2 :=
      hcont.eventually (lt_mem_nhds hden_pos)
    have heq : (fun t => bumpRatio (x t) (y t)) =ᶠ[nhds t₀]
        fun t => x t ^ 5 / (x t ^ 4 + y t ^ 2) := by
      filter_upwards [hev] with t ht
      have hne : ¬ (x t = 0 ∧ y t = 0) := by
        intro hc
        simp [hc.1, hc.2] at ht
      simp [bumpRatio, hne]
    exact ((hx.pow 5).div ((hx.pow 4).add (hy.pow 2)) hden_pos.ne').congr heq.symm

private noncomputable def shear (c : ℝ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then z 0 else z 1 + (c : ℂ) * (bumpRatio (z 0).re (z 0).im : ℂ)

private lemma shear_zero (c : ℝ) (z : Fin 2 → ℂ) : shear c z 0 = z 0 := rfl

private lemma shear_one (c : ℝ) (z : Fin 2 → ℂ) :
    shear c z 1 = z 1 + (c : ℂ) * (bumpRatio (z 0).re (z 0).im : ℂ) := rfl

private lemma shear_comp_neg (c : ℝ) (z : Fin 2 → ℂ) : shear (-c) (shear c z) = z := by
  ext i
  fin_cases i
  · simp [shear]
  · simp [shear]

private lemma bumpRatio_continuous :
    Continuous (fun z : Fin 2 → ℂ => bumpRatio (z 0).re (z 0).im) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z 0).re = 0 ∧ (z 0).im = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {w} hw => ?_⟩
    have h0 : bumpRatio (z 0).re (z 0).im = 0 := by simp [bumpRatio, hz]
    rw [Real.dist_eq, h0, sub_zero]
    calc |bumpRatio (w 0).re (w 0).im| ≤ |(w 0).re| := abs_bumpRatio_le _ _
      _ = |(w 0 - z 0).re| := by simp [hz.1]
      _ ≤ ‖w 0 - z 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w - z‖ := norm_le_pi_norm (w - z) 0
      _ = dist w z := (dist_eq_norm w z).symm
      _ < ε := hw
  · have hden : 0 < (z 0).re ^ 4 + (z 0).im ^ 2 := bumpRatio_pos_den hz
    have hcre : Continuous (fun w : Fin 2 → ℂ => (w 0).re) :=
      Complex.continuous_re.comp (continuous_apply 0)
    have hcim : Continuous (fun w : Fin 2 → ℂ => (w 0).im) :=
      Complex.continuous_im.comp (continuous_apply 0)
    have hev : ∀ᶠ w in nhds z, 0 < (w 0).re ^ 4 + (w 0).im ^ 2 :=
      ((hcre.pow 4).add (hcim.pow 2)).continuousAt.eventually (lt_mem_nhds hden)
    have heq : (fun w : Fin 2 → ℂ => bumpRatio (w 0).re (w 0).im) =ᶠ[nhds z]
        fun w => (w 0).re ^ 5 / ((w 0).re ^ 4 + (w 0).im ^ 2) := by
      filter_upwards [hev] with w hw
      have hne : ¬ ((w 0).re = 0 ∧ (w 0).im = 0) := by
        intro hc; simp [hc.1, hc.2] at hw
      simp [bumpRatio, hne]
    exact ((hcre.pow 5).continuousAt.div
      ((hcre.pow 4).add (hcim.pow 2)).continuousAt hden.ne').congr heq.symm

private noncomputable def coordCLM (j : Fin 2) : ℂ →L[ℝ] (Fin 2 → ℂ) where
  toLinearMap :=
    { toFun := fun c i => if i = j then c else 0
      map_add' := fun c₁ c₂ => by ext i; by_cases hi : i = j <;> simp [hi]
      map_smul' := fun r c => by ext i; by_cases hi : i = j <;> simp [hi] }
  cont := continuous_pi fun i => by split_ifs; exact continuous_id; exact continuous_const

private lemma analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin 2 → ℂ} {x₀ : E}
    (h0 : AnalyticAt ℝ (fun x => f x 0) x₀)
    (h1 : AnalyticAt ℝ (fun x => f x 1) x₀) :
    AnalyticAt ℝ f x₀ := by
  have heq : f = fun x => coordCLM 0 (f x 0) + coordCLM 1 (f x 1) := by
    ext x i; fin_cases i <;> simp [coordCLM]
  rw [heq]
  exact ((coordCLM 0).analyticAt _ |>.comp h0).add ((coordCLM 1).analyticAt _ |>.comp h1)

private lemma shear_continuous (c : ℝ) : Continuous (shear c) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).add (continuous_const.mul (Complex.continuous_ofReal.comp bumpRatio_continuous))

private lemma shear_arc_analytic (c : ℝ) : IsArcAnalyticOn Set.univ (shear c) := by
  intro γ t₀ _ hγ
  have h0 : AnalyticAt ℝ (fun t => γ t 0) t₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt (γ t₀) |>.comp hγ
  have h1 : AnalyticAt ℝ (fun t => γ t 1) t₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt (γ t₀) |>.comp hγ
  have hre : AnalyticAt ℝ (fun t => (γ t 0).re) t₀ := Complex.reCLM.analyticAt _ |>.comp h0
  have him : AnalyticAt ℝ (fun t => (γ t 0).im) t₀ := Complex.imCLM.analyticAt _ |>.comp h0
  have hbr := bumpRatio_analyticAt_curve hre him
  have hc : AnalyticAt ℝ (fun t => (c : ℂ) * (bumpRatio (γ t 0).re (γ t 0).im : ℂ)) t₀ :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp hbr)
  exact analyticAt_fin2 h0 (h1.add hc)

private noncomputable def coordRe (k : Fin 2) (side : Bool) :
    ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℝ :=
  fun p => (if side then p.2 k else p.1 k).re

private noncomputable def coordIm (k : Fin 2) (side : Bool) :
    ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℝ :=
  fun p => (if side then p.2 k else p.1 k).im

private lemma coordRe_analytic (k : Fin 2) (side : Bool) :
    AnalyticOnNhd ℝ (coordRe k side) Set.univ := by
  intro p _
  have hp : AnalyticAt ℝ (fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (if side then q.2 k else q.1 k)) p := by
    cases side
    · exact ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _)).analyticAt p
    · exact ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt p
  exact Complex.reCLM.analyticAt _ |>.comp hp

private lemma coordIm_analytic (k : Fin 2) (side : Bool) :
    AnalyticOnNhd ℝ (coordIm k side) Set.univ := by
  intro p _
  have hp : AnalyticAt ℝ (fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (if side then q.2 k else q.1 k)) p := by
    cases side
    · exact ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _)).analyticAt p
    · exact ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt p
  exact Complex.imCLM.analyticAt _ |>.comp hp

private lemma shear_semianalytic (c : ℝ) : IsSemianalyticMap Set.univ Set.univ (shear c) := by
  intro p
  let x1 := coordRe 0 false
  let y1 := coordIm 0 false
  let x2 := coordRe 1 false
  let y2 := coordIm 1 false
  let u1 := coordRe 0 true
  let v1 := coordIm 0 true
  let u2 := coordRe 1 true
  let v2 := coordIm 1 true
  let baseEqs : List (((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℝ) :=
    [fun q => u1 q - x1 q, fun q => v1 q - y1 q, fun q => v2 q - y2 q]
  let eqs : Fin 2 → List (((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℝ) := ![
    baseEqs ++ [x1, y1, fun q => u2 q - x2 q],
    baseEqs ++ [fun q => (x1 q ^ 4 + y1 q ^ 2) * (u2 q - x2 q) - c * x1 q ^ 5]
  ]
  let ineqs : Fin 2 → List (((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℝ) := ![
    [],
    [fun q => x1 q ^ 4 + y1 q ^ 2]
  ]
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, 2, eqs, ineqs, ?_, ?_, ?_⟩
  · intro i φ hφ
    have hbase : ∀ ψ ∈ baseEqs, AnalyticOnNhd ℝ ψ Set.univ := by
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact (coordRe_analytic 0 true).sub (coordRe_analytic 0 false)
      · rcases List.mem_cons.mp hψ with rfl | hψ
        · exact (coordIm_analytic 0 true).sub (coordIm_analytic 0 false)
        · rcases List.mem_cons.mp hψ with rfl | hψ
          · exact (coordIm_analytic 1 true).sub (coordIm_analytic 1 false)
          · exact False.elim (List.not_mem_nil hψ)
    fin_cases i
    · rcases List.mem_append.mp hφ with h | h
      · exact hbase _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact coordRe_analytic 0 false
        · rcases List.mem_cons.mp h with rfl | h
          · exact coordIm_analytic 0 false
          · rcases List.mem_cons.mp h with rfl | h
            · exact (coordRe_analytic 1 true).sub (coordRe_analytic 1 false)
            · exact False.elim (List.not_mem_nil h)
    · rcases List.mem_append.mp hφ with h | h
      · exact hbase _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact (((((coordRe_analytic 0 false).pow 4).add ((coordIm_analytic 0 false).pow 2)).mul
            ((coordRe_analytic 1 true).sub (coordRe_analytic 1 false))).sub
            ((analyticOnNhd_const (v := c)).mul ((coordRe_analytic 0 false).pow 5)))
        · exact False.elim (List.not_mem_nil h)
  · intro i ψ hψ
    fin_cases i
    · exact False.elim (List.not_mem_nil hψ)
    · rcases List.mem_cons.mp hψ with rfl | hψ
      · exact ((coordRe_analytic 0 false).pow 4).add ((coordIm_analytic 0 false).pow 2)
      · exact False.elim (List.not_mem_nil hψ)
  · ext ⟨z, w⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_iUnion,
      Fin.exists_fin_two]
    have hx1 : x1 (z, w) = (z 0).re := rfl
    have hy1 : y1 (z, w) = (z 0).im := rfl
    have hx2 : x2 (z, w) = (z 1).re := rfl
    have hy2 : y2 (z, w) = (z 1).im := rfl
    have hu1 : u1 (z, w) = (w 0).re := rfl
    have hv1 : v1 (z, w) = (w 0).im := rfl
    have hu2 : u2 (z, w) = (w 1).re := rfl
    have hv2 : v2 (z, w) = (w 1).im := rfl
    constructor
    · rintro ⟨hw, -⟩
      subst hw
      have hre0 : (shear c z 0).re = (z 0).re := by simp [shear]
      have him0 : (shear c z 0).im = (z 0).im := by simp [shear]
      have hre1 : (shear c z 1).re = (z 1).re + c * bumpRatio (z 0).re (z 0).im := by simp [shear]
      have him1 : (shear c z 1).im = (z 1).im := by simp [shear]
      by_cases hz : (z 0).re = 0 ∧ (z 0).im = 0
      · left
        simp [eqs, ineqs, baseEqs, hx1, hy1, hx2, hy2, hu1, hv1, hu2, hv2,
          hre0, him0, hre1, him1, hz, bumpRatio]
      · right
        have hden : 0 < (z 0).re ^ 4 + (z 0).im ^ 2 := bumpRatio_pos_den hz
        simp [eqs, ineqs, baseEqs, hx1, hy1, hx2, hy2, hu1, hv1, hu2, hv2,
          hre0, him0, hre1, him1, bumpRatio, hz, hden]
        field_simp [hden.ne']
        ring
    · rintro (⟨heq, _⟩ | ⟨heq, hineq⟩)
      · have hw0re : (w 0).re = (z 0).re :=
          sub_eq_zero.mp (heq (fun q => u1 q - x1 q) (by simp [eqs, baseEqs]))
        have hw0im : (w 0).im = (z 0).im :=
          sub_eq_zero.mp (heq (fun q => v1 q - y1 q) (by simp [eqs, baseEqs]))
        have hw1im : (w 1).im = (z 1).im :=
          sub_eq_zero.mp (heq (fun q => v2 q - y2 q) (by simp [eqs, baseEqs]))
        have hz0re : (z 0).re = 0 := heq x1 (by simp [eqs, baseEqs])
        have hz0im : (z 0).im = 0 := heq y1 (by simp [eqs, baseEqs])
        have hw1re : (w 1).re = (z 1).re :=
          sub_eq_zero.mp (heq (fun q => u2 q - x2 q) (by simp [eqs, baseEqs]))
        refine ⟨?_, trivial⟩
        ext i; fin_cases i
        · exact Complex.ext hw0re hw0im
        · apply Complex.ext
          · simp [shear, bumpRatio, hz0re, hz0im, hw1re]
          · simp [shear, bumpRatio, hz0re, hz0im, hw1im]
      · have hw0re : (w 0).re = (z 0).re :=
          sub_eq_zero.mp (heq (fun q => u1 q - x1 q) (by simp [eqs, baseEqs]))
        have hw0im : (w 0).im = (z 0).im :=
          sub_eq_zero.mp (heq (fun q => v1 q - y1 q) (by simp [eqs, baseEqs]))
        have hw1im : (w 1).im = (z 1).im :=
          sub_eq_zero.mp (heq (fun q => v2 q - y2 q) (by simp [eqs, baseEqs]))
        have hden : 0 < (z 0).re ^ 4 + (z 0).im ^ 2 :=
          hineq (fun q => x1 q ^ 4 + y1 q ^ 2) (by simp [ineqs])
        have hrel : ((z 0).re ^ 4 + (z 0).im ^ 2) * ((w 1).re - (z 1).re) - c * (z 0).re ^ 5 = 0 :=
          heq (fun q => (x1 q ^ 4 + y1 q ^ 2) * (u2 q - x2 q) - c * x1 q ^ 5) (by simp [eqs, baseEqs])
        have hne : ¬ ((z 0).re = 0 ∧ (z 0).im = 0) := by
          intro hc; simp [hc.1, hc.2] at hden
        have hw1re : (w 1).re = (z 1).re + c * ((z 0).re ^ 5 / ((z 0).re ^ 4 + (z 0).im ^ 2)) := by
          have h1 : ((z 0).re ^ 4 + (z 0).im ^ 2) * ((w 1).re - (z 1).re) = c * (z 0).re ^ 5 :=
            sub_eq_zero.mp hrel
          have h2 : (w 1).re - (z 1).re = c * (z 0).re ^ 5 / ((z 0).re ^ 4 + (z 0).im ^ 2) :=
            eq_div_of_mul_eq hden.ne' (by rw [mul_comm]; exact h1)
          linarith [show c * (z 0).re ^ 5 / ((z 0).re ^ 4 + (z 0).im ^ 2) =
            c * ((z 0).re ^ 5 / ((z 0).re ^ 4 + (z 0).im ^ 2)) by ring]
        refine ⟨?_, trivial⟩
        ext i; fin_cases i
        · exact Complex.ext hw0re hw0im
        · change w 1 = shear c z 1
          have hre_sh : (shear c z 1).re = (z 1).re + c * bumpRatio (z 0).re (z 0).im := by simp [shear]
          have him_sh : (shear c z 1).im = (z 1).im := by simp [shear]
          apply Complex.ext
          · rw [hre_sh, bumpRatio, if_neg hne, hw1re]
          · rw [him_sh, hw1im]

private def strat (i : Fin 2) : Set (Fin 2 → ℂ) :=
  if i = 0 then {z | z 0 = 0} else {z | z 0 ≠ 0}

private lemma strat_isComplexAnalytic : IsComplexAnalyticStratification Set.univ (Fin 2) strat := by
  have hcl1 : closure (strat 1) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz : z 0 = 0
    · refine ⟨fun k => if k = 0 then ((ε / 2 : ℝ) : ℂ) else z 1, ?_, ?_⟩
      · simp [strat, hε.ne']
      · rw [dist_comm, dist_eq_norm]
        have hle : ‖(fun k => if k = 0 then ((ε / 2 : ℝ) : ℂ) else z 1) - z‖ ≤ ε / 2 := by
          rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)]
          intro k; fin_cases k
          · simp [hz, abs_of_pos hε]
          · simp; positivity
        linarith
    · exact ⟨z, by simp [strat, hz], by simp [hε]⟩
  refine ⟨?_, fun _ _ _ => Set.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨0, by simp [strat]⟩
    · exact ⟨fun k => if k = 0 then 1 else 0, by simp [strat]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · rw [Set.disjoint_left]; intro z h0 h1; exact h1 h0
    · rw [Set.disjoint_left]; intro z h1 h0; exact h1 h0
    · exact False.elim (hij rfl)
  · ext z
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_univ, iff_true]
    by_cases hz : z 0 = 0
    · exact Or.inl (by simp [strat, hz])
    · exact Or.inr (by simp [strat, hz])
  · intro x _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, Set.toFinite _⟩
  · intro i; fin_cases i
    · exact (isClosed_eq (continuous_apply 0) continuous_const).isLocallyClosed
    · exact (isOpen_ne.preimage (continuous_apply 0)).isLocallyClosed
  · intro i
    have hz0 : AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ => z 0) Set.univ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticOnNhd Set.univ
    fin_cases i
    · refine ⟨[fun z => z 0], [], ?_, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      · intro φ hφ; rcases List.mem_singleton.mp hφ with rfl; exact hz0
      · ext z; simp [strat]
    · refine ⟨[], [fun z => z 0], fun _ h => False.elim (List.not_mem_nil h), ?_, ?_⟩
      · intro ψ hψ; rcases List.mem_singleton.mp hψ with rfl; exact hz0
      · ext z; simp [strat]
  · intro i j hne
    fin_cases j
    · have hcl0 : closure (strat 0) = strat 0 :=
        (isClosed_eq (continuous_apply 0) continuous_const).closure_eq
      fin_cases i
      · exact subset_closure
      · obtain ⟨z, hz1, hz0⟩ := hne
        have hz0' : z ∈ closure (strat 0) := hz0
        rw [hcl0] at hz0'
        exact False.elim (hz1 hz0')
    · change strat i ⊆ closure (strat 1)
      rw [hcl1]
      exact Set.subset_univ _

private lemma shear_piecewiseRealAnalytic (c : ℝ) :
    IsPiecewiseRealAnalyticOn Set.univ (Fin 2) strat (shear c) := by
  intro i
  fin_cases i
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, Set.Subset.rfl, id, ?_, ?_⟩
    · intro z _; exact analyticAt_id
    · intro z hz
      change shear c z = z
      have hz0 : z 0 = 0 := hz
      ext k; fin_cases k
      · simp [shear, hz0]
      · simp [shear, hz0, bumpRatio]
  · have hS1_open : IsOpen (strat 1) := isOpen_ne.preimage (continuous_apply 0)
    refine ⟨strat 1, hS1_open, Set.Subset.rfl, Set.subset_univ _, shear c, ?_, fun _ _ => rfl⟩
    intro z hz
    have hz0 : z 0 ≠ 0 := hz
    have hxy : ¬ ((z 0).re = 0 ∧ (z 0).im = 0) := fun hc => hz0 (Complex.ext hc.1 hc.2)
    have hden : 0 < (z 0).re ^ 4 + (z 0).im ^ 2 := bumpRatio_pos_den hxy
    have h0 : AnalyticAt ℝ (fun w : Fin 2 → ℂ => w 0) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z
    have h1 : AnalyticAt ℝ (fun w : Fin 2 → ℂ => w 1) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z
    have hre : AnalyticAt ℝ (fun w : Fin 2 → ℂ => (w 0).re) z := Complex.reCLM.analyticAt _ |>.comp h0
    have him : AnalyticAt ℝ (fun w : Fin 2 → ℂ => (w 0).im) z := Complex.imCLM.analyticAt _ |>.comp h0
    have hden_an : AnalyticAt ℝ (fun w : Fin 2 → ℂ => (w 0).re ^ 4 + (w 0).im ^ 2) z :=
      (hre.pow 4).add (him.pow 2)
    have hev : ∀ᶠ w in nhds z, 0 < (w 0).re ^ 4 + (w 0).im ^ 2 :=
      hden_an.continuousAt.eventually (lt_mem_nhds hden)
    have hbr_an : AnalyticAt ℝ (fun w : Fin 2 → ℂ => bumpRatio (w 0).re (w 0).im) z := by
      have heq : (fun w : Fin 2 → ℂ => bumpRatio (w 0).re (w 0).im) =ᶠ[nhds z]
          fun w => (w 0).re ^ 5 / ((w 0).re ^ 4 + (w 0).im ^ 2) := by
        filter_upwards [hev] with w hw
        have hne : ¬ ((w 0).re = 0 ∧ (w 0).im = 0) := by
          intro hc; simp [hc.1, hc.2] at hw
        simp [bumpRatio, hne]
      exact ((hre.pow 5).div hden_an hden.ne').congr heq.symm
    exact analyticAt_fin2 h0
      (h1.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp hbr_an)))

private lemma shear_one_not_locallyLipschitz :
    ¬ IsLocallyLipschitzOn Set.univ (shear 1) := by
  intro hLip
  obtain ⟨r, hr, K, hK⟩ := hLip 0 (Set.mem_univ _)
  let δ : ℝ := min (r / 4) (1 / (4 * ((K : ℝ) + 1)))
  have hK1 : 0 < (K : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_r4 : δ ≤ r / 4 := min_le_left _ _
  have hδ_le_K : δ ≤ 1 / (4 * ((K : ℝ) + 1)) := min_le_right _ _
  have hδ_le_14 : δ ≤ 1 / 4 := by
    calc δ ≤ 1 / (4 * ((K : ℝ) + 1)) := hδ_le_K
      _ ≤ 1 / (4 * 1) := by gcongr; linarith [K.coe_nonneg]
      _ = 1 / 4 := by norm_num
  let p : Fin 2 → ℂ := fun i => if i = 0 then (δ : ℂ) else 0
  let q : Fin 2 → ℂ := fun i => if i = 0 then ⟨δ, δ ^ 2⟩ else 0
  have hp_norm : ‖p‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
    intro i; fin_cases i
    · simp [p, abs_of_pos hδ_pos]
    · simp [p, hδ_pos.le]
  have hp_ball : p ∈ Metric.ball 0 r ∩ Set.univ := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hq0_norm : ‖q 0‖ ≤ δ + δ ^ 2 := by
    have hq0 : q 0 = (δ : ℂ) + ((δ ^ 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [q, pow_two]
    rw [hq0]
    calc ‖(δ : ℂ) + ((δ ^ 2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(δ : ℂ)‖ + ‖((δ ^ 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ + δ ^ 2 := by
          simp [abs_of_pos hδ_pos, Complex.norm_I, Complex.norm_real]
  have hq_norm : ‖q‖ ≤ δ + δ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · exact hq0_norm
    · simp [q]; positivity
  have hq_ball : q ∈ Metric.ball 0 r ∩ Set.univ := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  have hdist_pq : dist p q = δ ^ 2 := by
    let d : Fin 2 → ℂ := fun i => if i = 0 then -((δ ^ 2 : ℝ) : ℂ) * Complex.I else 0
    have hpq : p - q = d := by
      ext i; fin_cases i
      · apply Complex.ext <;> simp [p, q, d, pow_two]
      · simp [p, q, d]
    rw [dist_eq_norm, hpq]
    have h0 : ‖d 0‖ = δ ^ 2 := by
      simp [d, Complex.norm_I, Complex.norm_real]
    have h1 : ‖d 1‖ = 0 := by
      simp [d]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (sq_nonneg δ)]
      intro i; fin_cases i
      · exact h0.le
      · change ‖d 1‖ ≤ δ ^ 2
        rw [h1]; exact sq_nonneg δ
    · calc δ ^ 2 = ‖d 0‖ := h0.symm
        _ ≤ ‖d‖ := norm_le_pi_norm d 0
  have hf_diff : δ / 2 ≤ dist (shear 1 p) (shear 1 q) := by
    have hfp : shear 1 p 1 = (δ : ℂ) := by
      simp [shear, p, bumpRatio_zero_right]
    have hfq : shear 1 q 1 = ((δ / 2 : ℝ) : ℂ) := by
      have hne : ¬ (δ = 0 ∧ δ ^ 2 = 0) := fun hc => hδ_pos.ne' hc.1
      have hbr : bumpRatio δ (δ ^ 2) = δ / 2 := by
        rw [bumpRatio, if_neg hne]
        field_simp [hδ_pos.ne']
        ring
      change 0 + (1 : ℂ) * (bumpRatio δ (δ ^ 2) : ℂ) = ((δ / 2 : ℝ) : ℂ)
      rw [hbr]
      simp
    calc δ / 2 = ‖((δ / 2 : ℝ) : ℂ)‖ := by simp [abs_of_pos hδ_pos]
      _ = ‖shear 1 p 1 - shear 1 q 1‖ := by
          rw [hfp, hfq]
          congr 1
          push_cast; ring
      _ ≤ ‖shear 1 p - shear 1 q‖ := norm_le_pi_norm (shear 1 p - shear 1 q) 1
      _ = dist (shear 1 p) (shear 1 q) := (dist_eq_norm _ _).symm
  have h_ineq := hK.dist_le_mul p hp_ball q hq_ball
  rw [hdist_pq] at h_ineq
  have h12 : δ / 2 ≤ (K : ℝ) * δ ^ 2 := hf_diff.trans h_ineq
  have h_div : 1 / 2 ≤ (K : ℝ) * δ := by nlinarith
  have h_upper : (K : ℝ) * δ ≤ 1 / 4 := by
    calc (K : ℝ) * δ ≤ (K : ℝ) * (1 / (4 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le_K K.coe_nonneg
      _ ≤ ((K : ℝ) + 1) * (1 / (4 * ((K : ℝ) + 1))) := by
          gcongr; linarith
      _ = 1 / 4 := by field_simp [hK1.ne']
  linarith

end CounterexampleHelpers

end OMA.S_mo_374688

open OMA.S_mo_374688

theorem OMA.solution : type_of% @OMA.S_mo_374688.main := by
  intro H
  have h := H 2 Set.univ Set.univ (shear 1) (shear (-1))
    isOpen_univ isOpen_univ
    ⟨fun _ _ => Set.mem_univ _,
      fun x _ y _ hxy => by
        have := congrArg (shear (-1)) hxy
        simpa [shear_comp_neg] using this,
      fun y _ => ⟨shear (-1) y, Set.mem_univ _, by
        have := shear_comp_neg (-1) y
        simpa using this⟩⟩
    (fun _ _ => Set.mem_univ _)
    (fun x _ => shear_comp_neg 1 x)
    (fun y _ => by
      have := shear_comp_neg (-1) y
      simpa using this)
    (shear_continuous 1).continuousOn
    (shear_continuous (-1)).continuousOn
    (shear_arc_analytic 1)
    (shear_arc_analytic (-1))
    (shear_semianalytic 1)
    (shear_semianalytic (-1))
    ⟨Fin 2, strat, strat_isComplexAnalytic, shear_piecewiseRealAnalytic 1⟩
    ⟨Fin 2, strat, strat_isComplexAnalytic, shear_piecewiseRealAnalytic (-1)⟩
  exact shear_one_not_locallyLipschitz h
