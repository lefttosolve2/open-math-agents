import OMAStatements.S_arxiv_2407_11739

namespace OMA.P_arxiv_2407_11739

open OMA.S_arxiv_2407_11739 Set

private noncomputable def huber1D (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then t ^ 2 / 2 else δ * |t| - δ ^ 2 / 2

private noncomputable def huberDeriv1D (δ t : ℝ) : ℝ :=
  if t ≤ -δ then -δ else if t ≤ δ then t else δ

private lemma hasDerivAt_huber1D {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (huber1D δ) (huberDeriv1D δ t) t := by
  by_cases h1 : t < -δ
  · have hev : huber1D δ =ᶠ[nhds t] fun x => -δ * x - δ ^ 2 / 2 := by
      filter_upwards [gt_mem_nhds h1] with x hx
      dsimp only [huber1D]
      have hneg : x < 0 := by linarith
      have habs : |x| = -x := abs_of_neg hneg
      rw [if_neg (by linarith : ¬ |x| ≤ δ), habs]; ring
    have hd : HasDerivAt (fun x => -δ * x - δ ^ 2 / 2) (-δ) t := by
      simpa using ((hasDerivAt_id t).const_mul (-δ)).sub_const (δ ^ 2 / 2)
    have hval : huberDeriv1D δ t = -δ := by simp [huberDeriv1D, h1.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · by_cases h2 : δ < t
    · have hev : huber1D δ =ᶠ[nhds t] fun x => δ * x - δ ^ 2 / 2 := by
        filter_upwards [lt_mem_nhds h2] with x hx
        dsimp only [huber1D]
        have hpos : 0 < x := by linarith
        rw [if_neg (by rw [abs_of_pos hpos]; linarith : ¬ |x| ≤ δ), abs_of_pos hpos]
      have hd : HasDerivAt (fun x => δ * x - δ ^ 2 / 2) δ t := by
        simpa using ((hasDerivAt_id t).const_mul δ).sub_const (δ ^ 2 / 2)
      have hval : huberDeriv1D δ t = δ := by
        dsimp only [huberDeriv1D]
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hval]
      exact hd.congr_of_eventuallyEq hev
    · by_cases h3 : t = -δ
      · subst h3
        have hval : huberDeriv1D δ (-δ) = -δ := by simp [huberDeriv1D]
        rw [hval]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨min δ ε, lt_min hδ hε, fun s hs hne => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs] at hs
        have hval0 : huber1D δ (-δ) = δ ^ 2 / 2 := by
          simp [huber1D, abs_of_pos hδ]
        rw [Real.dist_eq, smul_eq_mul, hval0]
        by_cases hs0 : s ≤ 0
        · have habs : |-δ + s| = δ - s := by
            rw [abs_of_neg (by linarith)]; ring
          have hfx : huber1D δ (-δ + s) = δ * (δ - s) - δ ^ 2 / 2 := by
            dsimp only [huber1D]
            by_cases he : s = 0
            · exact (hne he).elim
            · rw [if_neg (by linarith [habs, lt_of_le_of_ne hs0 he] : ¬ |-δ + s| ≤ δ), habs]
          rw [hfx]
          have hne' : s ≠ 0 := hne
          have hsimp : s⁻¹ * (δ * (δ - s) - δ ^ 2 / 2 - δ ^ 2 / 2) - -δ = 0 := by
            field_simp [hne']; ring
          rw [hsimp, abs_zero]
          exact hε
        · push Not at hs0
          have hs_le : s < δ := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hs (min_le_left _ _))
          have hs_le2 : s < ε := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hs (min_le_right _ _))
          have hfx : huber1D δ (-δ + s) = (-δ + s) ^ 2 / 2 := by
            dsimp only [huber1D]
            rw [if_pos (abs_le.mpr ⟨by linarith, by linarith⟩)]
          rw [hfx]
          have hne' : s ≠ 0 := hne
          have hsimp : s⁻¹ * ((-δ + s) ^ 2 / 2 - δ ^ 2 / 2) - -δ = s / 2 := by
            field_simp [hne']; ring
          rw [hsimp, abs_of_pos (by linarith)]
          linarith
      · by_cases h4 : t = δ
        · rw [h4]
          have hval : huberDeriv1D δ δ = δ := by
            dsimp only [huberDeriv1D]
            rw [if_neg (by linarith), if_pos le_rfl]
          rw [hval]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨min δ ε, lt_min hδ hε, fun s hs hne => ?_⟩
          rw [dist_zero_right, Real.norm_eq_abs] at hs
          have hval0 : huber1D δ δ = δ ^ 2 / 2 := by
            simp [huber1D, abs_of_pos hδ]
          rw [Real.dist_eq, smul_eq_mul, hval0]
          by_cases hs0 : 0 ≤ s
          · have hfx : huber1D δ (δ + s) = δ * (δ + s) - δ ^ 2 / 2 := by
              dsimp only [huber1D]
              by_cases he : s = 0
              · exact (hne he).elim
              · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm he)
                rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith : ¬ |δ + s| ≤ δ),
                  abs_of_pos (by linarith)]
            rw [hfx]
            have hne' : s ≠ 0 := hne
            have hsimp : s⁻¹ * (δ * (δ + s) - δ ^ 2 / 2 - δ ^ 2 / 2) - δ = 0 := by
              field_simp [hne']; ring
            rw [hsimp, abs_zero]
            exact hε
          · push Not at hs0
            have hms_lt : -s < δ := by
              have : |s| < δ := lt_of_lt_of_le hs (min_le_left _ _)
              rw [abs_of_neg hs0] at this; exact this
            have hms_eps : -s < ε := by
              have : |s| < ε := lt_of_lt_of_le hs (min_le_right _ _)
              rw [abs_of_neg hs0] at this; exact this
            have hfx : huber1D δ (δ + s) = (δ + s) ^ 2 / 2 := by
              dsimp only [huber1D]
              rw [if_pos (abs_le.mpr ⟨by linarith, by linarith⟩)]
            rw [hfx]
            have hne' : s ≠ 0 := hne
            have hsimp : s⁻¹ * ((δ + s) ^ 2 / 2 - δ ^ 2 / 2) - δ = s / 2 := by
              field_simp [hne']; ring
            rw [hsimp, abs_div, abs_of_neg hs0, abs_of_pos two_pos]
            linarith
        · have hlt1 : -δ < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hlt2 : t < δ := lt_of_le_of_ne (not_lt.mp h2) h4
          have hev : huber1D δ =ᶠ[nhds t] fun x => x ^ 2 / 2 := by
            filter_upwards [Ioo_mem_nhds hlt1 hlt2] with x hx
            dsimp only [huber1D]
            rw [if_pos (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)]
          have hd : HasDerivAt (fun x => x ^ 2 / 2) t t := by
            have := ((hasDerivAt_id t).pow 2).div_const 2
            exact this.congr_deriv (by dsimp only [id_eq]; ring)
          have hval : huberDeriv1D δ t = t := by
            dsimp only [huberDeriv1D]
            rw [if_neg (by linarith), if_pos hlt2.le]
          rw [hval]
          exact hd.congr_of_eventuallyEq hev

private lemma huberDeriv1D_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (huberDeriv1D δ) := by
  intro x y hxy
  dsimp only [huberDeriv1D]
  split_ifs <;> linarith

private lemma huberDeriv1D_lip {δ : ℝ} (hδ : 0 < δ) : LipschitzWith 1 (huberDeriv1D δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  dsimp only [huberDeriv1D]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma huber1D_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ huber1D δ t := by
  dsimp only [huber1D]
  split_ifs with h
  · positivity
  · push Not at h; nlinarith

private lemma huber1D_zero {δ : ℝ} (hδ : 0 < δ) : huber1D δ 0 = 0 := by
  simp [huber1D, hδ.le]

theorem solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα hαeq
  let e₀ : Vec d := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ y : Vec d, inner ℝ e₀ y = y 0 := fun y => by
    simp [e₀, EuclideanSpace.inner_single_left]
  -- Helper: lift a 1D C¹ convex 1-smooth function φ with φ(0)=0, φ≥0 to f(y) = φ(y 0)
  have hlift : ∀ (φ φ' : ℝ → ℝ), (∀ t, HasDerivAt φ (φ' t) t) →
      Monotone φ' → LipschitzWith 1 φ' → (∀ t, 0 ≤ φ t) → φ 0 = 0 →
      let f : Vec d → ℝ := fun y => φ (y 0)
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f 0 ≤ f y) ∧ (∀ y, gradient f y = φ' (y 0) • e₀) := by
    intro φ φ' hφd hmono hlip hnn h0
    let f : Vec d → ℝ := fun y => φ (y 0)
    have hfderiv : ∀ y : Vec d, HasFDerivAt f ((φ' (y 0)) • (innerSL ℝ e₀)) y := fun y => by
      have hproj : HasFDerivAt (fun z : Vec d => z 0) (innerSL ℝ e₀) y := by
        have : (fun z : Vec d => z 0) = (innerSL ℝ e₀) := funext fun z => (he₀_inner z).symm
        rw [this]
        exact (innerSL ℝ e₀).hasFDerivAt
      have hc := (hφd (y 0)).comp_hasFDerivAt y hproj
      refine hc.congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
    have hgrad : ∀ y : Vec d, gradient f y = φ' (y 0) • e₀ := fun y => by
      have hhg : HasGradientAt f (φ' (y 0) • e₀) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hfderiv y).congr_fderiv ?_
        ext v
        simp
      exact hhg.gradient
    have hdiff : Differentiable ℝ f := fun y => (hfderiv y).differentiableAt
    have hconv1D : ConvexOn ℝ Set.univ φ := by
      refine MonotoneOn.convexOn_of_deriv convex_univ
        ((show Differentiable ℝ φ from fun t => (hφd t).differentiableAt).continuous.continuousOn)
        (fun t _ => (hφd t).differentiableAt.differentiableWithinAt) ?_
      intro x _ y _ hxy
      rw [(hφd x).deriv, (hφd y).deriv]
      exact hmono hxy
    have hconv : ConvexOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      dsimp only [f]
      simp only [smul_eq_mul]
      exact hconv1D.2 trivial trivial ha hb hab
    have hgrad_lip : LipschitzWith 1 (gradient f) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hgrad x, hgrad y, dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one,
        NNReal.coe_one, one_mul, Real.norm_eq_abs]
      have h1 : |φ' (x 0) - φ' (y 0)| ≤ |x 0 - y 0| := by
        simpa [Real.dist_eq] using hlip.dist_le_mul (x 0) (y 0)
      have h2 : |x 0 - y 0| ≤ dist x y := by
        rw [dist_eq_norm]
        have := PiLp.norm_apply_le (x - y) (0 : Fin (d + 1))
        simpa [Real.norm_eq_abs] using this
      exact h1.trans h2
    have hmin : ∀ y : Vec d, f 0 ≤ f y := fun y => by
      dsimp only [f]; simp [h0, hnn (y 0)]
    exact ⟨hdiff, hconv, hgrad_lip, hmin, hgrad⟩
  have hden_pos : 0 < 2 * (n : ℝ) * α + 1 := by positivity
  by_cases hcase : 0 < h ∧ h < α
  · -- Case 1: 0 < h < α -> Huber function with δ = 1 / (2 n α + 1)
    let δ : ℝ := 1 / (2 * (n : ℝ) * α + 1)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨hdiff, hconv, hlip, hmin, hgrad⟩ :=
      hlift (huber1D δ) (huberDeriv1D δ) (hasDerivAt_huber1D hδ_pos)
        (huberDeriv1D_mono hδ_pos) (huberDeriv1D_lip hδ_pos)
        (huber1D_nonneg hδ_pos) (huber1D_zero hδ_pos)
    refine ⟨fun y => huber1D δ (y 0), e₀, 0, hdiff, hconv, hlip, hmin,
      by simp [he₀_norm], ?_⟩
    have hiter : ∀ k ≤ n, iterate (fun y => huber1D δ (y 0)) h e₀ k =
        (1 - (k : ℝ) * h * δ) • e₀ := by
      intro k hk
      induction k with
      | zero => simp [iterate]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have hprev := ih hk_le
        dsimp only [iterate] at hprev ⊢
        rw [Function.iterate_succ_apply', hprev, hgrad]
        have ht_ge : δ ≤ 1 - (k : ℝ) * h * δ := by
          have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
          have hkh : (k : ℝ) * h ≤ (n : ℝ) * α :=
            mul_le_mul hk_le_n hcase.2.le hcase.1.le (Nat.cast_nonneg n)
          have hmul : (k : ℝ) * h * δ ≤ (n : ℝ) * α * δ :=
            mul_le_mul_of_nonneg_right hkh hδ_pos.le
          have h1 : 1 - (n : ℝ) * α * δ = ((n : ℝ) * α + 1) * δ := by
            dsimp only [δ]; field_simp [hden_pos.ne']; ring
          have h2 : δ ≤ ((n : ℝ) * α + 1) * δ := by nlinarith
          linarith
        have hcoord : ((1 - (k : ℝ) * h * δ) • e₀) 0 = 1 - (k : ℝ) * h * δ := by
          simp [e₀]
        rw [hcoord]
        have hd_val : huberDeriv1D δ (1 - (k : ℝ) * h * δ) = δ := by
          dsimp only [huberDeriv1D]
          split_ifs <;> linarith
        rw [hd_val, smul_smul, ← sub_smul]
        congr 1
        push_cast
        ring
    rw [hiter n le_rfl]
    have ht_ge : δ ≤ 1 - (n : ℝ) * h * δ := by
      have hmul : (n : ℝ) * h * δ ≤ (n : ℝ) * α * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcase.2.le (Nat.cast_nonneg n)) hδ_pos.le
      have h1 : 1 - (n : ℝ) * α * δ = ((n : ℝ) * α + 1) * δ := by
        dsimp only [δ]; field_simp [hden_pos.ne']; ring
      have h2 : δ ≤ ((n : ℝ) * α + 1) * δ := by nlinarith
      linarith
    have hcoord : ((1 - (n : ℝ) * h * δ) • e₀) 0 = 1 - (n : ℝ) * h * δ := by simp [e₀]
    dsimp only
    simp only [PiLp.zero_apply]
    rw [hcoord, huber1D_zero hδ_pos, sub_zero]
    have hval : huber1D δ (1 - (n : ℝ) * h * δ) = δ * (1 - (n : ℝ) * h * δ) - δ ^ 2 / 2 := by
      dsimp only [huber1D]
      have habs : |1 - (n : ℝ) * h * δ| = 1 - (n : ℝ) * h * δ := abs_of_pos (by linarith)
      split_ifs with hle
      · have heq : 1 - (n : ℝ) * h * δ = δ := le_antisymm (by linarith) ht_ge
        rw [heq]; ring
      · rw [habs]
    rw [hval]
    have h1 : δ * (1 - (n : ℝ) * α * δ) - δ ^ 2 / 2 = 1 / (2 * (2 * (n : ℝ) * α + 1)) := by
      dsimp only [δ]; field_simp [hden_pos.ne']; ring
    have h2 : (n : ℝ) * h * δ ≤ (n : ℝ) * α * δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcase.2.le (Nat.cast_nonneg n)) hδ_pos.le
    nlinarith
  · -- Case 2: h ≤ 0 ∨ α ≤ h -> quadratic φ(t) = t^2 / 2
    obtain ⟨hdiff, hconv, hlip, hmin, hgrad⟩ :=
      hlift (fun t => t ^ 2 / 2) id
        (fun t => ((hasDerivAt_id t).pow 2 |>.div_const 2).congr_deriv (by dsimp only [id_eq]; ring))
        monotone_id LipschitzWith.id (fun t => by positivity) (by norm_num)
    refine ⟨fun y => (y 0) ^ 2 / 2, e₀, 0, hdiff, hconv, hlip, hmin,
      by simp [he₀_norm], ?_⟩
    have hiter : ∀ k : ℕ, iterate (fun y => (y 0) ^ 2 / 2) h e₀ k = (1 - h) ^ k • e₀ := by
      intro k
      induction k with
      | zero => simp [iterate]
      | succ k ih =>
        dsimp only [iterate] at ih ⊢
        rw [Function.iterate_succ_apply', ih, hgrad]
        have hcoord : ((1 - h) ^ k • e₀) 0 = (1 - h) ^ k := by simp [e₀]
        rw [hcoord, id_eq, smul_smul, ← sub_smul, pow_succ]
        congr 1; ring
    rw [hiter n]
    have hcoord : ((1 - h) ^ n • e₀) 0 = (1 - h) ^ n := by simp [e₀]
    dsimp only
    simp only [PiLp.zero_apply]
    rw [hcoord]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    rw [← pow_mul, mul_comm n 2, ← hαeq]
    cases n with
    | zero => simp
    | succ n' =>
      have hα_le2 : α ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hgt1 : 1 < α - 1 := by linarith
        have hpow_ge : 1 ≤ (1 - α) ^ (2 * (n' + 1)) := by
          rw [pow_mul]
          have hsq : 1 ≤ (1 - α) ^ 2 := by nlinarith
          exact one_le_pow₀ hsq
        have hpos : 0 < 2 * ((n' + 1 : ℕ) : ℝ) * α := by positivity
        have hfrac_lt : 1 / (2 * (2 * ((n' + 1 : ℕ) : ℝ) * α + 1)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          linarith
        linarith
      rcases not_and_or.mp hcase with hle0 | hgeα
      · push Not at hle0
        have hsq : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
        rw [pow_mul, pow_mul]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq (n' + 1)) (by norm_num)
      · push Not at hgeα
        have hsq : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
        rw [pow_mul, pow_mul]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq (n' + 1)) (by norm_num)

end OMA.P_arxiv_2407_11739

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main :=
  OMA.P_arxiv_2407_11739.solution
