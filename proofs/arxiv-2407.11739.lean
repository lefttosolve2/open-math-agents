import OMAStatements.S_arxiv_2407_11739

namespace OMA.ArXiv2407_11739Proof

open OMA.S_arxiv_2407_11739 Function InnerProductSpace Set
open scoped Interval

lemma lift_profile (d n : ℕ) (h b : ℝ) (q g : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt q (g t) t) (hm : Monotone g)
    (hl : LipschitzWith 1 g) (hg : g 0 = 0)
    (hb : b ≤ q ((fun t => t - h * g t)^[n] 1) - q 0) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      b ≤ f (iterate f h x n) - f minimizer := by
  let e : Vec d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let p : Vec d →L[ℝ] ℝ := innerSL ℝ e
  have hp : p e = 1 := by
    change ⟪e, e⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  let f : Vec d → ℝ := q ∘ p
  have hf (y : Vec d) : HasGradientAt f (g (p y) • e) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : toDual ℝ (Vec d) (g (p y) • e) = g (p y) • p := by
      ext z
      simp [p]
    rw [hmap]
    exact (hd (p y)).comp_hasFDerivAt y p.hasFDerivAt
  have hgrad (y : Vec d) : gradient f y = g (p y) • e := (hf y).gradient
  have hderiv : deriv q = g := funext fun t => (hd t).deriv
  have hconv : ConvexOn ℝ univ q :=
    Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) (hderiv.symm ▸ hm)
  have hmin : IsMinOn q univ 0 :=
    hconv.isMinOn_of_rightDeriv_eq_zero (by simp)
      (((hd 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).trans hg)
  refine ⟨f, e, 0, fun y => (hf y).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [f] using hconv.comp_linearMap p.toLinearMap
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [NNReal.coe_one, one_mul, hgrad, dist_eq_norm, ← sub_smul, norm_smul, he,
      mul_one, Real.norm_eq_abs]
    have habs : |g (p y) - g (p z)| ≤ |p y - p z| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl.dist_le_mul (p y) (p z)
    refine habs.trans ?_
    rw [← map_sub]
    change |⟪e, y - z⟫_ℝ| ≤ ‖y - z‖
    simpa only [he, one_mul] using abs_real_inner_le_norm e (y - z)
  · intro y
    simpa [f, Function.comp_apply] using hmin (mem_univ (p y))
  · simpa only [sub_zero, he] using (le_rfl : (1 : ℝ) ≤ 1)
  · have hiter (k : ℕ) : p (iterate f h e k) = (fun t => t - h * g t)^[k] 1 := by
      induction k with
      | zero => simpa [iterate] using hp
      | succ k ih =>
        rw [iterate, Function.iterate_succ_apply', Function.iterate_succ_apply']
        change p (iterate f h e k - h • gradient f (iterate f h e k)) = _
        rw [hgrad, map_sub, map_smul, map_smul, hp, ih]
        simp
    simpa only [f, Function.comp_apply, map_zero, hiter] using hb

noncomputable def clipped (δ t : ℝ) : ℝ := min δ (max (-δ) t)

noncomputable def huber (δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, clipped δ s

lemma clipped_lipschitz (δ : ℝ) : LipschitzWith 1 (clipped δ) := by
  change LipschitzWith 1 (fun t => min δ (max (-δ) t))
  simpa only [min_comm δ, id_eq] using
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_max (-δ)).min_const δ

lemma clipped_of_le {δ t : ℝ} (ht : δ ≤ t) : clipped δ t = δ :=
  min_eq_left (ht.trans (le_max_right _ _))

lemma huber_deriv (δ t : ℝ) : HasDerivAt (huber δ) (clipped δ t) t := by
  have hc := (clipped_lipschitz δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma huber_of_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ t) :
    huber δ t = δ * t - δ ^ 2 / 2 := by
  have hc := (clipped_lipschitz δ).continuous
  have h₁ : (∫ s in (0 : ℝ)..δ, clipped δ s) = ∫ s in (0 : ℝ)..δ, s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hδ] at hs
    have hlow : -δ ≤ s := by linarith [hs.1]
    rw [clipped, max_eq_right hlow, min_eq_right hs.2]
  have h₂ : (∫ s in δ..t, clipped δ s) = ∫ _ in δ..t, δ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact clipped_of_le hs.1
  rw [huber, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ t), h₁, h₂,
    integral_id, intervalIntegral.integral_const]
  rw [smul_eq_mul]
  ring

lemma quadratic_iterate (h : ℝ) (k : ℕ) :
    (fun t : ℝ => t - h * t)^[k] 1 = (1 - h) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    rw [ih]
    ring

lemma quadratic_case (d n : ℕ) (α h : ℝ) (ha : 1 ≤ α)
    (hc : (1 - α) ^ (2 * n) / 2 = 1 / (2 * (2 * (n : ℝ) * α + 1)))
    (hh : α - 1 ≤ |1 - h|) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  refine lift_profile d n h _ (fun t => t ^ 2 / 2) id ?_ monotone_id LipschitzWith.id rfl ?_
  · intro t
    have hq := ((hasDerivAt_id' t).fun_pow 2).div_const 2
    have hvalue : (↑(2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1 / 2 = t := by
      norm_num
    rwa [hvalue] at hq
  · change _ ≤ ((fun t : ℝ => t - h * t)^[n] 1) ^ 2 / 2 - 0 ^ 2 / 2
    rw [quadratic_iterate, ← pow_mul, mul_comm n 2, ← hc]
    have habs : |1 - α| = α - 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr ha)]
      ring
    have hpow := pow_le_pow_left₀ (abs_nonneg (1 - α)) (habs.symm ▸ hh) (2 * n)
    rw [pow_abs, pow_abs, abs_of_nonneg ((even_two_mul n).pow_nonneg (1 - α)),
      abs_of_nonneg ((even_two_mul n).pow_nonneg (1 - h))] at hpow
    linarith

lemma huber_case (d n : ℕ) (α h : ℝ) (ha : 1 ≤ α) (hh : h ≤ α) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  let δ : ℝ := 1 / (2 * (n : ℝ) * α + 1)
  have hna : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hden : 0 < 2 * (n : ℝ) * α + 1 := by linarith
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hδden : δ * (2 * (n : ℝ) * α + 1) = 1 := (div_mul_cancel₀ _ hden.ne')
  have hδone : δ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hpoints (k : ℕ) (hk : k ≤ n) : (1 + δ) / 2 ≤ 1 - (k : ℝ) * h * δ := by
    have hka : (k : ℝ) * h ≤ (n : ℝ) * α := calc
      _ ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hka hδ.le
    nlinarith only [hmul, hδden]
  have hiter (k : ℕ) (hk : k ≤ n) :
      (fun t => t - h * clipped δ t)^[k] 1 = 1 - (k : ℝ) * h * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkprev := Nat.le_of_succ_le hk
      have hkδ : δ ≤ 1 - (k : ℝ) * h * δ := by linarith [hpoints k hkprev]
      rw [Function.iterate_succ_apply']
      change (fun t => t - h * clipped δ t)^[k] 1 -
        h * clipped δ ((fun t => t - h * clipped δ t)^[k] 1) = _
      rw [ih hkprev, clipped_of_le hkδ, Nat.cast_succ]
      ring
  have hlast := hpoints n le_rfl
  have hlastδ : δ ≤ 1 - (n : ℝ) * h * δ := by linarith
  have hb : 1 / (2 * (2 * (n : ℝ) * α + 1)) = δ / 2 := by
    dsimp [δ]
    rw [div_mul_eq_div_div_swap]
  rw [hb]
  refine lift_profile d n h _ (huber δ) (clipped δ) (huber_deriv δ) ?_
    (clipped_lipschitz δ) ?_ ?_
  · intro x y hxy
    exact min_le_min le_rfl (max_le_max le_rfl hxy)
  · simp [clipped, max_eq_right (by linarith : -δ ≤ 0), min_eq_right hδ.le]
  · rw [hiter n le_rfl, huber_of_le hδ.le hlastδ]
    have hzero : huber δ 0 = 0 := by simp [huber]
    rw [hzero]
    have hmul := mul_le_mul_of_nonneg_left hlast hδ.le
    nlinarith only [hmul]

end OMA.ArXiv2407_11739Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h ha hc
  by_cases hh : α - 1 ≤ |1 - h|
  · exact OMA.ArXiv2407_11739Proof.quadratic_case d n α h ha hc hh
  · have hstep : h ≤ α := by
      have habs := neg_abs_le (1 - h)
      linarith [lt_of_not_ge hh]
    exact OMA.ArXiv2407_11739Proof.huber_case d n α h ha hstep
