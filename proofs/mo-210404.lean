import OMAStatements.S_mo_210404

open OMA.S_mo_210404
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_210404.main := by
  intro H
  -- data of the counterexample
  set g : ℝ → ℝ := fun t => t * (1 - t) / (1 + t) with hg
  set T₁ : ℂ → ℂ := fun z => ((g z.re : ℝ) : ℂ) with hT₁
  set T₂ : ℂ → ℂ → ℂ := fun x y => x * Complex.exp (((y.re : ℝ) : ℂ) * Complex.I) with hT₂
  set X : Set ℂ := Metric.closedBall 0 1 with hX
  set Y : Set ℂ := Complex.ofReal '' Set.Icc (0:ℝ) 1 with hY
  set c : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1)) with hc
  have cpos : ∀ n, 0 < c n := fun n => by simp only [hc]; positivity
  have cle : ∀ n, c n ≤ 1 / 2 := fun n => by
    simp only [hc]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set r : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, Real.cos (c k) with hr
  set θ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, c k with hθ
  set y : ℕ → ℂ := fun n => ((2 * c n : ℝ) : ℂ) with hy
  set x : ℕ → ℂ := fun n => ((r n : ℝ) : ℂ) * Complex.exp (((θ n : ℝ) : ℂ) * Complex.I) with hx
  -- exp is 1-Lipschitz on the real line
  have expLip : ∀ a b : ℝ, ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
    intro a b
    have e : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)
        = Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    set t := a - b
    apply le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg t)
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.one_re, Complex.one_im, sub_zero]
    have h1 := Real.sin_sq_add_cos_sq t
    have h2 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hXc : IsCompact X := isCompact_closedBall 0 1
  have hXv : Convex ℝ X := convex_closedBall 0 1
  have hYc : IsCompact Y := isCompact_Icc.image Complex.continuous_ofReal
  have hYv : Convex ℝ Y := by
    have := (convex_Icc (0:ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
    simpa using this
  have gmem : ∀ a ∈ Set.Icc (0:ℝ) 1, g a ∈ Set.Icc (0:ℝ) 1 := by
    rintro a ⟨h0, h1⟩
    simp only [hg]
    constructor
    · exact div_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
    · rw [div_le_one (by linarith)]; nlinarith
  have hmaps : Set.MapsTo T₁ Y Y := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨g a, gmem a ha, by simp [hT₁]⟩
  have hlip1 : LipschitzOnWith 1 T₁ Y := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [hT₁, Complex.ofReal_re, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, NNReal.coe_one, one_mul]
    obtain ⟨a0, a1⟩ := ha
    obtain ⟨b0, b1⟩ := hb
    have key : g a - g b = (a - b) * ((1 - a - b - a * b) / ((1 + a) * (1 + b))) := by
      simp only [hg]; field_simp; ring
    rw [key, abs_mul]
    have hc1 : |(1 - a - b - a * b) / ((1 + a) * (1 + b))| ≤ 1 := by
      rw [abs_le]
      have hp : 0 < (1 + a) * (1 + b) := by positivity
      constructor
      · rw [le_div_iff₀ hp]; nlinarith [mul_nonneg a0 b0]
      · rw [div_le_one hp]; nlinarith [mul_nonneg a0 b0]
    nlinarith [abs_nonneg (a - b)]
  have hT₂X : ∀ x ∈ X, ∀ y ∈ Y, T₂ x y ∈ X := by
    intro x hx y _
    simp only [hX, Metric.mem_closedBall, dist_zero_right, hT₂, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hx ⊢
    exact hx
  have hlip2 : ∀ y ∈ Y, LipschitzOnWith 1 (fun x => T₂ x y) X := by
    intro y _
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ b _
    simp only [hT₂, Complex.dist_eq, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      NNReal.coe_one, one_mul, le_refl]
  have hlip3 : ∃ L : NNReal, ∀ x ∈ X, LipschitzOnWith L (T₂ x) Y := by
    refine ⟨1, fun x hx => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_⟩
    simp only [hX, Metric.mem_closedBall, dist_zero_right] at hx
    simp only [hT₂, Complex.dist_eq, ← mul_sub, norm_mul, NNReal.coe_one, one_mul]
    calc ‖x‖ * ‖Complex.exp (↑a.re * Complex.I) - Complex.exp (↑b.re * Complex.I)‖
        ≤ 1 * |a.re - b.re| := mul_le_mul hx (expLip _ _) (norm_nonneg _) zero_le_one
      _ = |(a - b).re| := by simp
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
  have hx0 : x 0 ∈ X := by
    simp [hx, hX, hr, hθ]
  have hy0 : y 0 ∈ Y := ⟨1, ⟨zero_le_one, le_refl _⟩, by simp [hy, hc]⟩
  have hyrec : ∀ n, y (n + 1) = (1 - 1/2 : ℝ) • y n + (1/2 : ℝ) • T₁ (y n) := by
    intro n
    simp only [hy, hT₁, Complex.ofReal_re, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    simp only [hc, hg]
    push_cast
    field_simp
    ring
  have half : ∀ (z : ℂ) (s : ℝ), (1 - 1/2 : ℝ) • z + (1/2 : ℝ) • (z * Complex.exp (((2 * s : ℝ) : ℂ) * Complex.I))
      = z * (((Real.cos s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
    intro z s
    have hE : Complex.exp (((2 * s : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have hFE : Complex.exp (-(s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [hE, Complex.ofReal_cos, Complex.cos, Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination (-(1/2) * z) * hFE
  have hxrec : ∀ n, x (n + 1) = (1 - 1/2 : ℝ) • x n + (1/2 : ℝ) • T₂ (x n) (y n) := by
    intro n
    simp only [hT₂, hy, Complex.ofReal_re]
    rw [half]
    simp only [hx, hr, hθ, Finset.prod_range_succ, Finset.sum_range_succ]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  obtain ⟨xbar, ybar, -, -, hxlim, -⟩ :=
    H ℂ X Y hXc hXv hYc hYv T₁ T₂ hmaps hlip1 hT₂X hlip2 hlip3 (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) x y hx0 hy0 hyrec hxrec
  -- estimates on r and θ
  have cosc : ∀ k, 1 - c k ^ 2 / 2 ≤ Real.cos (c k) ∧ Real.cos (c k) ≤ 1 :=
    fun k => ⟨Real.one_sub_sq_div_two_le_cos, Real.cos_le_one _⟩
  have sumsq : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 / 2 ≤ 1/4 - 1 / (4 * ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : c n ^ 2 / 2 ≤ 1 / (4 * ((n : ℝ) + 1)) - 1 / (4 * (((n + 1 : ℕ) : ℝ) + 1)) := by
        simp only [hc]; push_cast
        have e1 : (1 / (2 * ((n:ℝ) + 1))) ^ 2 / 2 = 1 / (8 * ((n:ℝ) + 1) ^ 2) := by field_simp; ring
        have e2 : 1 / (4 * ((n:ℝ) + 1)) - 1 / (4 * ((n:ℝ) + 1 + 1))
            = 1 / (4 * ((n:ℝ) + 1) * ((n:ℝ) + 2)) := by field_simp; ring
        rw [e1, e2]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  have rbd : ∀ n, 0 ≤ r n ∧ r n ≤ 1 ∧ 1 - ∑ k ∈ Finset.range n, c k ^ 2 / 2 ≤ r n := by
    intro n
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      obtain ⟨c1, c2⟩ := cosc n
      have c0 : 0 ≤ c n ^ 2 / 2 := by positivity
      have c3 : c n ^ 2 / 2 ≤ 1 := by nlinarith [cle n, cpos n]
      have hrs : r (n + 1) = r n * Real.cos (c n) := by simp only [hr, Finset.prod_range_succ]
      rw [hrs, Finset.sum_range_succ]
      refine ⟨mul_nonneg h0 (by linarith), by nlinarith, ?_⟩
      nlinarith
  have rge : ∀ n, 3/4 ≤ r n := by
    intro n
    have h1 := (rbd n).2.2
    have h2 := sumsq n
    have : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    linarith
  have θstep : ∀ n, θ (n + 1) = θ n + c n := fun n => by simp only [hθ, Finset.sum_range_succ]
  have θtend : Tendsto θ atTop atTop := by
    have h := Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine h.congr fun n => ?_
    simp only [hθ, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have cross : ∀ N : ℕ, ∀ t : ℝ, θ N ≤ t → ∃ n, N ≤ n ∧ t ≤ θ n ∧ θ n ≤ t + 1/2 := by
    intro N t ht
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (θtend.eventually (Filter.eventually_ge_atTop t))
    have ex : ∃ m, t ≤ θ (N + m) := ⟨M, hM _ (by omega)⟩
    classical
    refine ⟨N + Nat.find ex, by omega, Nat.find_spec ex, ?_⟩
    rcases hm : Nat.find ex with _ | k
    · simp only [Nat.add_zero]; linarith
    · have hk : ¬ t ≤ θ (N + k) := Nat.find_min ex (by omega)
      rw [show N + (k + 1) = (N + k) + 1 by ring, θstep]
      linarith [cle (N + k)]
  have xre : ∀ n, (x n).re = r n * Real.cos (θ n) := by
    intro n
    simp only [hx, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre := (Complex.continuous_re.tendsto xbar).comp hxlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hre (1/2) (by norm_num)
  set k : ℕ := ⌈θ N⌉₊ + 1 with hk
  have hkθ : θ N + 1 ≤ (k : ℝ) := by
    simp only [hk]; push_cast; linarith [Nat.le_ceil (θ N)]
  have hk1 : (1 : ℝ) ≤ k := by simp only [hk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈θ N⌉₊]
  have pi3 := Real.pi_gt_three
  have hθN0 : 0 ≤ θ N := Finset.sum_nonneg fun i _ => (cpos i).le
  obtain ⟨n1, hn1N, hn1a, hn1b⟩ := cross N ((k : ℝ) * (2 * Real.pi) - 1/4) (by nlinarith)
  obtain ⟨n2, hn2N, hn2a, hn2b⟩ := cross N ((k : ℝ) * (2 * Real.pi) + Real.pi - 1/4) (by nlinarith)
  have cos1 : 31/32 ≤ Real.cos (θ n1) := by
    have e : θ n1 = (θ n1 - k * (2 * Real.pi)) + k * (2 * Real.pi) := by ring
    rw [e, Real.cos_add_nat_mul_two_pi]
    have := Real.one_sub_sq_div_two_le_cos (x := θ n1 - k * (2 * Real.pi))
    nlinarith
  have cos2 : Real.cos (θ n2) ≤ -(31/32) := by
    have e : θ n2 = (θ n2 - Real.pi - k * (2 * Real.pi)) + Real.pi + k * (2 * Real.pi) := by ring
    rw [e, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    have := Real.one_sub_sq_div_two_le_cos (x := θ n2 - Real.pi - k * (2 * Real.pi))
    nlinarith
  have d1 := hN n1 hn1N
  have d2 := hN n2 hn2N
  simp only [Function.comp, Real.dist_eq, xre] at d1 d2
  have r1 := rge n1
  have r2 := rge n2
  have r1' := (rbd n1).2.1
  have r2' := (rbd n2).2.1
  have p1 : 93/128 ≤ r n1 * Real.cos (θ n1) := by nlinarith
  have p2 : r n2 * Real.cos (θ n2) ≤ -(93/128) := by nlinarith
  have := abs_lt.mp d1
  have := abs_lt.mp d2
  linarith

