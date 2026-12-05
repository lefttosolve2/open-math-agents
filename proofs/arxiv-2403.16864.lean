import OMAStatements.S_arxiv_2403_16864

/-!
For the parameters (μ₁, μ₂, L₁, L₂) = (-1, 2, 3, 4), the global
minimization step improves the coefficient in (2) already at N = 1.
The proof combines the two-point curvature bounds with the smooth upper
bound evaluated at a gradient step for the first subproblem.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace DCATightness

open OMA.S_arxiv_2403_16864

private theorem sq_sub_smul {n : ℕ} (u v : Space n) (a : ℝ) :
    ‖u - a • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * a * ⟪u, v⟫ + a ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

private theorem interpolation {n : ℕ} {μ l : ℝ} {f : Space n → ℝ}
    {x y gx gy : Space n} (hl : 0 < l) (hc : 0 < l⁻¹ - μ)
    (hx : Subgrad μ l f x gx) (hy : Subgrad μ l f y gy) :
    μ / 2 * ‖x - y‖ ^ 2 + (l⁻¹ - μ)⁻¹ / 2 *
      ‖(gx - gy) - μ • (x - y)‖ ^ 2 ≤ f x - f y - ⟪gy, x - y⟫ := by
  let d := x - y
  let u := (gx - gy) - μ • d
  let a := (l⁻¹ - μ)⁻¹
  let z := x - a • u
  have hzx : z - x = -a • u := by dsimp [z]; rw [neg_smul]; abel
  have hzy : z - y = d - a • u := by dsimp [z, d]; abel
  have hzx2 : ‖z - x‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by
    rw [hzx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have a_eq : (l⁻¹ - μ) * a = 1 := mul_inv_cancel₀ (ne_of_gt hc)
  have hcoef : l⁻¹ * a ^ 2 - μ * a ^ 2 = a := by linear_combination a * a_eq
  have hu : ⟪gx, u⟫ - ⟪gy, u⟫ - μ * ⟪d, u⟫ = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u]
    conv_rhs => change ⟪(gx - gy) - μ • d, u⟫
    rw [inner_sub_left (gx - gy) (μ • d) u, inner_sub_left gx gy u, real_inner_smul_left]
  have hlo := (hy z).1
  have hup := (hx z).2 hl
  rw [hzx2, hzx, real_inner_smul_right] at hup
  rw [hzy, sq_sub_smul d u a, inner_sub_right gy d (a • u),
    real_inner_smul_right gy u a] at hlo
  change μ / 2 * ‖d‖ ^ 2 + a / 2 * ‖u‖ ^ 2 ≤ f x - f y - ⟪gy, d⟫
  nlinarith only [hlo, hup, congrArg (fun t : ℝ => t * ‖u‖ ^ 2) hcoef,
    congrArg (fun t : ℝ => a * t) hu]

private theorem global_bound {n : ℕ} {f : Space n → ℝ} {x y g h : Space n}
    (hx : Subgrad (-1) (1 / 3) f x g)
    (hy : ∀ w, f y - ⟪h, y⟫ ≤ f w - ⟪h, w⟫) :
    ‖g - h‖ ^ 2 / 3 ≤ 2 * (f x - f y - ⟪h, x - y⟫) := by
  let u := g - h
  let w := x - (1 / 3 : ℝ) • u
  have hw : w - x = (-1 / 3 : ℝ) • u := by dsimp [w]; rw [neg_div, neg_smul]; abel
  have hi : ⟪g, u⟫ - ⟪h, u⟫ = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u]
    exact (inner_sub_left g h u).symm
  have hup := (hx w).2 (by norm_num)
  rw [hw, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hup
  have hmin := hy w
  dsimp [w] at hmin
  rw [inner_sub_right, real_inner_smul_right] at hmin
  change ‖u‖ ^ 2 / 3 ≤ 2 * (f x - f y - ⟪h, x - y⟫)
  rw [inner_sub_right]
  norm_num at hup
  linarith only [hi, hup, hmin]

private theorem one_step {n : ℕ} {f₁ f₂ : Space n → ℝ} {x y gx gy hx hy : Space n}
    (s₁x : Subgrad (-1) (1 / 3) f₁ x gx) (s₁y : Subgrad (-1) (1 / 3) f₁ y gy)
    (s₂x : Subgrad 2 (1 / 4) f₂ x hx) (s₂y : Subgrad 2 (1 / 4) f₂ y hy)
    (hmin : ∀ w, f₁ y - ⟪hx, y⟫ ≤ f₁ w - ⟪hx, w⟫) :
    (29 / 60 : ℝ) * ‖gx - hx‖ ^ 2 + (13 / 106 : ℝ) * ‖gy - hy‖ ^ 2 ≤
      2 * (f₁ x - f₂ x - (f₁ y - f₂ y)) := by
  have hstat := global_bound s₁y hmin
  simp only [sub_self, inner_zero_right] at hstat
  have hg : gy = hx := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [hstat, norm_nonneg (gy - hx)]
  subst gy
  let d := x - y
  let u := gx - hx
  let v := hx - hy
  have h₁ := interpolation (by norm_num) (by norm_num) s₁x s₁y
  have h₁' := interpolation (by norm_num) (by norm_num) s₁y s₁x
  have h₂ := interpolation (by norm_num) (by norm_num) s₂y s₂x
  have hglob := global_bound s₁x hmin
  have hdx : y - x = -d := by dsimp [d]; abel
  have hux : hx - gx = -u := by dsimp [u]; abel
  have hvx : hy - hx = -v := by dsimp [v]; abel
  have hu₁ : (hx - gx) - (-1 : ℝ) • (y - x) = -(u - (-1 : ℝ) • d) := by
    calc
      _ = -u - -((-1 : ℝ) • d) := congrArg₂ (· - ·) hux (by rw [hdx, smul_neg])
      _ = _ := by abel
  have hv₂ : (hy - hx) - (2 : ℝ) • (y - x) = -(v - (2 : ℝ) • d) := by
    calc
      _ = -v - -((2 : ℝ) • d) := congrArg₂ (· - ·) hvx (by rw [hdx, smul_neg])
      _ = _ := by abel
  rw [hu₁, hdx, norm_neg, norm_neg, inner_neg_right] at h₁'
  rw [hv₂, hdx, norm_neg, norm_neg, inner_neg_right] at h₂
  change (-1 : ℝ) / 2 * ‖d‖ ^ 2 + ((1 / 3 : ℝ)⁻¹ - (-1))⁻¹ / 2 *
    ‖u - (-1 : ℝ) • d‖ ^ 2 ≤ f₁ x - f₁ y - ⟪hx, d⟫ at h₁
  rw [sq_sub_smul] at h₁ h₁' h₂
  norm_num at h₁ h₁' h₂
  have hi : ⟪gx, d⟫ - ⟪hx, d⟫ = ⟪u, d⟫ := (inner_sub_left gx hx d).symm
  have hsq := sq_sub_smul d v (20 / 53)
  rw [real_inner_comm v d] at hsq
  have hn : 0 ≤ ‖d - (20 / 53 : ℝ) • v‖ ^ 2 := sq_nonneg _
  change ‖u‖ ^ 2 / 3 ≤ 2 * (f₁ x - f₁ y - ⟪hx, d⟫) at hglob
  change (29 / 60 : ℝ) * ‖u‖ ^ 2 + (13 / 106 : ℝ) * ‖v‖ ^ 2 ≤ _
  linarith only [h₁, h₁', h₂, hglob, hi, hsq, hn]

end DCATightness

open OMA.S_arxiv_2403_16864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_16864.main) := by
  intro ht
  have hd : domain .p4 (-1) 2 (1 / 3) (1 / 4) := by
    norm_num [domain, domainThree, threshold]
  have hr : rate .p4 (-1) 2 (1 / 3) (1 / 4) < (1927 / 3180 : ℝ) := by
    norm_num [rate, rateThree, threshold]
  obtain ⟨d, f₁, f₂, x, g₁, g₂, _, _, _, ⟨hs, hm⟩, h⟩ :=
    ht .p4 (-1) 2 (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl (by norm_num)) hd 1 (by decide) _ hr
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  norm_num at h0 h1
  have hb := DCATightness.one_step (hs 0 (by decide)).1 (hs 1 (by decide)).1
    (hs 0 (by decide)).2 (hs 1 (by decide)).2 (hm 0 (by decide))
  by_cases hh : ‖g₁ 0 - g₂ 0‖ ^ 2 ≤ ‖g₁ 1 - g₂ 1‖ ^ 2
  · linarith only [hb, hh, h0]
  · push Not at hh
    linarith only [hb, hh, h1]

