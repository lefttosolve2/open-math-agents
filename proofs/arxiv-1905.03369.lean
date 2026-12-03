import OMAStatements.S_arxiv_1905_03369

namespace OMA.X_arxiv_1905_03369

open OMA.S_arxiv_1905_03369

theorem one_le_inf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  simp

theorem row_smooth {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => G (y, t)) :=
  hG.comp (contDiff_id.prodMk contDiff_const)

theorem col_smooth {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (x : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => G (x, s)) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

theorem deriv_row {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (x t : ℝ) :
    deriv (fun y => G (y, t)) x = fderiv ℝ G (x, t) (1, 0) := by
  have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h2 := ((hG.differentiable one_le_inf) (x, t)).hasFDerivAt
  exact (h2.comp_hasDerivAt x h1).deriv

theorem deriv_col {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (x t : ℝ) :
    deriv (fun s => G (x, s)) t = fderiv ℝ G (x, t) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 := ((hG.differentiable one_le_inf) (x, t)).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv

theorem fd_smooth' {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ G) :=
  hG.fderiv_right (by exact_mod_cast le_rfl)

theorem fd_smooth {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (v : ℝ × ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ G p v) :=
  (fd_smooth' hG).clm_apply contDiff_const

theorem mixed {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (x t : ℝ) :
    deriv (fun s => fderiv ℝ G (x, s) (1, 0)) t =
      deriv (fun y => fderiv ℝ G (y, t) (0, 1)) x := by
  rw [deriv_col (fd_smooth hG (1, 0)), deriv_row (fd_smooth hG (0, 1))]
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
    ((fd_smooth' hG).differentiable one_le_inf) (x, t)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ∞)) ≤ ⊤))).eq _ _

theorem it3 (f : ℝ → ℝ) : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

theorem kdv (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2))
    (hm : IsMKdV q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + σ * dx q x t) := by
  intro x t
  set Q : ℝ × ℝ → ℝ := fun p => q p.1 p.2 with hQ
  have hdx : ∀ x t, dx q x t = fderiv ℝ Q (x, t) (1, 0) := fun x t => deriv_row hq x t
  have hdt : ∀ x t, dt q x t = fderiv ℝ Q (x, t) (0, 1) := fun x t => deriv_col hq x t
  -- the row function and its derivatives
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => q y t) := row_smooth hq t
  have hf1 := (contDiff_infty_iff_deriv.mp hf).2
  have hf2 := (contDiff_infty_iff_deriv.mp hf1).2
  have hf3 := (contDiff_infty_iff_deriv.mp hf2).2
  have d0 := (contDiff_infty_iff_deriv.mp hf).1
  have d1 := (contDiff_infty_iff_deriv.mp hf1).1
  have d2 := (contDiff_infty_iff_deriv.mp hf2).1
  have d3 := (contDiff_infty_iff_deriv.mp hf3).1
  set f : ℝ → ℝ := fun y => q y t with hfdef
  -- the column functions
  have c0 : DifferentiableAt ℝ (fun s => q x s) t :=
    ((col_smooth hq x).differentiable one_le_inf) t
  have c1 : DifferentiableAt ℝ (fun s => dx q x s) t := by
    have : (fun s => dx q x s) = fun s => fderiv ℝ Q (x, s) (1, 0) := funext fun s => hdx x s
    rw [this]
    exact ((col_smooth (fd_smooth hq (1, 0)) x).differentiable one_le_inf) t
  have g0 : Differentiable ℝ (fun y => dt q y t) := by
    have : (fun y => dt q y t) = fun y => fderiv ℝ Q (y, t) (0, 1) := funext fun y => hdt y t
    rw [this]
    exact (row_smooth (fd_smooth hq (0, 1)) t).differentiable one_le_inf
  -- time derivative of u
  have e1 : dt (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * q x t * dt q x t + σ * deriv (fun y => dt q y t) x := by
    have hmix : deriv (fun s => dx q x s) t = deriv (fun y => dt q y t) x := by
      have a1 : (fun s => dx q x s) = fun s => fderiv ℝ Q (x, s) (1, 0) :=
        funext fun s => hdx x s
      have a2 : (fun y => dt q y t) = fun y => fderiv ℝ Q (y, t) (0, 1) :=
        funext fun y => hdt y t
      rw [a1, a2]
      exact mixed hq x t
    have h := (c0.hasDerivAt.pow 2).add (c1.hasDerivAt.const_mul σ)
    rw [← hmix]
    exact (h.congr_deriv (g' := 2 * q x t * deriv (fun s => q x s) t +
      σ * deriv (fun s => dx q x s) t) (by norm_num)).deriv
  -- space derivatives of u
  have h1 : ∀ y, HasDerivAt (fun y => f y ^ 2 + σ * deriv f y)
      (2 * f y * deriv f y + σ * deriv (deriv f) y) y := fun y =>
    (((d0 y).hasDerivAt.pow 2).add ((d1 y).hasDerivAt.const_mul σ)).congr_deriv (by norm_num)
  have h2 : ∀ y, HasDerivAt (fun y => 2 * f y * deriv f y + σ * deriv (deriv f) y)
      (2 * deriv f y * deriv f y + 2 * f y * deriv (deriv f) y +
        σ * deriv (deriv (deriv f)) y) y := fun y =>
    ((((d0 y).hasDerivAt.const_mul 2).mul (d1 y).hasDerivAt).add
      ((d2 y).hasDerivAt.const_mul σ)).congr_deriv (by ring)
  have h3 : ∀ y, HasDerivAt (fun y => 2 * deriv f y * deriv f y + 2 * f y * deriv (deriv f) y +
        σ * deriv (deriv (deriv f)) y)
      (6 * deriv f y * deriv (deriv f) y + 2 * f y * deriv (deriv (deriv f)) y +
        σ * deriv (deriv (deriv (deriv f))) y) y := fun y =>
    (((((d1 y).hasDerivAt.const_mul 2).mul (d1 y).hasDerivAt).add
      (((d0 y).hasDerivAt.const_mul 2).mul (d2 y).hasDerivAt)).add
      ((d3 y).hasDerivAt.const_mul σ)).congr_deriv (by ring)
  have D1 : deriv (fun y => f y ^ 2 + σ * deriv f y) =
      fun y => 2 * f y * deriv f y + σ * deriv (deriv f) y := funext fun y => (h1 y).deriv
  have D2 : deriv (fun y => 2 * f y * deriv f y + σ * deriv (deriv f) y) =
      fun y => 2 * deriv f y * deriv f y + 2 * f y * deriv (deriv f) y +
        σ * deriv (deriv (deriv f)) y := funext fun y => (h2 y).deriv
  have e2 : dx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * f x * deriv f x + σ * deriv (deriv f) x := (h1 x).deriv
  have e3 : dxxx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      6 * deriv f x * deriv (deriv f) x + 2 * f x * deriv (deriv (deriv f)) x +
        σ * deriv (deriv (deriv (deriv f))) x := by
    show iteratedDeriv 3 (fun y => f y ^ 2 + σ * deriv f y) x = _
    rw [it3, D1, D2]
    exact (h3 x).deriv
  -- x-derivative of the mKdV expression
  have hz : (fun y => dt q y t - 6 * f y ^ 2 * deriv f y + deriv (deriv (deriv f)) y) =
      fun _ => 0 := by
    funext y
    have := hm y t
    unfold dxxx at this
    rw [it3] at this
    exact this
  have hM := ((g0 x).hasDerivAt.sub ((((d0 x).hasDerivAt.pow 2).const_mul 6).mul
    (d1 x).hasDerivAt)).add (d3 x).hasDerivAt
  have hM' : HasDerivAt (fun y => dt q y t - 6 * f y ^ 2 * deriv f y +
      deriv (deriv (deriv f)) y) _ x := hM
  rw [hz] at hM'
  have e4 := (hasDerivAt_const x (0 : ℝ)).unique hM'
  have e5 : dt q x t - 6 * f x ^ 2 * deriv f x + deriv (deriv (deriv f)) x = 0 := by
    have := hm x t
    unfold dxxx at this
    rw [it3] at this
    exact this
  rw [e1, e2, e3]
  show 2 * f x * dt q x t + σ * deriv (fun y => dt q y t) x -
      6 * (f x ^ 2 + σ * deriv f x) * (2 * f x * deriv f x + σ * deriv (deriv f) x) +
      (6 * deriv f x * deriv (deriv f) x + 2 * f x * deriv (deriv (deriv f)) x +
        σ * deriv (deriv (deriv (deriv f))) x) = 0
  norm_num at e4
  linear_combination (2 * f x) * e5 - σ * e4 +
    (-6 * deriv f x * deriv (deriv f) x) * hσ

theorem X_main : ∀ q : ℝ → ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2) → IsMKdV q →
    IsKdV (fun x t => q x t ^ 2 - dx q x t) ∧ IsKdV (fun x t => q x t ^ 2 + dx q x t) := by
  intro q hq hm
  constructor
  · have h := kdv q hq hm (-1) (by norm_num)
    have e : (fun x t => q x t ^ 2 - dx q x t) = (fun x t => q x t ^ 2 + (-1) * dx q x t) := by
      funext x t; ring
    rw [e]; exact h
  · have h := kdv q hq hm 1 (by norm_num)
    have e : (fun x t => q x t ^ 2 + dx q x t) = (fun x t => q x t ^ 2 + 1 * dx q x t) := by
      funext x t; ring
    rw [e]; exact h

end OMA.X_arxiv_1905_03369

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := OMA.X_arxiv_1905_03369.X_main
