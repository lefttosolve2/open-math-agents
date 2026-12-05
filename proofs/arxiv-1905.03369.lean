import OMAStatements.S_arxiv_1905_03369
import Mathlib

open OMA.S_arxiv_1905_03369

open scoped ContDiff

namespace OMA.P_arxiv_1905_03369

lemma smooth_x {q : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (t : ℝ) :
    ContDiff ℝ ∞ (fun y => q y t) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

lemma smooth_t {q : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x : ℝ) :
    ContDiff ℝ ∞ (fun s => q x s) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

-- partial derivatives as fderiv
lemma hasDerivAt_x {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × ℝ → G} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun y => F (y, t)) (fderiv ℝ F (x, t) (1, 0)) x :=
  (hF (x, t)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

lemma hasDerivAt_t {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × ℝ → G} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun s => F (x, s)) (fderiv ℝ F (x, t) (0, 1)) t :=
  (hF (x, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

lemma mixed {q : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun s => dx q x s) (dx (dt q) x t) t := by
  set F : ℝ × ℝ → ℝ := fun p => q p.1 p.2 with hFdef
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ F) := hF'.differentiable (by simp)
  have e1 : ∀ s, dx q x s = fderiv ℝ F (x, s) (1, 0) := fun s => (hasDerivAt_x hd x s).deriv
  have e2 : ∀ y, dt q y t = fderiv ℝ F (y, t) (0, 1) := fun y => (hasDerivAt_t hd y t).deriv
  have h1 : HasDerivAt (fun s => fderiv ℝ F (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (1, 0)) t := by
    have := (hasDerivAt_t hd' x t).clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    simpa using this
  have h2 : HasDerivAt (fun y => fderiv ℝ F (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (x, t) (1, 0) (0, 1)) x := by
    have := (hasDerivAt_x hd' x t).clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
    simpa using this
  have hsymm := (hF.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have h3 : dx (dt q) x t = fderiv ℝ (fderiv ℝ F) (x, t) (1, 0) (0, 1) := by
    unfold dx
    simp only [e2]
    exact h2.deriv
  rw [h3, hsymm (1, 0) (0, 1)]
  simp only [e1]
  exact h1

lemma hsq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x := by
  have := h.pow 2
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
  exact this

lemma kdv_of_mkdv {q : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2))
    (hq : IsMKdV q) (c : ℝ) (hc : c ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + c * dx q x t) := by
  intro x t
  have hg : ContDiff ℝ ∞ (fun y => q y t) := smooth_x hF t
  set g : ℝ → ℝ := fun y => q y t with hgdef
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hg2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hg1).2
  have hg3 : ContDiff ℝ ∞ (deriv (deriv (deriv g))) := (contDiff_infty_iff_deriv.mp hg2).2
  have d0 : ∀ y, HasDerivAt g (deriv g y) y :=
    fun y => ((contDiff_infty_iff_deriv.mp hg).1 y).hasDerivAt
  have d1 : ∀ y, HasDerivAt (deriv g) (deriv (deriv g) y) y :=
    fun y => ((contDiff_infty_iff_deriv.mp hg1).1 y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) y) y :=
    fun y => ((contDiff_infty_iff_deriv.mp hg2).1 y).hasDerivAt
  have d3 : ∀ y, HasDerivAt (deriv (deriv (deriv g))) (deriv (deriv (deriv (deriv g))) y) y :=
    fun y => ((contDiff_infty_iff_deriv.mp hg3).1 y).hasDerivAt
  set g1 := deriv g with hg1def
  set g2 := deriv g1 with hg2def
  set g3 := deriv g2 with hg3def
  set g4 := deriv g3 with hg4def
  -- the mKdV equation along x at time t
  have hm : ∀ y, dt q y t = 6 * g y ^ 2 * g1 y - g3 y := by
    intro y
    have := hq y t
    have e : dxxx q y t = g3 y := by
      simp only [dxxx, iteratedDeriv_eq_iterate]; rfl
    have e' : dx q y t = g1 y := rfl
    rw [e, e'] at this
    linarith
  -- x-derivative of q_t
  have hxt : dx (dt q) x t = 6 * (2 * g x * g1 x * g1 x + g x ^ 2 * g2 x) - g4 x := by
    have hfun : (fun y => dt q y t) = fun y => 6 * g y ^ 2 * g1 y - g3 y := funext hm
    have h : HasDerivAt (fun y => 6 * g y ^ 2 * g1 y - g3 y)
        (6 * (2 * g x * g1 x * g1 x + g x ^ 2 * g2 x) - g4 x) x := by
      have := (((hsq (d0 x)).const_mul 6).mul (d1 x)).sub (d3 x)
      exact this.congr_deriv (by ring)
    show deriv (fun y => dt q y t) x = _
    rw [hfun]
    exact h.deriv
  -- time derivative of u
  have hut : dt (fun x t => q x t ^ 2 + c * dx q x t) x t =
      2 * q x t * dt q x t + c * dx (dt q) x t := by
    have hqt : HasDerivAt (fun s => q x s) (dt q x t) t :=
      ((smooth_t hF x).differentiable (by simp) t).hasDerivAt
    have h : HasDerivAt (fun s => q x s ^ 2 + c * dx q x s)
        (2 * q x t * dt q x t + c * dx (dt q) x t) t :=
      (hsq hqt).add ((mixed hF x t).const_mul c)
    show deriv (fun s => q x s ^ 2 + c * dx q x s) t = _
    exact h.deriv
  have hux : dx (fun x t => q x t ^ 2 + c * dx q x t) x t = 2 * g x * g1 x + c * g2 x := by
    have h : HasDerivAt (fun y => g y ^ 2 + c * g1 y) (2 * g x * g1 x + c * g2 x) x :=
      (hsq (d0 x)).add ((d1 x).const_mul c)
    show deriv (fun y => g y ^ 2 + c * g1 y) x = _
    exact h.deriv
  have D1 : deriv (fun y => g y ^ 2 + c * g1 y) = fun y => 2 * g y * g1 y + c * g2 y := by
    funext y
    exact ((hsq (d0 y)).add ((d1 y).const_mul c)).deriv
  have D2 : deriv (fun y => 2 * g y * g1 y + c * g2 y) =
      fun y => 2 * (g1 y * g1 y + g y * g2 y) + c * g3 y := by
    funext y
    have h : HasDerivAt (fun y => 2 * g y * g1 y + c * g2 y)
        (2 * (g1 y * g1 y + g y * g2 y) + c * g3 y) y := by
      have := (((d0 y).const_mul 2).mul (d1 y)).add ((d2 y).const_mul c)
      exact this.congr_deriv (by ring)
    exact h.deriv
  have D3 : deriv (fun y => 2 * (g1 y * g1 y + g y * g2 y) + c * g3 y) x =
      2 * (g2 x * g1 x + g1 x * g2 x + (g1 x * g2 x + g x * g3 x)) + c * g4 x := by
    exact (((((d1 x).mul (d1 x)).add ((d0 x).mul (d2 x))).const_mul 2).add
      ((d3 x).const_mul c)).deriv
  have huxxx : dxxx (fun x t => q x t ^ 2 + c * dx q x t) x t =
      2 * (g2 x * g1 x + g1 x * g2 x + (g1 x * g2 x + g x * g3 x)) + c * g4 x := by
    have e : (fun y => q y t ^ 2 + c * dx q y t) = fun y => g y ^ 2 + c * g1 y := rfl
    simp only [dxxx, iteratedDeriv_eq_iterate]
    rw [e]
    show deriv (deriv (deriv (fun y => g y ^ 2 + c * g1 y))) x = _
    rw [D1, D2, D3]
  rw [hut, hux, huxxx, hxt, hm x]
  have eq : q x t = g x := rfl
  have eq' : dx q x t = g1 x := rfl
  simp only [eq, eq']
  linear_combination (-6 * g1 x * g2 x) * hc

end OMA.P_arxiv_1905_03369

open OMA.P_arxiv_1905_03369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hF hq
  constructor
  · have := kdv_of_mkdv hF hq (-1) (by norm_num)
    have e : (fun x t => q x t ^ 2 + (-1) * dx q x t) = fun x t => q x t ^ 2 - dx q x t := by
      funext x t; ring
    rwa [e] at this
  · have := kdv_of_mkdv hF hq 1 (by norm_num)
    have e : (fun x t => q x t ^ 2 + 1 * dx q x t) = fun x t => q x t ^ 2 + dx q x t := by
      funext x t; ring
    rwa [e] at this
