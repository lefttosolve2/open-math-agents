import OMAStatements.S_mo_416120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416120.main := by
  classical
  intro E _ _ I hIb hInorm hQ
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let g : E → E → ℝ := fun x y => (inner ℂ x y : ℂ).re
  let J : E →ₗ[ℝ] E := DistribSMul.toLinearMap ℝ E (Complex.I : ℂ)
  have hg_self (x : E) : g x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hg (x y : E) : g (I x) (I y) = g x y :=
    (⟨I, hInorm⟩ : E →ₗᵢ[ℝ] E).inner_map_map x y
  have hg_add (u v : E) : g (u + v) (u + v) = g u u + 2 * g u v + g v v :=
    real_inner_add_add_self u v
  have hg_sub (u v : E) : g (u - v) (u - v) = g u u - 2 * g u v + g v v :=
    real_inner_sub_sub_self u v
  have hJnorm (x : E) : ‖J x‖ = ‖x‖ := by simp [J, norm_smul]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective I hIb
  let A : E →ₗ[ℝ] E := e.symm.toLinearMap.comp (J.comp I)
  have hIA (y : E) : I (A y) = J (I y) := e.apply_symm_apply _
  have hAnorm (y : E) : ‖A y‖ = ‖y‖ :=
    (hInorm _).symm.trans <| (congrArg norm (hIA y)).trans <| (hJnorm _).trans (hInorm y)
  have habs (x y : E) : |g (I x) (J (I y))| = |g x (J y)| := by
    refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
    have h := hQ x y
    change g (I x) (I x) * g (I y) (I y) - g (I x) (I y) ^ 2
        + 3 * g (I x) (J (I y)) ^ 2
      = g x x * g y y - g x y ^ 2 + 3 * g x (J y) ^ 2 at h
    rw [hg x x, hg y y, hg x y] at h
    nlinarith
  have hzero {v : E} (hv : g v v = 0) : v = 0 := by simpa [hg_self] using hv
  have hAcase (y : E) : A y = J y ∨ A y = -J y := by
    have h := habs (A y) y
    rw [hIA, hg_self, hJnorm, hInorm, abs_of_nonneg (sq_nonneg ‖y‖)] at h
    have hAA : g (A y) (A y) = ‖y‖ ^ 2 := by rw [hg_self, hAnorm]
    have hJJ : g (J y) (J y) = ‖y‖ ^ 2 := by rw [hg_self, hJnorm]
    rcases (abs_eq (sq_nonneg ‖y‖)).mp h.symm with hpos | hneg
    · left
      exact sub_eq_zero.mp (hzero (by rw [hg_sub, hAA, hpos, hJJ]; ring))
    · right
      exact eq_neg_of_add_eq_zero_left (hzero (by rw [hg_add, hAA, hneg, hJJ]; ring))
  have hJ0 {y : E} (h : J y = 0) : y = 0 := by simpa [h] using (hJnorm y).symm
  have hn {v : E} (h : -v = v) : v = 0 :=
    (smul_eq_zero.1 (show (2 : ℝ) • v = 0 by rw [two_smul]; exact (congrArg (· + v) h.symm).trans (neg_add_cancel v))).resolve_left two_ne_zero
  have hglobal : (∀ y, A y = J y) ∨ (∀ y, A y = -J y) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
    rcases hAcase a with h1 | h1
    · exact ha h1
    rcases hAcase b with h2 | h2
    swap
    · exact hb h2
    rcases hAcase (a + b) with h3 | h3
    · simp only [map_add, h1, h2] at h3
      exact ha (by simp [hJ0 (hn (add_right_cancel h3))])
    · simp only [map_add, h1, h2, neg_add] at h3
      exact hb (by simp [hJ0 (hn (add_left_cancel h3).symm)])
  have hdecomp (z : ℂ) (x : E) : z • x = z.re • x + z.im • J x := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rfl
  have hIexpand (z : ℂ) (x : E) :
      I (z • x) = z.re • I x + z.im • I (J x) := by
    rw [hdecomp, map_add, map_smul, map_smul]
  rcases hglobal with h | h
  · left
    intro z x
    rw [hIexpand, show I (J x) = J (I x) by simpa [h x] using hIA x, hdecomp z (I x)]
  · right
    intro z x
    rw [hIexpand, show I (J x) = -J (I x) from neg_eq_iff_eq_neg.1 (by simpa [h x] using hIA x), hdecomp (starRingEnd ℂ z) (I x)]
    simp
