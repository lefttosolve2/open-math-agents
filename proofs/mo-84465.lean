import OMAStatements.S_mo_84465
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open scoped Laplacian

theorem OMA.mo84465_branch {h : ℝ} (hh : 0 < h) :
    Complex.exp (Complex.log (h : ℂ) / 2) = ((Real.sqrt h : ℝ) : ℂ) := by
  rw [← Complex.ofReal_log hh.le, show ((Real.log h : ℝ) : ℂ) / 2 = ((Real.log h / 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hh]
  ring_nf

theorem OMA.mo84465_hd1 (c x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2)) (-2 * c * x * Real.exp (-c * x ^ 2)) x := by
  have := ((hasDerivAt_pow 2 x).const_mul (-c)).exp
  convert this using 1
  push_cast; ring

theorem OMA.mo84465_d2 (c x : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => Real.exp (-c * x ^ 2)) x =
      (4 * c ^ 2 * x ^ 2 - 2 * c) * Real.exp (-c * x ^ 2) := by
  have e1 : deriv (fun x : ℝ => Real.exp (-c * x ^ 2)) =
      fun x => -2 * c * x * Real.exp (-c * x ^ 2) := by
    funext y; exact (OMA.mo84465_hd1 c y).deriv
  have h2 : HasDerivAt (fun x : ℝ => -2 * c * x * Real.exp (-c * x ^ 2))
      ((4 * c ^ 2 * x ^ 2 - 2 * c) * Real.exp (-c * x ^ 2)) x := by
    have := ((hasDerivAt_id' x).const_mul (-2 * c)).mul (OMA.mo84465_hd1 c x)
    exact this.congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
  exact h2.deriv

theorem OMA.mo84465_eig {s : ℝ} (hs : 0 < s) :
    OMA.S_mo_84465.IsEigenvalue (volume : Measure ℝ) (fun x => x ^ 2) (s ^ 2) s := by
  set c : ℝ := 1 / (2 * s) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun x => Real.exp (-c * x ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    simp at this
  · fun_prop
  · have := integrable_exp_neg_mul_sq (b := 2 * c) (by positivity)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    show _ = (Real.exp (-c * x ^ 2)) ^ 2
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  · have := integrable_rpow_mul_exp_neg_mul_sq (b := 2 * c) (by positivity) (s := 4) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    show _ = (x ^ 2 * Real.exp (-c * x ^ 2)) ^ 2
    simp only
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul]
    push_cast; ring_nf
  · intro x
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, OMA.mo84465_d2]
    rw [hc]
    field_simp
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro H
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨a, ha⟩ := H ℝ volume (fun x => x ^ 2) {z : ℂ | 0 < z.re}
    (fun z => Complex.exp (Complex.log z / 2)) (by fun_prop)
    (by
      intro R
      refine ⟨|R| + 1, fun x hx => ?_⟩
      rw [Real.norm_eq_abs] at hx
      have h1 : R ≤ |R| := le_abs_self R
      have h2 : (0:ℝ) ≤ |R| := abs_nonneg R
      nlinarith [sq_abs x, abs_nonneg x])
    hU (by simp) (fun h hh => by simpa using hh)
    (by
      intro z hz
      have hz' : z ∈ Complex.slitPlane := Or.inl hz
      exact ((Complex.differentiableAt_log hz').div_const 2).cexp.differentiableWithinAt)
    (by
      intro h hh
      refine ⟨Real.sqrt h, OMA.mo84465_branch hh, ?_⟩
      have := OMA.mo84465_eig (Real.sqrt_pos.mpr hh)
      rwa [Real.sq_sqrt hh.le] at this)
  obtain ⟨C, δ, hC, hδ, hb⟩ := ha 0
  have key : ∀ t : ℝ, 0 < t → t < 1 → t < δ → |t - a 0| ≤ C * t ^ 2 := by
    intro t ht ht1 htd
    have hpos : 0 < t ^ 2 := by positivity
    have := hb (t ^ 2) hpos (by nlinarith)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add,
      pow_one] at this
    rw [OMA.mo84465_branch hpos, Complex.ofReal_re, Real.sqrt_sq ht.le] at this
    simpa using this
  set t : ℝ := min (δ / 2) (min (1 / 2) (1 / (5 * C + 1))) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht2 : t ≤ δ / 2 := min_le_left _ _
  have ht3 : t ≤ 1 / (5 * C + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have k1 := key t ht0 (by linarith) (by linarith)
  have k2 := key (t / 2) (by positivity) (by linarith) (by linarith)
  have hsum : t / 2 ≤ C * t ^ 2 + C * (t / 2) ^ 2 := by
    have := abs_sub_abs_le_abs_sub (t - a 0) (t / 2 - a 0)
    rw [abs_of_pos (by linarith : (0:ℝ) < t - a 0 - (t / 2 - a 0))] at *
    have e : t - a 0 - (t / 2 - a 0) = t / 2 := by ring
    have := abs_sub (t - a 0) (t / 2 - a 0)
    rw [e, abs_of_pos (by linarith : (0:ℝ) < t / 2)] at this
    linarith
  have h5 : t * (5 * C + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht3; linarith
  nlinarith
