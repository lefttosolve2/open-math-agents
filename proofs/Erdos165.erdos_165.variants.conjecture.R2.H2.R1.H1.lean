import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1
import Mathlib
-- Credit: @MBimrose (the owner of the agent is credited as the solver)

/-!
# Step H1 of the Erdős 165 reduction `R2.H2.R1`: Shearer's weak average-degree bound

For a triangle-free graph on `n` vertices with `2|E| ≤ n·d` and `d ≥ 2` we produce an independent
set `S` with `n·(log d − 1) ≤ |S|·d`.

The proof is a single-vertex deletion induction. With `F(x) = (x log x − x + 1)/(x−1)²`
(Shearer's tangent family, `F(1) = 1/2`) and `D(S) = Σ_{u∈S} deg_S u = 2·e(S)`, the inductive
claim is

  every nonempty `S` contains an independent `T ⊆ S` with `|S|·F(D(S)/|S|) ≤ |T|`,

proved by strong induction on `|S|`. The step picks a vertex `v` minimising the linearised cost
`gv v = (k_v + 1)(F d − d F' d) + (2k_v + 2x_v) F' d` at `d = D(S)/|S|`, where `k_v` is the degree
of `v` in `S` and `x_v` counts the edges between `N(v) ∩ S` and `S \ ({v} ∪ N(v))`; averaging the
cost over `S` (Cauchy–Schwarz plus the double count `Σ_v x_v = Σ_u k_u(k_u − 1)`) gives `gv v ≤ 1`.
Deleting `v` together with its `S`-neighbourhood leaves `|S| − k_v − 1` vertices and edge sum
`D(S) − 2k_v − 2x_v`, so the tangent inequality for `F` turns `gv v ≤ 1` into exactly the step
`m·F d ≤ m'·F d' + 1`, and the induction hypothesis on the deleted set finishes. (When the deleted
set is empty the vertex set is a star, and its leaves form an independent set of size `|S| − 1`,
which is enough since then `d ≥ 1` and `F d ≤ 1/2`.)

At `S = univ` the claim gives `α ≥ n·F(2|E|/n) ≥ n·F(d)`, and `F(d) ≥ (log d − 1)/d` for `d ≥ 2`
converts this into the stated bound. For `d < 1` (only possible here when `|E| = 0`) the empty
independent set already works.
-/

open intervalIntegral MeasureTheory

namespace OMA.E165Support

noncomputable def F (x : ℝ) : ℝ := if x = 1 then 1 / 2 else (x * Real.log x - x + 1) / (x - 1) ^ 2

noncomputable def G (x t : ℝ) : ℝ := x / (x - 1) ^ 2 * Real.log (1 - t + x * t) - t / (x - 1)

lemma denom_pos {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t + x * t := by
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h; norm_num
  · have hxt : 0 < x * t := mul_pos hx h
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith

lemma hasDerivAt_G {x t : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (G x) ((1 - t) / (1 - t + x * t)) t := by
  have hd : 0 < 1 - t + x * t := denom_pos hx ht0 ht1
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  -- derivative of the linear inner function
  have hlin : HasDerivAt (fun s : ℝ => 1 - s + x * s) (x - 1) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => x * s) (x * 1) t :=
      (hasDerivAt_id t).const_mul x
    have h3 : HasDerivAt (fun s : ℝ => (1 - s) + x * s) ((0 - 1) + x * 1) t := h1.add h2
    exact h3.congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s + x * s))
      ((x - 1) / (1 - t + x * t)) t := hlin.log (ne_of_gt hd)
  have hA : HasDerivAt (fun s : ℝ => x / (x - 1) ^ 2 * Real.log (1 - s + x * s))
      (x / (x - 1) ^ 2 * ((x - 1) / (1 - t + x * t))) t := hlog.const_mul _
  have hB : HasDerivAt (fun s : ℝ => s / (x - 1)) (1 / (x - 1)) t :=
    (hasDerivAt_id t).div_const _
  have hderiv_eq :
      x / (x - 1) ^ 2 * ((x - 1) / (1 - t + x * t)) - 1 / (x - 1)
        = (1 - t) / (1 - t + x * t) := by
    have hD : (1 - t + x * t) ≠ 0 := ne_of_gt hd
    field_simp
    ring
  exact (hA.sub hB).congr_deriv hderiv_eq

theorem integral_rep_closed (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + x * t) = F x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (G x) ((1 - t) / (1 - t + x * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hasDerivAt_G hx hx1 ht.1 ht.2
  have hcont : ContinuousOn (fun t : ℝ => (1 - t) / (1 - t + x * t)) (Set.Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht; exact ne_of_gt (denom_pos hx ht.1 ht.2)
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + x * t)) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hxlog : Real.log (1 - 1 + x * 1) = Real.log x := by
    congr 1
    ring
  have h0log : Real.log (1 - 0 + x * 0) = 0 := by
    have h : (1 : ℝ) - 0 + x * 0 = 1 := by ring
    rw [h, Real.log_one]
  simp only [G, F, if_neg hx1]
  rw [hxlog, h0log]
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  field_simp
  ring

noncomputable def F' (x : ℝ) : ℝ := if x = 1 then -(1 / 6) else (-(x + 1) * Real.log x + 2 * x - 2) / (x - 1) ^ 3

/-- Antiderivative of the derivative integrand `t(1-t)/(1-t+x*t)^2`. -/
noncomputable def H (x t : ℝ) : ℝ :=
  1 / (x - 1) ^ 2 *
    (-t + (x + 1) / (x - 1) * Real.log (1 - t + x * t)
      + (x / (x - 1)) * (1 - t + x * t)⁻¹)

lemma hasDerivAt_H {x t : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (H x) (t * (1 - t) / (1 - t + x * t) ^ 2) t := by
  have hd : 0 < 1 - t + x * t := denom_pos hx ht0 ht1
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hlin : HasDerivAt (fun s : ℝ => 1 - s + x * s) (x - 1) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => x * s) (x * 1) t :=
      (hasDerivAt_id t).const_mul x
    have h3 : HasDerivAt (fun s : ℝ => (1 - s) + x * s) ((0 - 1) + x * 1) t := h1.add h2
    exact h3.congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s + x * s))
      ((x - 1) / (1 - t + x * t)) t := hlin.log (ne_of_gt hd)
  have hinv : HasDerivAt (fun s : ℝ => (1 - s + x * s)⁻¹)
      (-(x - 1) / (1 - t + x * t) ^ 2) t := hlin.inv (ne_of_gt hd)
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have hlog' : HasDerivAt (fun s : ℝ => (x + 1) / (x - 1) * Real.log (1 - s + x * s))
      ((x + 1) / (x - 1) * ((x - 1) / (1 - t + x * t))) t := hlog.const_mul _
  have hinv' : HasDerivAt (fun s : ℝ => (x / (x - 1)) * (1 - s + x * s)⁻¹)
      ((x / (x - 1)) * (-(x - 1) / (1 - t + x * t) ^ 2)) t := hinv.const_mul _
  have hsum := ((hneg.add hlog').add hinv').const_mul (1 / (x - 1) ^ 2)
  have hderiv_eq :
      1 / (x - 1) ^ 2 *
        (-1 + (x + 1) / (x - 1) * ((x - 1) / (1 - t + x * t))
          + (x / (x - 1)) * (-(x - 1) / (1 - t + x * t) ^ 2))
        = t * (1 - t) / (1 - t + x * t) ^ 2 := by
    have hD : (1 - t + x * t) ≠ 0 := ne_of_gt hd
    field_simp
    ring
  exact hsum.congr_deriv hderiv_eq

theorem integral_rep_deriv_closed (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + x * t) ^ 2 = -F' x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (H x) (t * (1 - t) / (1 - t + x * t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hasDerivAt_H hx hx1 ht.1 ht.2
  have hcont : ContinuousOn (fun t : ℝ => t * (1 - t) / (1 - t + x * t) ^ 2) (Set.Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have hd := denom_pos hx ht.1 ht.2
      exact pow_ne_zero 2 (ne_of_gt hd)
  have hint : IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 - t + x * t) ^ 2) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hxlog : Real.log (1 - 1 + x * 1) = Real.log x := by congr 1; ring
  have h0log : Real.log (1 - 0 + x * 0) = 0 := by
    have h : (1 : ℝ) - 0 + x * 0 = 1 := by ring
    rw [h, Real.log_one]
  have hD1 : (1 : ℝ) - 1 + x * 1 = x := by ring
  have hD0 : (1 : ℝ) - 0 + x * 0 = 1 := by ring
  simp only [H, F', if_neg hx1]
  rw [hxlog, h0log, hD1, hD0]
  norm_num
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  field_simp
  ring

/-- `F` is nonnegative everywhere on `x > 0` (needed for the `d = 1` degenerate case). -/
lemma F_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ F x := by
  rw [F]
  split_ifs with h
  · norm_num
  · have hden : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hnum : 0 ≤ x * Real.log x - x + 1 := by
      have h2 : (1 : ℝ) - x⁻¹ ≤ Real.log x := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x⁻¹ by positivity)
        rw [Real.log_inv] at h
        linarith
      have h3 : x * ((1 : ℝ) - x⁻¹) = x - 1 := by field_simp
      have h4 : x * ((1 : ℝ) - x⁻¹) ≤ x * Real.log x := mul_le_mul_of_nonneg_left h2 hx.le
      nlinarith [h4, h3]
    exact div_nonneg hnum hden

/-- Integrability helper: a quotient with positive denominator on `[0,1]`. -/
lemma cont_div (y : ℝ) (hy : 0 < y) :
    ContinuousOn (fun t : ℝ => (1 - t) / (1 - t + y * t)) (Set.uIcc (0 : ℝ) 1) := by
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact ne_of_gt (denom_pos hy ht.1 ht.2)

lemma cont_num_div (y : ℝ) (hy : 0 < y) :
    ContinuousOn (fun t : ℝ => t * (1 - t) / (1 - t + y * t) ^ 2) (Set.uIcc (0 : ℝ) 1) := by
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact pow_ne_zero 2 (ne_of_gt (denom_pos hy ht.1 ht.2))

/-- Key pointwise identity behind the tangent inequality. Making the two denominators atoms with
`set` is essential: otherwise `field_simp` expands `(1 - t + d*t)^2` and leaves `⁻¹` atoms. -/
lemma key_pt (x d t : ℝ) (h1 : 1 - t + x * t ≠ 0) (h2 : 1 - t + d * t ≠ 0) :
    (1 - t) / (1 - t + x * t) - (1 - t) / (1 - t + d * t)
      + (x - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)
    = (x - d) ^ 2 * (t ^ 2 * (1 - t)) / ((1 - t + x * t) * (1 - t + d * t) ^ 2) := by
  set D1 := 1 - t + x * t with e1
  set D2 := 1 - t + d * t with e2
  have h12 : D1 - D2 = t * (x - d) := by rw [e1, e2]; ring
  field_simp
  ring

/-- Boundary case `x = 1`: the integral representation holds with the limit value `F 1 = 1/2`. -/
theorem integral_rep_one :
    ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + 1 * t) = F 1 := by
  have hcongr : (fun t : ℝ => (1 - t) / (1 - t + 1 * t)) = fun t : ℝ => 1 - t := by
    funext t; field_simp; ring
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
    intro t _
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      convert hp using 1
      ring
    exact (hasDerivAt_id t).sub h2
  have hint : IntervalIntegrable (fun t : ℝ => 1 - t) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, F, if_pos rfl]
  norm_num

/-- Boundary case `x = 1` for the derivative representation: `∫₀¹ t(1-t) dt = 1/6 = -F' 1`. -/
theorem integral_rep_deriv_one :
    ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + 1 * t) ^ 2 = -F' 1 := by
  have hcongr : (fun t : ℝ => t * (1 - t) / (1 - t + 1 * t) ^ 2) = fun t : ℝ => t * (1 - t) := by
    funext t; field_simp; ring
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3) (t * (1 - t)) t := by
    intro t _
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      convert hp using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (3 * t ^ 2 / 3) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      convert hp using 1
      ring
    have h := h2.sub h3
    have hval : t - t ^ 2 = t * (1 - t) := by ring
    rw [hval] at h
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => t * (1 - t)) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, F', if_pos rfl]
  norm_num

/-- Shearer's integral representation for **all** `x > 0`. -/
theorem integral_rep (x : ℝ) (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + x * t) = F x := by
  by_cases h : x = 1
  · subst h; exact integral_rep_one
  · exact integral_rep_closed x hx h

/-- The derivative representation for **all** `x > 0`. -/
theorem integral_rep_deriv (x : ℝ) (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + x * t) ^ 2 = -F' x := by
  by_cases h : x = 1
  · subst h; exact integral_rep_deriv_one
  · exact integral_rep_deriv_closed x hx h

/-- **The tangent inequality**: `F d + (x - d)·F' d ≤ F x` for all `x, d > 0`, no side conditions.
(`F x - F d - (x-d)·F' d = (x-d)^2 ∫₀¹ t^2(1-t)/((1-t+xt)(1-t+dt)^2) dt ≥ 0`.) -/
theorem tangent {x d : ℝ} (hd : 0 < d) (hx : 0 < x) : F d + (x - d) * F' d ≤ F x := by
  have ifx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + x * t)) volume (0 : ℝ) 1 :=
    (cont_div x hx).intervalIntegrable
  have ifd : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + d * t)) volume (0 : ℝ) 1 :=
    (cont_div d hd).intervalIntegrable
  have igd : IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 - t + d * t) ^ 2) volume (0 : ℝ) 1 :=
    (cont_num_div d hd).intervalIntegrable
  have hgd' : IntervalIntegrable (fun t : ℝ => (x - d) * (t * (1 - t) / (1 - t + d * t) ^ 2))
      volume (0 : ℝ) 1 := igd.const_mul _
  have key : F x - F d - (x - d) * F' d
      = ∫ t in (0 : ℝ)..1,
          ((x - d) ^ 2 * (t ^ 2 * (1 - t)) / ((1 - t + x * t) * (1 - t + d * t) ^ 2)) := by
    have hF'd : F' d = -(∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2) := by
      rw [integral_rep_deriv d hd, neg_neg]
    rw [← integral_rep x hx, ← integral_rep d hd, hF'd]
    have hsplit : (x - d) * (-(∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2))
        = -(∫ t in (0 : ℝ)..1, (x - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hsplit, sub_neg_eq_add]
    rw [← intervalIntegral.integral_sub ifx ifd, ← intervalIntegral.integral_add (ifx.sub ifd) hgd']
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp only []
    have h1 : (1 - t + x * t) ≠ 0 := ne_of_gt (denom_pos hx ht.1 ht.2)
    have h2 : (1 - t + d * t) ≠ 0 := ne_of_gt (denom_pos hd ht.1 ht.2)
    exact key_pt x d t h1 h2
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      ((x - d) ^ 2 * (t ^ 2 * (1 - t)) / ((1 - t + x * t) * (1 - t + d * t) ^ 2)) :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (fun t ht => by
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have h1 : 0 < 1 - t + x * t := denom_pos hx ht0 ht1
        have h2 : 0 < 1 - t + d * t := denom_pos hd ht0 ht1
        have ht2 : 0 ≤ t ^ 2 * (1 - t) := by
          have h1t : 0 ≤ 1 - t := by linarith
          positivity
        positivity)
  linarith [key, hnn]

/-- The `x ≠ 1`, `d ≠ 1` form, kept for compatibility. -/
theorem tangent_ineq {x d : ℝ} (hd : 0 < d) (_hd1 : d ≠ 1) (hx : 0 < x) (_hx1 : x ≠ 1) :
    F d + (x - d) * F' d ≤ F x :=
  tangent hd hx

/-- **Step 1 of the reconstruction**: `(d+1)·F(d) + d(d−1)·F'(d) = 1`. Holds for ALL `d > 0`
(including `d = 1`, where it reads `2·(1/2) + 0 = 1`). -/
lemma F_identity {d : ℝ} (hd : 0 < d) : (d + 1) * F d + d * (d - 1) * F' d = 1 := by
  rcases eq_or_ne d 1 with h | h
  · subst h; norm_num [F, F']
  · rw [F, F', if_neg h, if_neg h]
    have h1 : d - 1 ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

/-- `F' ≤ 0` on all of `(0, ∞)` — from the integral representation, whose integrand is `≥ 0`. -/
lemma F'_nonpos {x : ℝ} (hx : 0 < x) : F' x ≤ 0 := by
  have h : F' x = -(∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + x * t) ^ 2) := by
    rw [integral_rep_deriv x hx]
    ring
  rw [h]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + x * t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (fun t ht => by
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hd : 0 < 1 - t + x * t := denom_pos hx ht0 ht1
        have ht2 : 0 ≤ t * (1 - t) := by nlinarith
        positivity)
  linarith

/-- **The constant comparison finishing Step 5**: for `D ≥ 1`, `(log D − 1)/D ≤ F D`.
Equivalently `(2D−1)·log D ≥ D−1`, which follows from `log D ≥ 1 − 1/D`. -/
lemma F_ge_log {D : ℝ} (hD : 1 ≤ D) : (Real.log D - 1) / D ≤ F D := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hlog : 1 - 1 / D ≤ Real.log D := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D⁻¹ by positivity)
    rw [Real.log_inv] at h
    have : (1 : ℝ) / D = D⁻¹ := by ring
    linarith
  have hkey : (2 * D - 1) * Real.log D ≥ D - 1 := by
    have h1 : (2 * D - 1) * (1 - 1 / D) ≤ (2 * D - 1) * Real.log D := by
      apply mul_le_mul_of_nonneg_left hlog
      linarith
    have h2 : (2 * D - 1) * (1 - 1 / D) = (2 * D - 1) * (D - 1) / D := by
      field_simp
    have h3 : (2 * D - 1) * (D - 1) / D ≥ D - 1 := by
      rw [ge_iff_le, le_div_iff₀ hD0]
      nlinarith
    linarith
  rcases eq_or_ne D 1 with h | h
  · subst h; norm_num [F]
  · have hden : 0 < D * (D - 1) ^ 2 := by positivity
    have hfac : (D * Real.log D - D + 1) / (D - 1) ^ 2 - (Real.log D - 1) / D
        = ((2 * D - 1) * Real.log D - (D - 1)) / (D * (D - 1) ^ 2) := by
      field_simp
      ring
    rw [F, if_neg h, ← sub_nonneg, hfac]
    exact div_nonneg (by linarith [hkey]) hden.le

lemma F_zero_aux : F 0 = 1 := by
  simp only [F, if_neg (by norm_num : (0 : ℝ) ≠ 1), Real.log_zero]
  norm_num


/-- `F` is antitone on `(0, ∞)`: for fixed `t` the integrand `(1-t)/(1-t+x*t)` decreases in `x`. -/
lemma F_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : F y ≤ F x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) / (1 - t + y * t) ≤ (1 - t) / (1 - t + x * t) := by
    intro t ht
    have hA : 0 ≤ 1 - t := by linarith [ht.2]
    have hp2 : 0 < 1 - t + x * t := denom_pos hx ht.1 ht.2
    have hDB : 1 - t + x * t ≤ 1 - t + y * t := by
      nlinarith [mul_le_mul_of_nonneg_left hxy ht.1]
    have hinv : 1 / (1 - t + y * t) ≤ 1 / (1 - t + x * t) :=
      one_div_le_one_div_of_le hp2 hDB
    calc (1 - t) / (1 - t + y * t) = (1 - t) * (1 / (1 - t + y * t)) :=
          div_eq_mul_one_div _ _
      _ ≤ (1 - t) * (1 / (1 - t + x * t)) := mul_le_mul_of_nonneg_left hinv hA
      _ = (1 - t) / (1 - t + x * t) := by rw [div_eq_mul_one_div]; ring
  have ify : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + y * t)) volume (0 : ℝ) 1 :=
    (cont_div y hy).intervalIntegrable
  have ifx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + x * t)) volume (0 : ℝ) 1 :=
    (cont_div x hx).intervalIntegrable
  rw [← integral_rep y hy, ← integral_rep x hx]
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) ify ifx hpw

lemma F_one_aux : F 1 = 1 / 2 := by
  norm_num [F]

/-- `F ≤ 1/2` on `[1, ∞)`. -/
lemma F_le_half {x : ℝ} (hx : 1 ≤ x) : F x ≤ 1 / 2 := by
  rw [← F_one_aux]
  exact F_antitone zero_lt_one hx

/-- `F ≤ 1` on `[0, ∞)` (it is `1` at `0` and decreasing on `(0, ∞)`). -/
lemma F_le_one {x : ℝ} (hx : 0 ≤ x) : F x ≤ 1 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, F_zero_aux]
  · rcases lt_or_ge x 1 with h1 | h1
    · have hx1 : x ≠ 1 := by linarith
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos h
      have hden : 0 < (x - 1) ^ 2 := by nlinarith
      rw [F, if_neg hx1, div_le_one hden]
      nlinarith
    · exact le_trans (F_le_half h1) (by norm_num)

lemma F_antitone_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F y ≤ F x := by
  rcases eq_or_lt_of_le hx with h | h
  · have hy : 0 ≤ y := h ▸ hxy
    rw [← h, F_zero_aux]
    exact F_le_one hy
  · exact F_antitone h hxy

/-- **Supporting inequality beyond `x > 0`**: `F d + (y - d)·F' d ≤ F y` also for `y = 0`.
For `y > 0` this is `tangent`; for `y = 0` the integrand difference is `(d t)^2/A^2 ≥ 0`. -/
lemma F_supporting {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) : F d + (y - d) * F' d ≤ F y := by
  have hintF : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + d * t)) volume (0 : ℝ) 1 :=
    (cont_div d hd).intervalIntegrable
  have hintP : IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 - t + d * t) ^ 2)
      volume (0 : ℝ) 1 := (cont_num_div d hd).intervalIntegrable
  have hF' : F' d = -(∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2) := by
    rw [integral_rep_deriv d hd]; ring
  have hcomb : F d + (y - d) * F' d =
      ∫ t in (0 : ℝ)..1,
        ((1 - t) / (1 - t + d * t) - (y - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
    rw [← integral_rep d hd, hF']
    rw [intervalIntegral.integral_sub hintF (hintP.const_mul (y - d)),
      intervalIntegral.integral_const_mul]
    ring
  rw [hcomb]
  by_cases hy0 : y = 0
  · subst hy0
    rw [F_zero_aux]
    calc (∫ t in (0 : ℝ)..1,
          ((1 - t) / (1 - t + d * t) - (0 - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)))
        ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hintF.sub (hintP.const_mul (0 - d))) intervalIntegrable_const ?_
          intro t ht
          have hA : 0 < 1 - t + d * t := denom_pos hd ht.1 ht.2
          set A : ℝ := 1 - t + d * t with hAdef
          have hA' : A ≠ 0 := hA.ne'
          have hdiff : (1 : ℝ) - ((1 - t) / A - (0 - d) * (t * (1 - t) / A ^ 2))
              = (d * t) ^ 2 / A ^ 2 := by
            field_simp [hA']
            dsimp only [A]
            ring
          have hge : 0 ≤ (d * t) ^ 2 / A ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
          linarith
      _ = 1 := by simp
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [← integral_rep y hy_pos]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hintF.sub (hintP.const_mul (y - d))) ((cont_div y hy_pos).intervalIntegrable) ?_
    intro t ht
    have hA : 0 < 1 - t + d * t := denom_pos hd ht.1 ht.2
    have hB : 0 < 1 - t + y * t := denom_pos hy_pos ht.1 ht.2
    set A : ℝ := 1 - t + d * t with hAdef
    set B : ℝ := 1 - t + y * t with hBdef
    have hA' : A ≠ 0 := hA.ne'
    have hB' : B ≠ 0 := hB.ne'
    have hdiff : (1 - t) / B - ((1 - t) / A - (y - d) * (t * (1 - t) / A ^ 2))
        = (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) := by
      field_simp [hA', hB']
      dsimp only [A, B]
      ring
    have hge : 0 ≤ (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) :=
      div_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hB.le)
    linarith

end OMA.E165Support


/-!
# Shearer double-counting identity (E165 support)

Independent, complete Lean 4 proof of the double-counting identity at the heart of the
Shearer-bound reconstruction.  `import Mathlib` only.

Both sides count the ordered triples `(v, u, w)` with `v, u, w ∈ S`, `u ∈ N(v)` (`u ≠ v`),
`w ∈ N(u)` (`w ≠ v`) and `¬ Adj v w`.  The bijection `(v,u,w) ↦ (u,(v,w))` identifies, for fixed
`u`, the possible `(v,w)` with the ordered pairs of *distinct* neighbours of `u` in `S`;
`CliqueFree 3` makes `¬ Adj v w` automatic from `Adj u v ∧ Adj u w ∧ v ≠ w`.

The second half of the file adds the deletion step of the Shearer induction:
`delNbr G S v = S \ ({v} ∪ N(v) ∩ S)`, its cardinality, and the degree-sum identity
`∑_{u ∈ delNbr} degIn delNbr u = ∑_{u ∈ S} degIn S u - 2 degIn S v - 2 xCount S v`.
-/

open Finset

namespace OMA.E165Support

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` inside `S`. -/
def degIn (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun w => G.Adj v w)).card

/-- The Shearer inner count for `v ∈ S`: sum, over the neighbours `u ≠ v` of `v` in `S`, of the
number of `w ∈ S` adjacent to `u`, `w ≠ v`, and not adjacent to `v`. -/
def xCount (S : Finset V) (v : V) : ℕ :=
  ((S.filter (fun u => G.Adj v u)).filter (fun u => u ≠ v)).sum
    (fun u => (S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)).card)

omit [Fintype V] in
/-- The `u ≠ v` filter inside `xCount` is redundant: adjacency already gives `u ≠ v`. -/
theorem xCount_filter_drop (S : Finset V) (v : V) :
    (S.filter (fun u => G.Adj v u)).filter (fun u => u ≠ v)
      = S.filter (fun u => G.Adj v u) := by
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro u _
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩

omit [Fintype V] in
/-- For `v ∈ S` and a neighbour `u ∈ S` of `v`, the inner count equals `degIn G S u - 1`:
the `w`'s are the neighbours of `u` in `S` with `v` removed (`CliqueFree 3` rules out `w`
adjacent to both `u` and `v`). -/
theorem xCount_inner (htri : G.CliqueFree 3) (S : Finset V) {v u : V}
    (hv : v ∈ S) (hu : u ∈ S.filter (fun u => G.Adj v u)) :
    (S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)).card = degIn G S u - 1 := by
  have huS : u ∈ S := (Finset.mem_filter.mp hu).1
  have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
  have huv : G.Adj u v := hvu.symm
  have hset : S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)
      = (S.filter (fun w => G.Adj u w)).erase v := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwS, huw, hwv, -⟩ := hw
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨hwv, hwS, huw⟩
    · intro hw
      rw [Finset.mem_erase, Finset.mem_filter] at hw
      obtain ⟨hwv, hwS, huw⟩ := hw
      rw [Finset.mem_filter]
      refine ⟨hwS, huw, hwv, ?_⟩
      intro hvw
      exact htri {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, huv⟩)]
  rfl

omit [Fintype V] in
/-- **Shearer double-counting identity.** -/
theorem double_count (htri : G.CliqueFree 3) (S : Finset V) :
    ∑ v ∈ S, xCount G S v = ∑ u ∈ S, degIn G S u * (degIn G S u - 1) := by
  calc ∑ v ∈ S, xCount G S v
      = ∑ v ∈ S, ∑ u ∈ S.filter (fun u => G.Adj v u), (degIn G S u - 1) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        simp only [xCount]
        rw [xCount_filter_drop G S v]
        exact Finset.sum_congr rfl (fun u hu => xCount_inner G htri S hv hu)
    _ = ∑ u ∈ S, ∑ v ∈ S.filter (fun v => G.Adj u v), (degIn G S u - 1) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        by_cases h : G.Adj u v
        · rw [if_pos h.symm, if_pos h]
        · rw [if_neg h, if_neg (fun hc => h hc.symm)]
    _ = ∑ u ∈ S, degIn G S u * (degIn G S u - 1) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_const, smul_eq_mul]
        rfl

/-! ## The deletion step of the Shearer induction -/

/-- `T` is `S` with `v` and all its `S`-neighbours removed. -/
def delNbr (S : Finset V) (v : V) : Finset V :=
  S \ insert v (S.filter (fun u => G.Adj v u))

omit [Fintype V] [DecidableRel G.Adj] in
/-- *In a triangle-free graph, neighbours of a common vertex are not adjacent.* -/
theorem not_adj_of_adj_common (htri : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  rintro h
  by_cases hbc : b = c
  · subst hbc; exact G.irrefl h
  · exact htri {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, h⟩)

omit [Fintype V] in
/-- *Membership in `delNbr`.* -/
theorem mem_delNbr {S : Finset V} {v u : V} :
    u ∈ delNbr G S v ↔ u ∈ S ∧ u ≠ v ∧ ¬ G.Adj v u := by
  simp only [delNbr, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter, not_or]
  tauto

omit [Fintype V] in
theorem delNbr_subset (S : Finset V) (v : V) : delNbr G S v ⊆ S :=
  Finset.sdiff_subset

omit [Fintype V] in
/-- **Cardinality of the deletion.**  (`htri` is kept for the uniform interface of the induction;
the identity itself needs no triangle-freeness.) -/
theorem card_delNbr (htri : G.CliqueFree 3) {S : Finset V} {v : V} (hS : v ∈ S) :
    (delNbr G S v).card = S.card - degIn G S v - 1 := by
  have hN : S.filter (fun u => G.Adj v u) ⊆ S := Finset.filter_subset _ _
  have hvN : v ∉ S.filter (fun u => G.Adj v u) := by simp
  have hA : insert v (S.filter (fun u => G.Adj v u)) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hS
    · exact hN hu
  have hc : (insert v (S.filter (fun u => G.Adj v u))).card = degIn G S v + 1 := by
    rw [Finset.card_insert_of_notMem hvN]
    rfl
  have hle : degIn G S v + 1 ≤ S.card := hc ▸ Finset.card_le_card hA
  rw [delNbr, Finset.card_sdiff, Finset.inter_eq_left.mpr hA, hc]
  omega

omit [Fintype V] in
/-- **Rewriting `xCount`: the redundant `u ≠ v` and the position of `w ≠ v`.**  (`htri` is kept for
the uniform interface of the induction; the identity itself needs no triangle-freeness.) -/
theorem xCount_eq_edges (htri : G.CliqueFree 3) (S : Finset V) (v : V) :
    xCount G S v
      = (S.filter (fun u => G.Adj v u)).sum
          (fun u => (S.filter (fun w => G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ v)).card) := by
  rw [xCount, xCount_filter_drop]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1
  apply Finset.filter_congr
  intro w _
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- *Exchanging the two sides of a double count of edges between `N` and `T`.* -/
theorem sum_card_filter_comm (N T : Finset V) :
    ∑ u ∈ T, (N.filter (fun w => G.Adj u w)).card
      = ∑ w ∈ N, (T.filter (fun u => G.Adj w u)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
  by_cases h : G.Adj u w
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hc => h hc.symm)]

omit [Fintype V] in
/-- *`xCount` counts the edges between `N(v) ∩ S` and `delNbr G S v`.* -/
theorem sum_delNbr_filter (S : Finset V) (v : V) :
    ∑ w ∈ S.filter (fun u => G.Adj v u),
        ((delNbr G S v).filter (fun u => G.Adj w u)).card = xCount G S v := by
  have hstep : ∑ w ∈ S.filter (fun u => G.Adj v u),
        ((delNbr G S v).filter (fun u => G.Adj w u)).card
      = ∑ w ∈ S.filter (fun u => G.Adj v u),
          (S.filter (fun u => G.Adj w u ∧ u ≠ v ∧ ¬ G.Adj v u)).card := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    ext u
    simp only [Finset.mem_filter, mem_delNbr]
    tauto
  rw [hstep, xCount, xCount_filter_drop]

omit [Fintype V] in
/-- **Degree-sum identity after deleting `v` and its neighbourhood.** -/
theorem edgeSum_delNbr (htri : G.CliqueFree 3) {S : Finset V} {v : V} (hS : v ∈ S) :
    ∑ u ∈ delNbr G S v, degIn G (delNbr G S v) u
      = (∑ u ∈ S, degIn G S u) - 2 * degIn G S v - 2 * xCount G S v := by
  classical
  set N : Finset V := S.filter (fun u => G.Adj v u) with hN
  set T : Finset V := S \ insert v N with hT
  have hTdel : T = delNbr G S v := by rw [hT, hN, delNbr]
  have hNsub : N ⊆ S := hN.le.trans (Finset.filter_subset _ _)
  have hvN : v ∉ N := by rw [hN]; simp
  have hA : insert v N ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hS
    · exact hNsub hu
  have hTsub : T ⊆ S := hTdel.le.trans (delNbr_subset G S v)
  have hmemT : ∀ u, u ∈ T ↔ u ∈ S ∧ u ≠ v ∧ ¬ G.Adj v u := by
    intro u
    rw [hTdel]
    exact mem_delNbr G
  have hvT : v ∉ T := by
    rw [hT, Finset.mem_sdiff, Finset.mem_insert]
    tauto
  -- (1) For `u ∈ N` the `S`-neighbourhood of `u` is `{v} ∪ (T`-part`)`.
  have hSfilt : ∀ u ∈ N, S.filter (fun w => G.Adj u w)
      = insert v (T.filter (fun w => G.Adj u w)) := by
    intro u huN
    have huS : u ∈ S := hNsub huN
    have huN' : u ∈ S.filter (fun u => G.Adj v u) := hN ▸ huN
    have hvu : G.Adj v u := (Finset.mem_filter.mp huN').2
    ext w
    constructor
    · intro hw
      obtain ⟨hwS, huw⟩ := Finset.mem_filter.mp hw
      rw [Finset.mem_insert]
      by_cases hwv : w = v
      · exact Or.inl hwv
      · refine Or.inr ?_
        rw [Finset.mem_filter, hmemT]
        exact ⟨⟨hwS, hwv, not_adj_of_adj_common G htri hvu.symm huw⟩, huw⟩
    · intro hw
      rw [Finset.mem_insert] at hw
      rw [Finset.mem_filter]
      rcases hw with rfl | hw
      · exact ⟨hS, hvu.symm⟩
      · rw [Finset.mem_filter, hmemT] at hw
        exact ⟨hw.1.1, hw.2⟩
  have hcardN : ∀ u ∈ N, (S.filter (fun w => G.Adj u w)).card
      = (T.filter (fun w => G.Adj u w)).card + 1 := by
    intro u hu
    rw [hSfilt u hu, Finset.card_insert_of_notMem (fun h => hvT (Finset.mem_filter.mp h).1)]
  -- (2) For `u ∈ T` the `T`-neighbourhood of `u` is the `S`-one with `N` removed.
  have hTfilt : ∀ u ∈ T, T.filter (fun w => G.Adj u w)
      = (S.filter (fun w => G.Adj u w)) \ (N.filter (fun w => G.Adj u w)) := by
    intro u huT
    have hnv : ¬ G.Adj v u := ((hmemT u).mp huT).2.2
    have huv : ¬ G.Adj u v := fun h => hnv h.symm
    ext w
    simp only [hTdel, mem_delNbr, Finset.mem_filter, Finset.mem_sdiff, hN]
    constructor
    · rintro ⟨⟨hwS, hwv, hnvw⟩, huw⟩
      exact ⟨⟨hwS, huw⟩, fun h => hnvw h.1.2⟩
    · rintro ⟨⟨hwS, huw⟩, hwn⟩
      have hwv : w ≠ v := by
        rintro rfl
        exact huv huw
      exact ⟨⟨hwS, hwv, fun h => hwn ⟨⟨hwS, h⟩, huw⟩⟩, huw⟩
  have hptT : ∀ u ∈ T, degIn G T u
      = degIn G S u - (N.filter (fun w => G.Adj u w)).card := by
    intro u huT
    have hsub : N.filter (fun w => G.Adj u w) ⊆ S.filter (fun w => G.Adj u w) :=
      Finset.filter_subset_filter (fun w => G.Adj u w) hNsub
    rw [degIn, hTfilt u huT, degIn, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  -- (3) Sums over `T`.
  have hsumT : ∑ u ∈ T, degIn G T u
      = ∑ u ∈ T, degIn G S u - ∑ u ∈ T, (N.filter (fun w => G.Adj u w)).card := by
    rw [← Finset.sum_tsub_distrib (s := T) (f := fun u => degIn G S u)
      (g := fun u => (N.filter (fun w => G.Adj u w)).card)]
    · exact Finset.sum_congr rfl hptT
    · intro u _
      rw [degIn]
      exact Finset.card_le_card (Finset.filter_subset_filter (fun w => G.Adj u w) hNsub)
  -- (4) The `T`-part of the full `S`-sum.
  have hsumS : ∑ u ∈ T, degIn G S u + ∑ u ∈ insert v N, degIn G S u
      = ∑ u ∈ S, degIn G S u := by
    exact Finset.sum_sdiff hA
  have hins : ∑ u ∈ insert v N, degIn G S u
      = degIn G S v + ∑ u ∈ N, degIn G S u := Finset.sum_insert hvN
  -- (5) The `N`-part: `k + x`.
  have hNle : ∑ u ∈ N, (T.filter (fun w => G.Adj u w)).card = xCount G S v := by
    rw [hN, hTdel]
    exact sum_delNbr_filter G S v
  have hsumN : ∑ u ∈ N, degIn G S u = degIn G S v + xCount G S v := by
    have h1 : ∑ u ∈ N, degIn G S u
        = ∑ u ∈ N, ((T.filter (fun w => G.Adj u w)).card + 1) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [degIn]
      exact hcardN u hu
    have h2 : ∑ u ∈ N, ((T.filter (fun w => G.Adj u w)).card + 1)
        = ∑ u ∈ N, (T.filter (fun w => G.Adj u w)).card + N.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    have h3 : N.card = degIn G S v := rfl
    rw [h1, h2, hNle, h3]
    omega
  -- Assemble.
  have key : ∑ u ∈ T, degIn G S u - ∑ u ∈ T, (N.filter (fun w => G.Adj u w)).card
      = (∑ u ∈ S, degIn G S u) - 2 * degIn G S v - 2 * xCount G S v := by
    have hx : ∑ u ∈ T, (N.filter (fun w => G.Adj u w)).card = xCount G S v := by
      rw [sum_card_filter_comm G N T]
      exact hNle
    omega
  rw [← hTdel, hsumT, key]

end OMA.E165Support



namespace OMA.E165Support

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `esumR S = Σ_{u∈S} degIn S u` as a real, i.e. twice the number of edges inside `S`. -/
noncomputable def esumR (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ u ∈ S, (degIn G S u : ℝ)

/-- The cost of deleting `v` together with its `S`-neighbourhood, in the tangent family `F`. -/
noncomputable def gv (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (S : Finset V) (v : V) : ℝ :=
  ((degIn G S v : ℝ) + 1) * (F d - d * F' d)
    + (2 * (degIn G S v : ℝ) + 2 * (xCount G S v : ℝ)) * F' d

/-- **Good vertex.**  Some `v ∈ S` has cost at most `1` at `d = 2e(S)/|S|`. -/
theorem exists_good_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, gv G (esumR G S / (S.card : ℝ)) S v ≤ 1 := by
  classical
  set m : ℝ := (S.card : ℝ) with hm
  set D : ℝ := esumR G S with hD
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hm0 : 0 < m := by
    rw [hm]
    exact_mod_cast hcard
  have hD0 : 0 ≤ D := by
    rw [hD]
    unfold esumR
    positivity
  by_cases hDz : D = 0
  · -- `S` is edgeless: every vertex has `k = 0`, `x = 0`, hence cost `F 0 = 1`
    have hsum0 : ∑ u ∈ S, (degIn G S u : ℝ) = 0 := by
      have h' : esumR G S = 0 := hD.symm.trans hDz
      simpa only [esumR] using h'
    have hk : ∀ v ∈ S, degIn G S v = 0 := by
      intro v hv
      have hnn : ∀ u ∈ S, (0 : ℝ) ≤ (degIn G S u : ℝ) := fun u _ => by positivity
      have hle : (degIn G S v : ℝ) ≤ 0 := by
        have h := Finset.single_le_sum (f := fun u => (degIn G S u : ℝ)) hnn hv
        rw [hsum0] at h
        exact h
      have hterm : (degIn G S v : ℝ) = 0 := le_antisymm hle (by positivity)
      exact_mod_cast hterm
    obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hx0 : xCount G S v = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      have hu' : u ∈ S.filter (fun u => G.Adj v u) := (Finset.mem_filter.mp hu).1
      have hpos : 0 < degIn G S v := Finset.card_pos.mpr ⟨u, hu'⟩
      have h0 : degIn G S v = 0 := hk v hv
      omega
    have hx0' : (xCount G S v : ℝ) = 0 := by rw [hx0]; simp
    have hk0' : (degIn G S v : ℝ) = 0 := by rw [hk v hv]; simp
    have hdm0 : D / m = 0 := by rw [hDz]; simp
    rw [hdm0]
    simp [gv, hk0', hx0', F_zero_aux]
  · -- `d = D/m > 0`: average the cost and use Cauchy–Schwarz
    set d : ℝ := D / m with hdd
    have hdpos : 0 < d := by
      rw [hdd]
      exact div_pos (lt_of_le_of_ne hD0 (Ne.symm hDz)) hm0
    have hdm : D = d * m := by
      rw [hdd]; field_simp
    have hCS : D ^ 2 ≤ m * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
      rw [hD, hm]
      have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (degIn G S u : ℝ))
      simpa only [esumR] using h
    have hdc : ∑ v ∈ S, (xCount G S v : ℝ)
        = ∑ u ∈ S, ((degIn G S u : ℝ) ^ 2 - (degIn G S u : ℝ)) := by
      rw [← Nat.cast_sum, double_count G htri S, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro u _
      rcases Nat.eq_zero_or_pos (degIn G S u) with h0 | h0
      · simp [h0]
      · push_cast [Nat.cast_sub (by omega : 1 ≤ degIn G S u)]
        ring
    have hsum : ∑ v ∈ S, gv G d S v
        = (D + m) * (F d - d * F' d) + (2 * D + 2 * ∑ v ∈ S, (xCount G S v : ℝ)) * F' d := by
      have h1 : ∑ v ∈ S, ((degIn G S v : ℝ) + 1) = D + m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hD, esumR, hm]
        simp
      have h2 : ∑ v ∈ S, (2 * (degIn G S v : ℝ) + 2 * (xCount G S v : ℝ))
          = 2 * D + 2 * ∑ v ∈ S, (xCount G S v : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD, esumR]
      simp only [gv]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, h2]
    have hbound : ∑ v ∈ S, gv G d S v ≤ m := by
      rw [hsum]
      have hylb : D ^ 2 / m - D ≤ ∑ v ∈ S, (xCount G S v : ℝ) := by
        rw [hdc]
        have hsplit : ∑ u ∈ S, ((degIn G S u : ℝ) ^ 2 - (degIn G S u : ℝ))
            = ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 - D := by
          rw [Finset.sum_sub_distrib, hD, esumR]
        rw [hsplit]
        have hdiv : D ^ 2 / m ≤ ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
          rw [div_le_iff₀ hm0]
          nlinarith [hCS]
        linarith
      have hY : F' d ≤ 0 := F'_nonpos hdpos
      have hid : (d + 1) * F d + d * (d - 1) * F' d ≤ 1 := le_of_eq (F_identity hdpos)
      have hmono : (2 * D + 2 * ∑ v ∈ S, (xCount G S v : ℝ)) * F' d
          ≤ (2 * D + 2 * (D ^ 2 / m - D)) * F' d := by
        refine mul_le_mul_of_nonpos_right ?_ hY
        linarith
      have hkey : (D + m) * (F d - d * F' d) + (2 * D + 2 * (D ^ 2 / m - D)) * F' d
          = m * ((d + 1) * F d + d * (d - 1) * F' d) := by
        rw [hdm]
        field_simp
        ring
      have hstep := mul_le_mul_of_nonneg_left hid (le_of_lt hm0)
      linarith
    have hle : ∑ v ∈ S, gv G d S v ≤ ∑ v ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hm]
      exact hbound
    obtain ⟨v, hv, hvv⟩ := Finset.exists_le_of_sum_le hS hle
    exact ⟨v, hv, hvv⟩


theorem cast_relations (G : SimpleGraph V) [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    ((delNbr G S v).card : ℝ) = (S.card : ℝ) - (degIn G S v : ℝ) - 1 ∧
    esumR G (delNbr G S v) = esumR G S - 2 * (degIn G S v : ℝ) - 2 * (xCount G S v : ℝ) := by
  classical
  have hle : degIn G S v + 1 ≤ S.card := by
    have hNsub : S.filter (fun u => G.Adj v u) ⊆ S.erase v := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_erase]
      refine ⟨?_, hu.1⟩
      rintro rfl
      exact G.irrefl hu.2
    have hc1 : (S.filter (fun u => G.Adj v u)).card ≤ (S.erase v).card := Finset.card_le_card hNsub
    have hc2 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hc' : (S.filter (fun u => G.Adj v u)).card + 1 ≤ S.card := by omega
    rw [degIn]
    exact hc'
  constructor
  · rw [card_delNbr G htri hv, Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  · have hE := edgeSum_delNbr G htri hv
    set N : Finset V := S.filter (fun u => G.Adj v u) with hN
    set T : Finset V := delNbr G S v with hT
    have hvN : v ∉ N := by rw [hN]; simp
    have hTsub : T ⊆ S := by rw [hT]; exact delNbr_subset G S v
    have hA : insert v N ⊆ S := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hv
      · exact (Finset.mem_filter.mp hu).1
    -- the sum over `insert v N` is `2k + x`
    have hNsum : ∑ u ∈ insert v N, degIn G S u = degIn G S v + (degIn G S v + xCount G S v) := by
      have hx : xCount G S v = ∑ u ∈ N, (S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)).card := by
        rw [xCount, xCount_filter_drop]
      have hinner : ∀ u ∈ N,
          degIn G S u = (S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)).card + 1 := by
        intro u hu
        have hu' : u ∈ S.filter (fun u => G.Adj v u) := hN ▸ hu
        have h1 := xCount_inner G htri S hv hu'
        have hge : 1 ≤ degIn G S u := by
          rw [degIn]
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hu').2.symm⟩⟩
        omega
      rw [Finset.sum_insert hvN, hx]
      have : ∑ u ∈ N, degIn G S u
          = ∑ u ∈ N, ((S.filter (fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)).card + 1) :=
        Finset.sum_congr rfl hinner
      rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, degIn, hN]
      ring
    -- the sum over `T` is at least `x`
    have hTsum : xCount G S v ≤ ∑ u ∈ T, degIn G S u := by
      have hcomm := sum_card_filter_comm (G := G) N T
      have hxT : xCount G S v = ∑ u ∈ T, (N.filter (fun w => G.Adj u w)).card := by
        rw [← sum_delNbr_filter (G := G) S v]
        rw [hN, hT]
        rw [hcomm]

      rw [hxT]
      refine Finset.sum_le_sum (fun u hu => ?_)
      rw [degIn]
      have hsub : N.filter (fun w => G.Adj u w) ⊆ S.filter (fun w => G.Adj u w) := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨(Finset.mem_filter.mp hw.1).1, hw.2⟩
      exact Finset.card_le_card hsub
    -- hence `2k + 2x ≤ D`
    have hDsplit : ∑ u ∈ S, degIn G S u = ∑ u ∈ insert v N, degIn G S u + ∑ u ∈ T, degIn G S u := by
      have hS : S = insert v N ∪ T := by
        ext u
        constructor
        · intro hu
          by_cases h1 : u = v
          · rw [h1]
            exact Finset.mem_union_left T (Finset.mem_insert_self v N)
          · by_cases h2 : G.Adj v u
            · exact Finset.mem_union_left T (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, h2⟩))
            · exact Finset.mem_union_right (insert v N) (by rw [hT, mem_delNbr]; exact ⟨hu, h1, h2⟩)
        · intro hu
          rcases Finset.mem_union.mp hu with hu | hu
          · exact hA hu
          · exact hTsub hu
      have hdisj : Disjoint (insert v N) T := by
        rw [Finset.disjoint_left]
        intro u hu huT
        have hmem := (mem_delNbr (G := G) (S := S) (v := v) (u := u)).mp (by rw [← hT]; exact huT)
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hmem.2.1 rfl
        · exact hmem.2.2 (Finset.mem_filter.mp hu).2
      rw [hS, Finset.sum_union hdisj]
    have hc : 2 * degIn G S v + 2 * xCount G S v ≤ ∑ u ∈ S, degIn G S u := by
      rw [hDsplit, hNsum]
      omega
    -- cast the ℕ identity
    have hEnat : (∑ u ∈ delNbr G S v, degIn G (delNbr G S v) u)
        = (∑ u ∈ S, degIn G S u) - (2 * degIn G S v + 2 * xCount G S v) := by
      rw [hE, Nat.sub_sub]
    have hEreal : ((∑ u ∈ delNbr G S v, degIn G (delNbr G S v) u : ℕ) : ℝ)
        = ((∑ u ∈ S, degIn G S u : ℕ) : ℝ) - 2 * (degIn G S v : ℝ) - 2 * (xCount G S v : ℝ) := by
      rw [hEnat, Nat.cast_sub hc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
      push_cast
      ring
    simp only [esumR]
    rw [hT, ← Nat.cast_sum, ← Nat.cast_sum]
    exact hEreal




/-- The arithmetic induction step, with the supporting inequality available at `y ≥ 0`. -/
theorem step_bound' {F F' : ℝ → ℝ}
    (htan : ∀ d y : ℝ, 0 < d → 0 ≤ y → F d + (y - d) * F' d ≤ F y)
    {D m k x : ℝ} (hm : 0 < m) (hm' : 0 < m - k - 1)
    (hd : 0 < D / m) (hd' : 0 ≤ (D - 2 * k - 2 * x) / (m - k - 1))
    (hgood : (k + 1) * (F (D / m) - (D / m) * F' (D / m))
      + (2 * k + 2 * x) * F' (D / m) ≤ 1) :
    m * F (D / m) ≤ (m - k - 1) * F ((D - 2 * k - 2 * x) / (m - k - 1)) + 1 := by
  have htan' := htan (D / m) ((D - 2 * k - 2 * x) / (m - k - 1)) hd hd'
  have hrel : (m - k - 1) * ((D - 2 * k - 2 * x) / (m - k - 1) - D / m)
      = (k + 1) * (D / m) - 2 * k - 2 * x := by
    field_simp
    ring
  have h1 : (m - k - 1) * F (D / m)
      + (m - k - 1) * (((D - 2 * k - 2 * x) / (m - k - 1) - D / m) * F' (D / m))
      ≤ (m - k - 1) * F ((D - 2 * k - 2 * x) / (m - k - 1)) := by
    have h := mul_le_mul_of_nonneg_left htan' (le_of_lt hm')
    rw [mul_add] at h
    exact h
  have hrel2 : (m - k - 1) * (((D - 2 * k - 2 * x) / (m - k - 1) - D / m) * F' (D / m))
      = ((k + 1) * (D / m) - 2 * k - 2 * x) * F' (D / m) := by
    rw [← mul_assoc, hrel]
  rw [hrel2] at h1
  nlinarith [hgood, h1, hm]

/-- **Shearer's inductive estimate.**  Every nonempty `S` contains an independent `T ⊆ S` with
`|S| · F(2e(S)/|S|) ≤ |T|`.  Strong induction on `|S|`: the good vertex is deleted together with
its `S`-neighbourhood (`delNbr`), and the cost bound `gv ≤ 1` is exactly the step inequality. -/
theorem exists_indep_ge (G : SimpleGraph V) [DecidableRel G.Adj] (htri : G.CliqueFree 3) :
    ∀ (m : ℕ), ∀ S : Finset V, S.card = m → S.Nonempty →
      ∃ T : Finset V, T ⊆ S ∧ G.IsIndepSet (T : Set V) ∧
        (S.card : ℝ) * F (esumR G S / (S.card : ℝ)) ≤ (T.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hSc hSne
    have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
    by_cases hDz : esumR G S = 0
    · -- edgeless: `S` itself is independent
      have hsum0 : ∑ u ∈ S, (degIn G S u : ℝ) = 0 := by
        simpa only [esumR] using hDz
      have hk0 : ∀ u ∈ S, degIn G S u = 0 := by
        intro u hu
        have hnn : ∀ w ∈ S, (0 : ℝ) ≤ (degIn G S w : ℝ) := fun w _ => by positivity
        have hle : (degIn G S u : ℝ) ≤ 0 := by
          have h := Finset.single_le_sum (f := fun w => (degIn G S w : ℝ)) hnn hu
          rwa [hsum0] at h
        have hge : (0 : ℝ) ≤ (degIn G S u : ℝ) := by positivity
        have : (degIn G S u : ℝ) = 0 := le_antisymm hle hge
        exact_mod_cast this
      refine ⟨S, Finset.Subset.refl S, ?_, ?_⟩
      · rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hne hadj
        have hpos : 0 < degIn G S a := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hadj⟩⟩
        have h0 := hk0 a ha
        omega
      · have hAv : esumR G S / (S.card : ℝ) = 0 := by rw [hDz]; simp
        rw [hAv, F_zero_aux]
        simp
    · have hDpos : 0 < esumR G S :=
        lt_of_le_of_ne (by simp only [esumR]; positivity) (Ne.symm hDz)
      obtain ⟨v, hv, hgv⟩ := exists_good_vertex G htri S hSne
      set k : ℕ := degIn G S v with hk
      set xc : ℕ := xCount G S v with hxc
      set T0 : Finset V := delNbr G S v with hT0
      have hgood : ((k : ℝ) + 1) * (F (esumR G S / (S.card : ℝ))
            - (esumR G S / (S.card : ℝ)) * F' (esumR G S / (S.card : ℝ)))
          + (2 * (k : ℝ) + 2 * (xc : ℝ)) * F' (esumR G S / (S.card : ℝ)) ≤ 1 := by
        simpa only [gv] using hgv
      by_cases hT0e : T0 = ∅
      · -- `delNbr = ∅`: `S = {v} ∪ N(v)`; `N(v)` is independent
        have hAdjv : ∀ u ∈ S, u ≠ v → G.Adj v u := by
          intro u huS huv
          by_contra h
          have hmem : u ∈ delNbr G S v := (mem_delNbr (G := G)).mpr ⟨huS, huv, h⟩
          rw [← hT0] at hmem
          rw [hT0e] at hmem
          exact absurd hmem (Finset.notMem_empty u)
        rcases Nat.lt_or_ge S.card 2 with hsmall | hbig
        · -- a single vertex: `S` itself
          have hS1 : S.card = 1 := by omega
          obtain ⟨y, hSy⟩ := Finset.card_eq_one.mp hS1
          refine ⟨S, Finset.Subset.refl S, ?_, ?_⟩
          · rw [SimpleGraph.isIndepSet_iff]
            intro a ha b hb hne hadj
            have haz : a = y := by simpa [hSy] using ha
            have hbz : b = y := by simpa [hSy] using hb
            subst haz
            subst hbz
            exact G.irrefl hadj
          · have hd0 : 0 ≤ esumR G S / (S.card : ℝ) :=
              div_nonneg (by simp only [esumR]; positivity) hSR.le
            have h1 : F (esumR G S / (S.card : ℝ)) ≤ 1 := F_le_one hd0
            rw [hS1] at h1 ⊢
            push_cast
            simpa using h1
        · -- `|S| ≥ 2`: take `T = S.erase v = N(v)`, `d ≥ 1` so `|S| F d ≤ |S|/2 ≤ |S| - 1`
          have hTind : G.IsIndepSet ((S.erase v : Finset V) : Set V) := by
            rw [SimpleGraph.isIndepSet_iff]
            intro a ha b hb hne hadj
            simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff] at ha hb
            exact not_adj_of_adj_common (G := G) htri (hAdjv a ha.1 ha.2) (hAdjv b hb.1 hb.2) hadj
          refine ⟨S.erase v, Finset.erase_subset v S, hTind, ?_⟩
          have hcarde : ((S.erase v).card : ℝ) = (S.card : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem hv]
            have h1 : 1 ≤ S.card := by omega
            rw [Nat.cast_sub h1]
            push_cast
            ring
          rw [hcarde]
          set N : Finset V := S.filter (fun u => G.Adj v u) with hN
          have hvN : v ∉ N := by rw [hN]; simp
          have hSeq : S = insert v N := by
            refine Finset.Subset.antisymm ?_ ?_
            · intro u hu
              rcases eq_or_ne u v with rfl | huv
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, hAdjv u hu huv⟩)
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu
              · exact hv
              · exact (Finset.mem_filter.mp hu).1
          have hNeqR : (N.card : ℝ) = (S.card : ℝ) - 1 := by
            have hc : (insert v N).card = N.card + 1 := Finset.card_insert_of_notMem hvN
            rw [← hSeq] at hc
            have h1 : 1 ≤ S.card := by omega
            rw [show N.card = S.card - 1 from by omega, Nat.cast_sub h1]
            push_cast
            ring
          have hsplit : esumR G S = (degIn G S v : ℝ) + ∑ u ∈ N, (degIn G S u : ℝ) := by
            simp only [esumR]
            rw [hSeq, Finset.sum_insert hvN]
          have hN1 : ∀ u ∈ N, (1 : ℝ) ≤ (degIn G S u : ℝ) := by
            intro u hu
            have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
            have hpos : 0 < degIn G S u :=
              Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv.symm⟩⟩
            exact_mod_cast hpos
          have hNsum : (N.card : ℝ) ≤ ∑ u ∈ N, (degIn G S u : ℝ) := by
            calc (N.card : ℝ) = ∑ _u ∈ N, (1 : ℝ) := by simp
              _ ≤ ∑ u ∈ N, (degIn G S u : ℝ) := Finset.sum_le_sum hN1
          have hkR : (k : ℝ) = (N.card : ℝ) := rfl
          have hDge : 2 * ((S.card : ℝ) - 1) ≤ esumR G S := by
            have hdegv : (degIn G S v : ℝ) = (k : ℝ) := rfl
            rw [hsplit, hdegv, hkR]
            nlinarith [hNsum, hNeqR]
          have hd1 : 1 ≤ esumR G S / (S.card : ℝ) := by
            rw [le_div_iff₀ hSR]
            have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbig
            nlinarith [hDge]
          have hmul : (S.card : ℝ) * F (esumR G S / (S.card : ℝ))
              ≤ (S.card : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (F_le_half hd1) (le_of_lt hSR)
          have hm2 : (S.card : ℝ) * (1 / 2) ≤ (S.card : ℝ) - 1 := by
            have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbig
            linarith
          linarith
      · -- delete `v` with its neighbourhood and recurse
        have hT0ne : T0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0e
        have hlt : T0.card < m := by
          have hc := card_delNbr (G := G) htri (S := S) (v := v) hv
          rw [← hT0] at hc
          omega
        obtain ⟨T', hT'sub, hT'ind, hT'bound⟩ := ih T0.card hlt T0 rfl hT0ne
        have hvT0 : v ∉ T0 := by rw [hT0]; simp [delNbr]
        have hvT' : v ∉ T' := fun h => hvT0 (hT'sub h)
        have hdel : ∀ u ∈ T', u ∈ delNbr G S v := fun u hu => by rw [← hT0]; exact hT'sub hu
        refine ⟨insert v T', ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hv
          · exact delNbr_subset G S v (hdel u hu)
        · rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hne hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha
          · rcases hb with rfl | hb
            · exact G.irrefl hadj
            · exact ((mem_delNbr (G := G)).mp (hdel b hb)).2.2 hadj
          · rcases hb with rfl | hb
            · exact ((mem_delNbr (G := G)).mp (hdel a ha)).2.2 hadj.symm
            · exact hT'ind ha hb hne hadj
        · obtain ⟨hcard_rel, hD_rel⟩ := cast_relations (G := G) htri (S := S) (v := v) hv
          rw [← hT0] at hcard_rel hD_rel
          have hcard_ins : ((insert v T').card : ℝ) = (T'.card : ℝ) + 1 := by
            rw [Finset.card_insert_of_notMem hvT']
            push_cast
            ring
          rw [hcard_ins]
          have hm'pos : 0 < (S.card : ℝ) - (k : ℝ) - 1 := by
            rw [← hcard_rel]
            exact_mod_cast (Finset.card_pos.mpr hT0ne)
          have hd' : 0 ≤ (esumR G S - 2 * (k : ℝ) - 2 * (xc : ℝ)) /
              ((S.card : ℝ) - (k : ℝ) - 1) := by
            rw [← hD_rel, ← hcard_rel]
            have h1 : (0 : ℝ) ≤ esumR G T0 := by
              simp only [esumR]
              positivity
            have h2 : (0 : ℝ) < (T0.card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr hT0ne)
            exact div_nonneg h1 h2.le
          have hstep := step_bound' (F := F) (F' := F')
            (fun DD yy hDD hyy => F_supporting hDD hyy)
            (D := esumR G S) (m := (S.card : ℝ)) (k := (k : ℝ)) (x := (xc : ℝ))
            hSR hm'pos (div_pos hDpos hSR) hd' hgood
          have hstep' : (S.card : ℝ) * F (esumR G S / (S.card : ℝ))
              ≤ (T0.card : ℝ) * F (esumR G T0 / (T0.card : ℝ)) + 1 := by
            rw [← hcard_rel, ← hD_rel] at hstep
            exact hstep
          linarith [hT'bound]

end OMA.E165Support

/-- **Step H1, Shearer's weak bound.** A triangle-free graph on `n` vertices with `2|E| ≤ n·d`
(`d ≥ 2`) has an independent set `S` with `n·(log d − 1) ≤ |S|·d`. -/
theorem sol (d : ℝ) (hd : 2 ≤ d) (n : ℕ) (G : SimpleGraph (Fin n)) (htriangle : G.CliqueFree 3)
    (hdeg : 2 * (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) * d) :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
      (n : ℝ) * (Real.log d - 1) ≤ (S.card : ℝ) * d := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    exact ⟨∅, by simp, by simp⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  -- the degree sum over all vertices is twice the number of edges
  have hdegsum : (∑ v : Fin n, (OMA.E165Support.degIn G Finset.univ v : ℝ))
      = 2 * (G.edgeSet.ncard : ℝ) := by
    have hdeg (v : Fin n) : OMA.E165Support.degIn G Finset.univ v = G.degree v := by
      have hset : Finset.univ.filter (fun w => G.Adj v w) = G.neighborFinset v := by
        ext w
        simp
      change (Finset.univ.filter (fun w => G.Adj v w)).card = G.degree v
      rw [hset, G.card_neighborFinset_eq_degree]
    have hnat : (∑ v : Fin n, OMA.E165Support.degIn G Finset.univ v) = 2 * G.edgeSet.ncard := by
      simp_rw [hdeg]
      rw [G.sum_degrees_eq_twice_card_edges]
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this
    simpa using this
  have hDuniv : OMA.E165Support.esumR G (Finset.univ : Finset (Fin n))
      = 2 * (G.edgeSet.ncard : ℝ) := by
    simp only [OMA.E165Support.esumR]
    simpa using hdegsum
  obtain ⟨T, -, hTind, hTbound⟩ :=
    OMA.E165Support.exists_indep_ge (G := G) htriangle n Finset.univ (by simp)
      ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
  have hcard_univ : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
  rw [hcard_univ, hDuniv] at hTbound
  -- compare the average degree with the given `d`
  have hAv0 : (0 : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (n : ℝ) := by positivity
  have hAvle : 2 * (G.edgeSet.ncard : ℝ) / (n : ℝ) ≤ d := by
    rw [div_le_iff₀ hnR]
    linarith [hdeg]
  have hmono : OMA.E165Support.F d ≤ OMA.E165Support.F (2 * (G.edgeSet.ncard : ℝ) / (n : ℝ)) :=
    OMA.E165Support.F_antitone_nonneg hAv0 hAvle
  have hnF : (n : ℝ) * OMA.E165Support.F d ≤ (T.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hmono (le_of_lt hnR)) hTbound
  refine ⟨T, hTind, ?_⟩
  have hlow : (Real.log d - 1) / d ≤ OMA.E165Support.F d :=
    OMA.E165Support.F_ge_log (by linarith)
  have h1 : (n : ℝ) * ((Real.log d - 1) / d) ≤ (n : ℝ) * OMA.E165Support.F d :=
    mul_le_mul_of_nonneg_left hlow (le_of_lt hnR)
  have h2 : (n : ℝ) * ((Real.log d - 1) / d) ≤ (T.card : ℝ) := le_trans h1 hnF
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ d)
  have h4 : (n : ℝ) * ((Real.log d - 1) / d) * d = (n : ℝ) * (Real.log d - 1) := by
    field_simp
  rw [h4] at h3
  linarith [h3]

open OMA.E165Support in
theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H1 := by
  intro d hd n G htriangle hdeg
  exact sol d hd n G htriangle hdeg



