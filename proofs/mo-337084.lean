import OMAStatements.S_mo_337084
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Holder
/-!
# A planar Jordan Hölder domain failing volume doubling and uniform Poincaré (MO 337084)

We construct an explicit closed-form Riemann map `f : 𝔻 → D` extending continuously and injectively
to the closed unit disk `𝔻̄`:
`f(z) = z + ∑_{k ≥ 0} ζ_k (w_k log(2 / u_k(z)) + (r_k / 4) (δ_k / u_k(z))^{1/2})`,
where `m_k = k + 20`, `ζ_k = exp(i 2^{-(k+3)})`, `r_k = exp(-2 m_k)`, `w_k = r_k / m_k`,
`δ_k = exp(-12 m_k)`, and `u_k(z) = 1 + δ_k - conj(ζ_k) z`.

Each summand attaches along a well-separated boundary point `ζ_k` a slender radial mushroom: a
narrow neck of length `~ 12 r_k` and width `~ π r_k / m_k` capped by a round bulb containing an
open Euclidean ball of radius `(4 / 1000) r_k`. Because `r_k / δ_k^{1/10} = exp(-(4/5) m_k)` is
summable, `f` is `(1 / 10)`-Hölder continuous on `𝔻̄` and univalent on `𝔻̄`, so `D = f(𝔻)` is a
Jordan Hölder domain. Along the neck midpoints `x_k = f(ζ_k (1 - exp(-6 m_k))) ∈ D`, the intrinsic
ball ratio `m(B(x_k, 16 r_k)) / m(B(x_k, r_k))` grows linearly in `m_k` (refuting volume
doubling), while smooth transition functions supported across the `k`-th neck separate the bulb
ball from an interior body ball inside `B(x_k, 16 r_k)` with Dirichlet energy `O(1 / m_k)`
(refuting the uniform `L²` Poincaré inequality).
-/

open Complex Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace MO337084Proof

/-! ## Section 1: Parameters and elementary exponential estimates -/

private abbrev idx (k : ℕ) : ℕ := k + 20

private noncomputable def theta (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 3)

private noncomputable def zeta (k : ℕ) : ℂ := Complex.exp ((theta k : ℂ) * Complex.I)

private noncomputable abbrev rad (k : ℕ) : ℝ := Real.exp (-2 * (idx k : ℝ))

private noncomputable abbrev wid (k : ℕ) : ℝ := rad k / (idx k : ℝ)

private noncomputable abbrev del (k : ℕ) : ℝ := Real.exp (-12 * (idx k : ℝ))

private noncomputable def uFn (k : ℕ) (z : ℂ) : ℂ :=
  ((1 + del k : ℝ) : ℂ) - star (zeta k) * z

private lemma idx_ge (k : ℕ) : (20 : ℝ) ≤ (idx k : ℝ) := by
  unfold idx; exact_mod_cast Nat.le_add_left 20 k

private lemma idx_pos (k : ℕ) : (0 : ℝ) < (idx k : ℝ) :=
  lt_of_lt_of_le (by norm_num) (idx_ge k)

private lemma rad_pos (k : ℕ) : 0 < rad k := Real.exp_pos _

private lemma wid_pos (k : ℕ) : 0 < wid k := div_pos (rad_pos k) (idx_pos k)

private lemma del_pos (k : ℕ) : 0 < del k := Real.exp_pos _

private lemma wid_le_rad_div_20 (k : ℕ) : wid k ≤ rad k / 20 :=
  div_le_div_of_nonneg_left (rad_pos k).le (by norm_num) (idx_ge k)

private lemma wid_le_rad (k : ℕ) : wid k ≤ rad k :=
  (wid_le_rad_div_20 k).trans (by linarith [rad_pos k])

private lemma exp_one_gt : (27 / 10 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h : (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ exp_one_gt (by norm_num) two_ne_zero
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h
  linarith

private lemma exp_neg_one_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) two_pos]
  linarith [exp_one_gt]

private lemma exp_neg_two_le : Real.exp (-2) ≤ (1 / 7 : ℝ) := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
  exact exp_two_gt_seven.le

private lemma exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le n

private lemma exp_neg_ten_le : Real.exp (-10) ≤ (1 / 1000 : ℝ) :=
  (show Real.exp (-10) = Real.exp (-((10 : ℕ) : ℝ)) by norm_num) ▸
    (exp_neg_nat_le 10).trans (by norm_num)

private lemma exp_neg_twenty_le : Real.exp (-20) ≤ (1 / 1000000 : ℝ) :=
  (show Real.exp (-20) = Real.exp (-((20 : ℕ) : ℝ)) by norm_num) ▸
    (exp_neg_nat_le 20).trans (by norm_num)

private lemma exp_neg_forty_le : Real.exp (-40) ≤ (1 / 1000000000000 : ℝ) :=
  (show Real.exp (-40) = Real.exp (-((40 : ℕ) : ℝ)) by norm_num) ▸
    (exp_neg_nat_le 40).trans (by norm_num)

private lemma summable_exp_idx {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * (idx k : ℝ))) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg : Summable (fun k : ℕ => Real.exp (-20 * c) * (Real.exp (-c)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  refine hg.congr fun k => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  unfold idx; congr 1; push_cast; ring

private lemma tsum_exp_idx_eq {c : ℝ} (hc : 0 < c) :
    (∑' k : ℕ, Real.exp (-c * (idx k : ℝ))) =
      Real.exp (-20 * c) / (1 - Real.exp (-c)) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : (fun k : ℕ => Real.exp (-c * (idx k : ℝ))) =
      fun k : ℕ => Real.exp (-20 * c) * (Real.exp (-c)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; unfold idx; congr 1; push_cast; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, ← div_eq_mul_inv]

private lemma summable_rad : Summable rad := summable_exp_idx (by norm_num)

private lemma tsum_rad_from_le (j : ℕ) :
    (∑' k : ℕ, if j ≤ k then rad k else 0) ≤ (7 / 6 : ℝ) * rad j := by
  have hr : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs : Summable (fun k : ℕ => if j ≤ k then rad k else 0) :=
    summable_rad.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; exact (rad_pos k).le])
  have hshift : (∑' m : ℕ, rad (m + j)) = rad j / (1 - Real.exp (-2)) := by
    have hrew : (fun m : ℕ => rad (m + j)) = fun m : ℕ => rad j * (Real.exp (-2)) ^ m := by
      ext m; unfold rad idx; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, ← div_eq_mul_inv]
  have heq : (∑' k : ℕ, if j ≤ k then rad k else 0) = ∑' m : ℕ, rad (m + j) := by
    rw [← hs.sum_add_tsum_nat_add j]
    have h0 : ∑ i ∈ Finset.range j, (if j ≤ i then rad i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
    rw [h0, zero_add]
    exact tsum_congr fun m => if_pos (Nat.le_add_left j m)
  rw [heq, hshift, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rad_pos j).le
  have h1 : (6 / 7 : ℝ) ≤ 1 - Real.exp (-2) := by linarith [exp_neg_two_le]
  rw [show (7 / 6 : ℝ) = (6 / 7 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h1

private lemma tsum_rad_le : (∑' k : ℕ, rad k) ≤ (1 / 1000000000 : ℝ) := by
  rw [show rad = fun k : ℕ => Real.exp (-2 * (idx k : ℝ)) from rfl,
    tsum_exp_idx_eq (by norm_num), show (-20 : ℝ) * 2 = -40 by norm_num]
  have h1 : (6 / 7 : ℝ) ≤ 1 - Real.exp (-2) := by linarith [exp_neg_two_le]
  calc Real.exp (-40) / (1 - Real.exp (-2))
      ≤ (1 / 1000000000000 : ℝ) / (6 / 7) :=
        div_le_div₀ (by norm_num) exp_neg_forty_le (by norm_num) h1
    _ ≤ (1 / 1000000000 : ℝ) := by norm_num

private lemma rad_le_small_pow (k : ℕ) :
    100 * rad k ≤ (1 / 2 : ℝ) ^ (k + 8) := by
  have hk : Real.exp (-2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_le.trans (by norm_num)) k
  have hrad : rad k = Real.exp (-40) * Real.exp (-2) ^ k := by
    unfold rad idx; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hrad, pow_add]
  have h40 : 100 * Real.exp (-40) ≤ (1 / 2 : ℝ) ^ 8 := by linarith [exp_neg_forty_le]
  calc 100 * (Real.exp (-40) * Real.exp (-2) ^ k)
      = (100 * Real.exp (-40)) * Real.exp (-2) ^ k := by ring
    _ ≤ (1 / 2 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul h40 hk (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 8 := mul_comm _ _

private lemma exp_22_le_quarter_pow (k : ℕ) :
    4 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) ≤ (1 / 4 : ℝ) ^ (k + 6) := by
  have h22 : Real.exp (-(11 / 5 : ℝ)) ≤ (1 / 4 : ℝ) :=
    (Real.exp_le_exp.mpr (by norm_num : -(11 / 5 : ℝ) ≤ -2)).trans
      (exp_neg_two_le.trans (by norm_num))
  have h44 : 4 * Real.exp (-44) ≤ (1 / 4 : ℝ) ^ 6 := by
    have : Real.exp (-44) ≤ Real.exp (-40) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_neg_forty_le]
  have hsplit : Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) =
      Real.exp (-44) * Real.exp (-(11 / 5 : ℝ)) ^ k := by
    unfold idx; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hsplit, pow_add]
  calc 4 * (Real.exp (-44) * Real.exp (-(11 / 5 : ℝ)) ^ k)
      = (4 * Real.exp (-44)) * Real.exp (-(11 / 5 : ℝ)) ^ k := by ring
    _ ≤ (1 / 4 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ k :=
        mul_le_mul h44 (pow_le_pow_left₀ (by positivity) h22 k) (by positivity) (by positivity)
    _ = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ 6 := mul_comm _ _

private lemma del_le_rad (k : ℕ) : del k ≤ rad k :=
  Real.exp_le_exp.mpr (by linarith [idx_pos k])

private lemma del_lt_one (k : ℕ) : del k < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [idx_pos k])

private lemma rad_lt_one (k : ℕ) : rad k < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [idx_pos k])

private lemma m_mul_exp_neg_02_le (k : ℕ) :
    2 * (idx k : ℝ) * Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ)) ≤ (4 / 5 : ℝ) := by
  set x : ℝ := (idx k : ℝ)
  have hx : 20 ≤ x := idx_ge k
  set y : ℝ := (1 / 5 : ℝ) * x - 4
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have he4 : (50 : ℝ) < Real.exp 4 := by
    have : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at this
    linarith
  have h1 : 50 * (1 + y) ≤ Real.exp ((1 / 5 : ℝ) * x) := by
    rw [show (1 / 5 : ℝ) * x = 4 + y by dsimp [y]; ring, Real.exp_add]
    exact mul_le_mul he4.le hexp (by linarith) (Real.exp_pos 4).le
  have h2 : 2 * x ≤ (4 / 5 : ℝ) * (50 * (1 + y)) := by dsimp [y]; linarith
  rw [show -(1 / 5 : ℝ) * x = -((1 / 5 : ℝ) * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

private lemma m_mul_exp_neg_two_le (k : ℕ) :
    (idx k : ℝ) * Real.exp (-2 * (idx k : ℝ)) ≤ (1 / 1000 : ℝ) := by
  have h1 := m_mul_exp_neg_02_le k
  have h2 : Real.exp (-(9 / 5 : ℝ) * (idx k : ℝ)) ≤ Real.exp (-20) :=
    Real.exp_le_exp.mpr (by linarith [idx_ge k])
  have hsplit : (idx k : ℝ) * Real.exp (-2 * (idx k : ℝ)) =
      ((idx k : ℝ) * Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ))) *
        Real.exp (-(9 / 5 : ℝ) * (idx k : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hsplit]
  calc ((idx k : ℝ) * Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ))) *
        Real.exp (-(9 / 5 : ℝ) * (idx k : ℝ))
      ≤ (2 / 5 : ℝ) * (1 / 1000000 : ℝ) :=
        mul_le_mul (by linarith) (h2.trans exp_neg_twenty_le) (by positivity) (by norm_num)
    _ ≤ (1 / 1000 : ℝ) := by norm_num

private lemma summable_far_lip :
    Summable (fun i : ℕ => 2 * wid i * (4 : ℝ) ^ (i + 7)) := by
  have hq : (4 : ℝ) * Real.exp (-2) < 1 := by linarith [exp_neg_two_le]
  have hg : Summable (fun i : ℕ =>
      (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (4 * Real.exp (-2)) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  refine hg.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have hw := wid_le_rad_div_20 i
  have hrad : rad i = Real.exp (-40) * Real.exp (-2) ^ i := by
    unfold rad idx; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  calc 2 * wid i * (4 : ℝ) ^ (i + 7)
      ≤ 2 * (rad i / 20) * (4 : ℝ) ^ (i + 7) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (4 * Real.exp (-2)) ^ i := by
        rw [hrad, pow_add, mul_pow]; ring

private lemma tsum_far_lip_le :
    (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) ≤ (1 / 10000 : ℝ) := by
  have hq : (4 : ℝ) * Real.exp (-2) < 1 := by linarith [exp_neg_two_le]
  have hg : Summable (fun i : ℕ =>
      (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (4 * Real.exp (-2)) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  have hle : (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) ≤
      ∑' i : ℕ, (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (4 * Real.exp (-2)) ^ i := by
    refine summable_far_lip.tsum_le_tsum (fun i => ?_) hg
    have hw := wid_le_rad_div_20 i
    have hrad : rad i = Real.exp (-40) * Real.exp (-2) ^ i := by
      unfold rad idx; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc 2 * wid i * (4 : ℝ) ^ (i + 7)
        ≤ 2 * (rad i / 20) * (4 : ℝ) ^ (i + 7) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (4 * Real.exp (-2)) ^ i := by
          rw [hrad, pow_add, mul_pow]; ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq] at hle
  have hden : (3 / 7 : ℝ) ≤ 1 - 4 * Real.exp (-2) := by linarith [exp_neg_two_le]
  have hinv : (1 - 4 * Real.exp (-2))⁻¹ ≤ (7 / 3 : ℝ) := by
    rw [show (7 / 3 : ℝ) = (3 / 7 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hden
  have hnum : 2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20 ≤ (2 / 1000000000 : ℝ) := by
    linarith [exp_neg_forty_le]
  calc (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7))
      ≤ (2 * (4 : ℝ) ^ 7 * Real.exp (-40) / 20) * (1 - 4 * Real.exp (-2))⁻¹ := hle
    _ ≤ (2 / 1000000000 : ℝ) * (7 / 3 : ℝ) :=
        mul_le_mul hnum hinv (by positivity) (by norm_num)
    _ ≤ (1 / 10000 : ℝ) := by norm_num

/-! ### Boundary points `zeta k` and kernel `uFn k` -/

private lemma norm_zeta (k : ℕ) : ‖zeta k‖ = 1 := by
  unfold zeta; exact Complex.norm_exp_ofReal_mul_I (theta k)

private lemma star_zeta_eq (k : ℕ) :
    star (zeta k) = Complex.exp ((-(theta k) : ℂ) * Complex.I) := by
  unfold zeta
  change (starRingEnd ℂ) (Complex.exp ((theta k : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]; simp

private lemma star_zeta_mul_zeta (k : ℕ) : star (zeta k) * zeta k = 1 := by
  rw [star_zeta_eq]; unfold zeta; rw [← Complex.exp_add]
  have : (-(theta k) : ℂ) * Complex.I + (theta k : ℂ) * Complex.I = 0 := by ring
  rw [this, Complex.exp_zero]

private lemma zeta_mul_star_zeta (k : ℕ) : zeta k * star (zeta k) = 1 := by
  rw [mul_comm, star_zeta_mul_zeta]

private lemma norm_star_zeta (k : ℕ) : ‖star (zeta k)‖ = 1 := by
  rw [norm_star, norm_zeta]

private lemma theta_sub_ge {j k : ℕ} (hjk : j < k) :
    (1 / 2 : ℝ) ^ (j + 4) ≤ theta j - theta k := by
  unfold theta
  have hle : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ (j + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hrew : (1 / 2 : ℝ) ^ (j + 3) = 2 * (1 / 2 : ℝ) ^ (j + 4) := by
    rw [show j + 4 = (j + 3) + 1 by omega, pow_succ]; ring
  linarith

private lemma theta_le_eighth (k : ℕ) : theta k ≤ (1 / 8 : ℝ) := by
  unfold theta
  calc (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 8 := by norm_num

private lemma theta_pos (k : ℕ) : 0 < theta k := by unfold theta; positivity

private lemma one_sub_cos_ge {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 / 4 ≤ 1 - Real.cos t := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have ha : 0 < |t| / 2 := by positivity
    have hle : |t| / 2 ≤ (1 / 2 : ℝ) := by linarith
    have hsin : 3 * |t| / 8 ≤ Real.sin (|t| / 2) := by
      have hc : |t| / 2 - (|t| / 2) ^ 3 / 6 < Real.sin (|t| / 2) :=
        Real.sin_gt_sub_cube ha
      have h3 : (|t| / 2) ^ 3 ≤ (1 / 4 : ℝ) * (|t| / 2) := by
        rw [show (|t| / 2) ^ 3 = (|t| / 2) ^ 2 * (|t| / 2) by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) ha.le
      linarith
    have hcos : 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (|t| / 2)
      have h2m := Real.cos_two_mul' (|t| / 2)
      rw [show 2 * (|t| / 2) = |t| by ring, Real.cos_abs] at h2m
      linarith
    rw [hcos]
    have hsq : (3 * |t| / 8) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith

private lemma norm_zeta_sub_ge {j k : ℕ} (hjk : j < k) :
    (1 / 2 : ℝ) ^ (j + 5) ≤ ‖zeta j - zeta k‖ := by
  have hmul : ‖zeta j - zeta k‖ =
      ‖Complex.exp (((theta j - theta k : ℝ) : ℂ) * Complex.I) - 1‖ := by
    rw [← one_mul ‖zeta j - zeta k‖, ← norm_star_zeta k, ← norm_mul, mul_sub,
      star_zeta_mul_zeta, star_zeta_eq]
    unfold zeta; rw [← Complex.exp_add]
    congr 3; push_cast; ring
  rw [hmul]
  set t : ℝ := theta j - theta k
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (theta_sub_ge hjk)
  have ht_le : t ≤ 1 / 8 := by linarith [theta_le_eighth j, theta_pos k]
  have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
    rw [sub_im, Complex.exp_ofReal_mul_I_im, one_im, sub_zero]
  have h1 : Real.sin t ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
    have := Complex.abs_im_le_norm (Complex.exp ((t : ℂ) * Complex.I) - 1)
    rw [him] at this; exact (le_abs_self _).trans this
  have h2 : t / 2 ≤ Real.sin t := by
    have hc : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht_pos
    have h3 : t ^ 3 ≤ t / 64 := by
      rw [show t ^ 3 = t ^ 2 * t by ring, show t / 64 = (1 / 64 : ℝ) * t by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) ht_pos.le
    linarith
  calc (1 / 2 : ℝ) ^ (j + 5) = (1 / 2 : ℝ) ^ (j + 4) / 2 := by rw [pow_succ]; ring
    _ ≤ t / 2 := by linarith [theta_sub_ge hjk]
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := h2.trans h1

private lemma norm_zeta_sub_symm {j k : ℕ} (h : j ≠ k) :
    (1 / 2 : ℝ) ^ (min j k + 5) ≤ ‖zeta j - zeta k‖ := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simpa only [Nat.min_eq_left hlt.le] using norm_zeta_sub_ge hlt
  · rw [norm_sub_rev]; simpa only [Nat.min_eq_right hgt.le] using norm_zeta_sub_ge hgt

private lemma uFn_re (k : ℕ) (z : ℂ) :
    (uFn k z).re = 1 + del k - (star (zeta k) * z).re := by
  unfold uFn; rw [sub_re, ofReal_re]

private lemma uFn_im (k : ℕ) (z : ℂ) :
    (uFn k z).im = -(star (zeta k) * z).im := by
  unfold uFn; rw [sub_im, ofReal_im, zero_sub]

private lemma re_uFn_ge (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    del k ≤ (uFn k z).re := by
  rw [mem_closedBall_zero_iff] at hz
  have h1 : (star (zeta k) * z).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star_zeta, one_mul]; exact hz)
  rw [uFn_re]; linarith

private lemma re_uFn_pos (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 < (uFn k z).re :=
  lt_of_lt_of_le (del_pos k) (re_uFn_ge k hz)

private lemma norm_uFn_ge (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    del k ≤ ‖uFn k z‖ :=
  (re_uFn_ge k hz).trans (Complex.re_le_norm _)

private lemma norm_uFn_le (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖uFn k z‖ ≤ 3 := by
  rw [mem_closedBall_zero_iff] at hz
  unfold uFn
  calc ‖((1 + del k : ℝ) : ℂ) - star (zeta k) * z‖
      ≤ ‖((1 + del k : ℝ) : ℂ)‖ + ‖star (zeta k) * z‖ := norm_sub_le _ _
    _ = |1 + del k| + ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star_zeta, one_mul]
    _ ≤ 3 := by rw [abs_of_pos (by linarith [del_pos k])]; linarith [del_lt_one k]

private lemma norm_z_sub_zeta_le_uFn (k : ℕ) (z : ℂ) :
    ‖z - zeta k‖ ≤ ‖uFn k z‖ + del k := by
  have heq : ‖z - zeta k‖ = ‖(1 : ℂ) - star (zeta k) * z‖ := by
    rw [← one_mul ‖z - zeta k‖, ← norm_star_zeta k, ← norm_mul, mul_sub,
      star_zeta_mul_zeta, norm_sub_rev]
  rw [heq, show (1 : ℂ) - star (zeta k) * z = uFn k z - (del k : ℂ) by
    unfold uFn; push_cast; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]

private lemma re_uFn_ge_of_norm_ge (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hu : η ≤ ‖uFn k z‖) :
    η ^ 2 / 4 ≤ (uFn k z).re := by
  by_contra hlt; push Not at hlt
  rw [mem_closedBall_zero_iff] at hz
  set w : ℂ := star (zeta k) * z
  have hw : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have : ‖w‖ ≤ 1 := by
      rw [show w = star (zeta k) * z from rfl, norm_mul, norm_star_zeta, one_mul]; exact hz
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq; nlinarith
  have hre_pos : 0 < (uFn k z).re := re_uFn_pos k (mem_closedBall_zero_iff.mpr hz)
  have hre_eq : (uFn k z).re = 1 + del k - w.re := uFn_re k z
  have him_sq : (uFn k z).im ^ 2 ≤ 2 * (uFn k z).re := by
    rw [uFn_im, neg_sq]
    have h1 : -1 ≤ w.re := by nlinarith [sq_nonneg w.im]
    have h2 : 1 - w.re ≤ (uFn k z).re := by linarith [del_pos k]
    calc w.im ^ 2 ≤ 1 - w.re ^ 2 := by linarith
      _ = (1 - w.re) * (1 + w.re) := by ring
      _ ≤ (1 - w.re) * 2 := by nlinarith
      _ ≤ 2 * (uFn k z).re := by linarith
  have husq : η ^ 2 ≤ (uFn k z).re ^ 2 + (uFn k z).im ^ 2 := by
    have : η ^ 2 ≤ ‖uFn k z‖ ^ 2 := pow_le_pow_left₀ hη0.le hu 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  have hre_sq : (uFn k z).re ^ 2 < η ^ 4 / 16 := by nlinarith
  have hη4 : η ^ 4 ≤ η ^ 2 / 4 := by
    have : η ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg η]
  nlinarith

private lemma re_uFn_ge_of_dist_zeta (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) (hd : η ≤ ‖z - zeta k‖) :
    η ^ 2 / 4 ≤ (uFn k z).re := by
  rw [mem_closedBall_zero_iff] at hz
  set w : ℂ := star (zeta k) * z
  have hw : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have : ‖w‖ ≤ 1 := by
      rw [show w = star (zeta k) * z from rfl, norm_mul, norm_star_zeta, one_mul]; exact hz
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq; nlinarith
  have h1w : η ^ 2 ≤ (1 - w.re) ^ 2 + w.im ^ 2 := by
    have heq : ‖z - zeta k‖ = ‖(1 : ℂ) - w‖ := by
      dsimp only [w]; rw [← one_mul ‖z - zeta k‖, ← norm_star_zeta k, ← norm_mul, mul_sub,
        star_zeta_mul_zeta, norm_sub_rev]
    have hsq : η ^ 2 ≤ ‖(1 : ℂ) - w‖ ^ 2 := by rw [← heq]; exact pow_le_pow_left₀ hη0.le hd 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg] at hsq
    linarith
  have hcalc : (1 - w.re) ^ 2 + w.im ^ 2 ≤ 2 * (1 - w.re) := by nlinarith
  have hle : η ^ 2 ≤ 2 * (1 - w.re) := h1w.trans hcalc
  have hnn : 0 ≤ η ^ 2 := sq_nonneg η
  have hdp : 0 < del k := del_pos k
  rw [uFn_re]; change η ^ 2 / 4 ≤ 1 + del k - w.re
  linarith

/-! ## Section 2: The mushroom Riemann map `riemannF`, derivatives, and Hölder bound -/

private noncomputable def phi (k : ℕ) (z : ℂ) : ℂ :=
  zeta k * ((wid k : ℂ) * Complex.log ((2 : ℂ) / uFn k z) +
    ((rad k / 4 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))))

private noncomputable def dphi (k : ℕ) (z : ℂ) : ℂ :=
  (wid k : ℂ) / uFn k z +
    ((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) / uFn k z

private noncomputable def riemannF (z : ℂ) : ℂ :=
  z + ∑' k : ℕ, phi k z

private noncomputable def mushroomDomain : Set ℂ :=
  riemannF '' OMA.S_mo_337084.unitDisk

private lemma pos_div_slitPlane {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : 0 < u.re) :
    (a : ℂ) / u ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos ha hu) (Complex.normSq_pos.mpr (fun h => by simp [h] at hu))

private lemma re_pos_div_pos {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : 0 < u.re) :
    0 < ((a : ℂ) / u).re := by
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos ha hu) (Complex.normSq_pos.mpr (fun h => by simp [h] at hu))

private lemma norm_half_cpow_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ‖w ^ ((1 / 2 : ℂ))‖ = Real.sqrt ‖w‖ := by
  have hne : w ≠ 0 := fun h => by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re,
    Complex.log_re, show ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) by norm_num,
    show ((1 / 2 : ℂ)).im = 0 by norm_num, mul_zero, sub_zero,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hne), Real.sqrt_eq_rpow]

private lemma re_half_cpow_nonneg {w : ℂ} (hw : 0 < w.re) :
    0 ≤ (w ^ ((1 / 2 : ℂ))).re := by
  have hne : w ≠ 0 := fun h => by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero hne, mul_comm, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have him : (((1 / 2 : ℂ)) * Complex.log w).im = Complex.arg w / 2 := by
    rw [Complex.mul_im, Complex.log_im]
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero,
      zero_div, zero_mul, add_zero]
    ring
  rw [him]
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [abs_lt] at harg
  constructor <;> linarith [Real.pi_pos]

private lemma hasDerivAt_uFn (k : ℕ) (z : ℂ) :
    HasDerivAt (uFn k) (-star (zeta k)) z := by
  unfold uFn
  exact ((hasDerivAt_const z ((1 + del k : ℝ) : ℂ)).sub
    ((hasDerivAt_id z).const_mul (star (zeta k)))).congr_deriv (by ring)

private lemma hasDerivAt_phi (k : ℕ) {z : ℂ} (hu : 0 < (uFn k z).re) :
    HasDerivAt (phi k) (dphi k z) z := by
  have hne : uFn k z ≠ 0 := fun h => by simp [h] at hu
  have hdu := hasDerivAt_uFn k z
  have hd2 : HasDerivAt (fun w => (2 : ℂ) / uFn k w)
      ((2 : ℂ) * star (zeta k) / uFn k z ^ 2) z := by
    refine ((hasDerivAt_const z (2 : ℂ)).div hdu hne).congr_deriv ?_
    ring
  have hlog : HasDerivAt (fun w => Complex.log ((2 : ℂ) / uFn k w))
      (star (zeta k) / uFn k z) z := by
    refine (hd2.clog (pos_div_slitPlane two_pos hu)).congr_deriv ?_
    field_simp [hne]
  have hdd : HasDerivAt (fun w => (del k : ℂ) / uFn k w)
      ((del k : ℂ) * star (zeta k) / uFn k z ^ 2) z := by
    refine ((hasDerivAt_const z (del k : ℂ)).div hdu hne).congr_deriv ?_
    ring
  have hdel0 : (del k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (del_pos k).ne'
  have hq0 : (del k : ℂ) / uFn k z ≠ 0 := div_ne_zero hdel0 hne
  have hpow : HasDerivAt (fun w => ((del k : ℂ) / uFn k w) ^ ((1 / 2 : ℂ)))
      ((1 / 2 : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) *
        star (zeta k) / uFn k z) z := by
    refine (hdd.cpow_const (pos_div_slitPlane (del_pos k) hu)).congr_deriv ?_
    rw [show (1 / 2 : ℂ) - 1 = (1 / 2 : ℂ) - (1 : ℂ) from rfl,
      Complex.cpow_sub _ _ hq0, Complex.cpow_one]
    field_simp [hne, hdel0]
  have hsum := ((hlog.const_mul (wid k : ℂ)).add
    (hpow.const_mul ((rad k / 4 : ℝ) : ℂ))).const_mul (zeta k)
  refine hsum.congr_deriv ?_
  unfold dphi
  have hzz : zeta k * star (zeta k) = 1 := zeta_mul_star_zeta k
  rw [Complex.ofReal_div (rad k) 4, Complex.ofReal_ofNat]
  calc zeta k * ((wid k : ℂ) * (star (zeta k) / uFn k z) +
        (rad k : ℂ) / 4 * (1 / 2 * ((del k : ℂ) / uFn k z) ^ (1 / 2 : ℂ) *
          star (zeta k) / uFn k z))
      = (zeta k * star (zeta k)) * ((wid k : ℂ) / uFn k z +
          (rad k : ℂ) / 8 * ((del k : ℂ) / uFn k z) ^ (1 / 2 : ℂ) / uFn k z) := by ring
    _ = _ := by rw [hzz, one_mul, Complex.ofReal_div (rad k) 8, Complex.ofReal_ofNat]

private lemma norm_phi_le (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖phi k z‖ ≤ 13 * rad k := by
  have hre := re_uFn_pos k hz
  have hge := norm_uFn_ge k hz
  have hle := norm_uFn_le k hz
  have hpos : 0 < ‖uFn k z‖ := lt_of_lt_of_le (del_pos k) hge
  have h2re : 0 < ((2 : ℂ) / uFn k z).re := re_pos_div_pos two_pos hre
  have hlog_re : |(Complex.log ((2 : ℂ) / uFn k z)).re| ≤
      12 * (idx k : ℝ) + Real.log 2 := by
    rw [Complex.log_re, norm_div, Complex.norm_ofNat, abs_le]
    have hup : Real.log (2 / ‖uFn k z‖) ≤ 12 * (idx k : ℝ) + Real.log 2 := by
      calc Real.log (2 / ‖uFn k z‖)
          ≤ Real.log (2 / del k) :=
            Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_left zero_le_two (del_pos k) hge)
        _ = Real.log 2 - Real.log (del k) := Real.log_div two_ne_zero (del_pos k).ne'
        _ = 12 * (idx k : ℝ) + Real.log 2 := by unfold del; rw [Real.log_exp]; ring
    have hdn : -(12 * (idx k : ℝ) + Real.log 2) ≤ Real.log (2 / ‖uFn k z‖) := by
      have h1 : Real.log (2 / 3 : ℝ) ≤ Real.log (2 / ‖uFn k z‖) :=
        Real.log_le_log (by norm_num) (div_le_div_of_nonneg_left zero_le_two hpos hle)
      have h2 : -(1 : ℝ) ≤ Real.log (2 / 3 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact exp_neg_one_le.trans (by norm_num)
      linarith [idx_ge k, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    exact ⟨hdn, hup⟩
  have hlog_im : |(Complex.log ((2 : ℂ) / uFn k z)).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2re)).le
  have hlog : ‖Complex.log ((2 : ℂ) / uFn k z)‖ ≤
      12 * (idx k : ℝ) + Real.log 2 + Real.pi / 2 := by
    calc ‖Complex.log ((2 : ℂ) / uFn k z)‖
        ≤ |(Complex.log ((2 : ℂ) / uFn k z)).re| +
            |(Complex.log ((2 : ℂ) / uFn k z)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by linarith
  have hpow : ‖((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))‖ ≤ 1 := by
    rw [norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) hre), norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]
    exact Real.sqrt_le_one.mpr ((div_le_one hpos).mpr hge)
  unfold phi
  rw [norm_mul, norm_zeta, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (wid_pos k), abs_of_pos (by positivity)]
  have hlg2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_d2]
  have hw1 : wid k * (12 * (idx k : ℝ) + Real.log 2 + Real.pi / 2) ≤
      (12 + 3 / 20 : ℝ) * rad k := by
    calc wid k * (12 * (idx k : ℝ) + Real.log 2 + Real.pi / 2)
        ≤ wid k * (12 * (idx k : ℝ) + 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (wid_pos k).le
      _ = 12 * rad k + 3 * wid k := by
          unfold wid; field_simp [(idx_pos k).ne']
      _ ≤ (12 + 3 / 20 : ℝ) * rad k := by linarith [wid_le_rad_div_20 k]
  have hw2 : rad k / 4 * ‖((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))‖ ≤ rad k / 4 :=
    mul_le_of_le_one_right (by positivity) hpow
  have hw0 : wid k * ‖Complex.log ((2 : ℂ) / uFn k z)‖ ≤
      wid k * (12 * (idx k : ℝ) + Real.log 2 + Real.pi / 2) :=
    mul_le_mul_of_nonneg_left hlog (wid_pos k).le
  linarith [rad_pos k]

private lemma norm_dphi_le (k : ℕ) {z : ℂ} (hre : 0 < (uFn k z).re)
    {b : ℝ} (hb : 0 < b) (hu : b ≤ ‖uFn k z‖) :
    ‖dphi k z‖ ≤ (wid k + rad k / 8 * Real.sqrt (del k / b)) / b := by
  have hpos : 0 < ‖uFn k z‖ := lt_of_lt_of_le hb hu
  unfold dphi
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wid_pos k),
    abs_of_pos (by positivity),
    norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) hre),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k), add_div]
  refine add_le_add (div_le_div_of_nonneg_left (wid_pos k).le hb hu)
    (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (del_pos k).le hb hu))
        (by positivity)) hb hu)

private lemma norm_dphi_le_rad_div_del (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖dphi k z‖ ≤ rad k / del k := by
  refine (norm_dphi_le k (re_uFn_pos k hz) (del_pos k) (norm_uFn_ge k hz)).trans ?_
  rw [div_self (del_pos k).ne', Real.sqrt_one, mul_one]
  exact div_le_div_of_nonneg_right (by linarith [wid_le_rad_div_20 k, rad_pos k])
    (del_pos k).le

private lemma norm_dphi_le_far (k : ℕ) {z : ℂ} (hre : 0 < (uFn k z).re)
    (hu : (1 / 4 : ℝ) ^ (k + 7) ≤ ‖uFn k z‖) :
    ‖dphi k z‖ ≤ 2 * wid k * (4 : ℝ) ^ (k + 7) := by
  have hb : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 7) := by positivity
  refine (norm_dphi_le k hre hb hu).trans ?_
  have hdb : del k / (1 / 4 : ℝ) ^ (k + 7) ≤ Real.exp (-4 * (idx k : ℝ)) := by
    rw [one_div, inv_pow, div_inv_eq_mul]
    have h4 : (4 : ℝ) ^ (k + 7) ≤ Real.exp (2 * (idx k : ℝ)) := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by linarith [exp_two_gt_seven]
      calc (4 : ℝ) ^ (k + 7) ≤ (Real.exp 2) ^ (k + 7) :=
            pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (2 * ((k + 7 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (2 * (idx k : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_; unfold idx; push_cast; linarith
    calc del k * (4 : ℝ) ^ (k + 7)
        ≤ Real.exp (-12 * (idx k : ℝ)) * Real.exp (2 * (idx k : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (del_pos k).le
      _ = Real.exp (-10 * (idx k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4 * (idx k : ℝ)) := Real.exp_le_exp.mpr (by linarith [idx_pos k])
  have hsq : Real.sqrt (del k / (1 / 4 : ℝ) ^ (k + 7)) ≤ Real.exp (-2 * (idx k : ℝ)) := by
    refine (Real.sqrt_le_sqrt hdb).trans ?_
    rw [show -4 * (idx k : ℝ) = 2 * (-2 * (idx k : ℝ)) by ring,
      show (2 : ℝ) * (-2 * (idx k : ℝ)) = ((2 : ℕ) : ℝ) * (-2 * (idx k : ℝ)) by norm_num,
      Real.exp_nat_mul, sq, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hbulb : rad k / 8 * Real.sqrt (del k / (1 / 4 : ℝ) ^ (k + 7)) ≤ wid k := by
    unfold wid
    rw [le_div_iff₀ (idx_pos k)]
    calc rad k / 8 * Real.sqrt (del k / (1 / 4 : ℝ) ^ (k + 7)) * (idx k : ℝ)
        ≤ rad k / 8 * ((idx k : ℝ) * Real.exp (-2 * (idx k : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ rad k / 8 * (idx k : ℝ) by positivity)
          linarith
      _ ≤ rad k / 8 * (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (m_mul_exp_neg_two_le k) (by positivity)
      _ ≤ rad k := by linarith [rad_pos k]
  have hsum : wid k + rad k / 8 * Real.sqrt (del k / (1 / 4 : ℝ) ^ (k + 7)) ≤ 2 * wid k := by
    linarith
  calc (wid k + rad k / 8 * Real.sqrt (del k / (1 / 4 : ℝ) ^ (k + 7))) / (1 / 4 : ℝ) ^ (k + 7)
      ≤ (2 * wid k) / (1 / 4 : ℝ) ^ (k + 7) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * wid k * (4 : ℝ) ^ (k + 7) := by rw [one_div, inv_pow, div_inv_eq_mul]

private lemma summable_phi {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Summable (fun k : ℕ => phi k z) :=
  Summable.of_norm_bounded (summable_rad.mul_left 13) fun k => norm_phi_le k hz

private lemma continuousOn_phi (k : ℕ) : ContinuousOn (phi k) (closedBall (0 : ℂ) 1) :=
  fun _ hz => (hasDerivAt_phi k (re_uFn_pos k hz)).continuousAt.continuousWithinAt

private lemma continuousOn_riemannF : ContinuousOn riemannF (closedBall (0 : ℂ) 1) :=
  continuousOn_id.add (continuousOn_tsum (fun k => continuousOn_phi k)
    (summable_rad.mul_left 13) fun k => fun {_} hz => norm_phi_le k hz)

private lemma hasDerivAt_riemannF {z : ℂ} (hz : z ∈ OMA.S_mo_337084.unitDisk) :
    HasDerivAt riemannF (1 + ∑' k : ℕ, dphi k z) z := by
  have hzn : ‖z‖ < 1 := by simpa [OMA.S_mo_337084.unitDisk] using hz
  set ρ : ℝ := (1 + ‖z‖) / 2
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hzρ : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; dsimp only [ρ]; linarith
  have hbound : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) ρ,
      ‖dphi k y‖ ≤ 2 * rad k / (1 - ρ) := fun k y hy => by
    have hy1 : y ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (le_trans (mem_ball_zero_iff.mp hy).le hρ1.le)
    have hre : 1 - ρ ≤ (uFn k y).re := by
      have : (star (zeta k) * y).re ≤ ρ :=
        (Complex.re_le_norm _).trans
          (by rw [norm_mul, norm_star_zeta, one_mul]; exact (mem_ball_zero_iff.mp hy).le)
      rw [uFn_re]; linarith [del_pos k]
    have hpos : 0 < 1 - ρ := by linarith
    set b : ℝ := max (del k) (1 - ρ)
    have hb : 0 < b := lt_max_of_lt_right hpos
    have hub : b ≤ ‖uFn k y‖ := max_le (norm_uFn_ge k hy1) (hre.trans (Complex.re_le_norm _))
    have hsq : Real.sqrt (del k / b) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hb).mpr (le_max_left _ _))
    calc ‖dphi k y‖ ≤ (wid k + rad k / 8 * Real.sqrt (del k / b)) / b :=
          norm_dphi_le k (re_uFn_pos k hy1) hb hub
      _ ≤ (2 * rad k) / b :=
          div_le_div_of_nonneg_right
            (by linarith [wid_le_rad k, rad_pos k,
              mul_le_of_le_one_right (show 0 ≤ rad k / 8 by positivity) hsq]) hb.le
      _ ≤ 2 * rad k / (1 - ρ) :=
          div_le_div_of_nonneg_left (by positivity) hpos (le_max_right _ _)
  have hg_sum : Summable (fun k : ℕ => 2 * rad k / (1 - ρ)) :=
    (summable_rad.mul_left 2).div_const (1 - ρ)
  have hρ0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ :=
    mem_ball_self (by dsimp only [ρ]; linarith [norm_nonneg z])
  have hd_all : ∀ (k : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) ρ →
      HasDerivAt (phi k) (dphi k y) y := fun k y hy =>
    hasDerivAt_phi k (re_uFn_pos k
      (mem_closedBall_zero_iff.mpr (le_trans (mem_ball_zero_iff.mp hy).le hρ1.le)))
  have hs0 : Summable (fun k : ℕ => phi k 0) :=
    summable_phi (mem_closedBall_self zero_le_one)
  have hts : HasDerivAt (fun y : ℂ => ∑' k : ℕ, phi k y) (∑' k : ℕ, dphi k z) z :=
    hasDerivAt_tsum_of_isPreconnected (g := phi) (g' := dphi)
      (u := fun k : ℕ => 2 * rad k / (1 - ρ)) (t := ball (0 : ℂ) ρ) (y₀ := 0)
      hg_sum isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected hd_all hbound hρ0 hs0 hzρ
  exact (hasDerivAt_id z).add hts

private lemma summable_dphi {z : ℂ} (hz : z ∈ OMA.S_mo_337084.unitDisk) :
    Summable (fun k : ℕ => dphi k z) := by
  have hzn : ‖z‖ < 1 := by simpa [OMA.S_mo_337084.unitDisk] using hz
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hzn.le
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hzn
  refine Summable.of_norm_bounded ((summable_rad.mul_left 2).div_const (1 - ‖z‖)) fun k => ?_
  set b : ℝ := max (del k) (1 - ‖z‖)
  have hb : 0 < b := lt_max_of_lt_right hpos
  have hre : 1 - ‖z‖ ≤ (uFn k z).re := by
    have : (star (zeta k) * z).re ≤ ‖z‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star_zeta, one_mul])
    rw [uFn_re]; linarith [del_pos k]
  have hub : b ≤ ‖uFn k z‖ := max_le (norm_uFn_ge k hz1) (hre.trans (Complex.re_le_norm _))
  have hsq : Real.sqrt (del k / b) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hb).mpr (le_max_left _ _))
  calc ‖dphi k z‖ ≤ (wid k + rad k / 8 * Real.sqrt (del k / b)) / b :=
        norm_dphi_le k (re_uFn_pos k hz1) hb hub
    _ ≤ (2 * rad k) / b :=
        div_le_div_of_nonneg_right
          (by linarith [wid_le_rad k, rad_pos k,
            mul_le_of_le_one_right (show 0 ≤ rad k / 8 by positivity) hsq]) hb.le
    _ ≤ 2 * rad k / (1 - ‖z‖) :=
        div_le_div_of_nonneg_left (by positivity) hpos (le_max_right _ _)

private lemma differentiableOn_riemannF :
    DifferentiableOn ℂ riemannF OMA.S_mo_337084.unitDisk :=
  fun _ hz => (hasDerivAt_riemannF hz).differentiableAt.differentiableWithinAt

private lemma holder_phi (k : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1) :
    ‖phi k z₁ - phi k z₂‖ ≤
      26 * Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) := by
  set h : ℝ := ‖z₁ - z₂‖
  by_cases hh0 : h = 0
  · have hz : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hh0)
    rw [hz, sub_self, norm_zero, hh0, Real.zero_rpow (by norm_num), mul_zero]
  · have hpos : 0 < h := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
    have hrad_eq : rad k / (del k) ^ (1 / 10 : ℝ) =
        Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) := by
      unfold rad del
      rw [← Real.exp_mul, ← Real.exp_sub]; congr 1; ring
    by_cases hle : h ≤ del k
    · have hmvt : ‖phi k z₁ - phi k z₂‖ ≤ (rad k / del k) * h :=
        (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw => (hasDerivAt_phi k (re_uFn_pos k hw)).hasDerivWithinAt)
          (fun w hw => norm_dphi_le_rad_div_del k hw) h₂ h₁
      have hpow : (h / del k) ^ (9 / 10 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one (del_pos k)).mpr hle) (by norm_num)
      have hsplit : (rad k / del k) * h =
          (rad k / (del k) ^ (1 / 10 : ℝ)) * (h / del k) ^ (9 / 10 : ℝ) *
            h ^ (1 / 10 : ℝ) := by
        rw [Real.div_rpow hpos.le (del_pos k).le]
        have hd1 : (del k) ^ (1 / 10 : ℝ) * (del k) ^ (9 / 10 : ℝ) = del k := by
          rw [← Real.rpow_add (del_pos k)]; norm_num
        have hh1 : h ^ (9 / 10 : ℝ) * h ^ (1 / 10 : ℝ) = h := by
          rw [← Real.rpow_add hpos]; norm_num
        have hd0 : (del k) ^ (1 / 10 : ℝ) ≠ 0 := by positivity
        have hd9 : (del k) ^ (9 / 10 : ℝ) ≠ 0 := by positivity
        calc rad k / del k * h
            = rad k / ((del k) ^ (1 / 10 : ℝ) * (del k) ^ (9 / 10 : ℝ)) *
                (h ^ (9 / 10 : ℝ) * h ^ (1 / 10 : ℝ)) := by rw [hd1, hh1]
          _ = _ := by field_simp [hd0, hd9]
      rw [hsplit, hrad_eq] at hmvt
      refine hmvt.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) * (h / del k) ^ (9 / 10 : ℝ)
          ≤ Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 26 * Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) := by
            linarith [Real.exp_pos (-(4 / 5 : ℝ) * (idx k : ℝ))]
    · push Not at hle
      have htri : ‖phi k z₁ - phi k z₂‖ ≤ 26 * rad k :=
        (norm_sub_le _ _).trans (by linarith [norm_phi_le k h₁, norm_phi_le k h₂])
      have hdle : (del k) ^ (1 / 10 : ℝ) ≤ h ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (del_pos k).le hle.le (by norm_num)
      have hrad2 : rad k = Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) *
          (del k) ^ (1 / 10 : ℝ) := by
        rw [← hrad_eq, div_mul_cancel₀ _ (by positivity)]
      rw [hrad2] at htri
      exact htri.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hdle (by positivity))

private lemma holderOnWith_riemannF :
    ∃ C : NNReal, HolderOnWith C (1 / 10 : NNReal) riemannF (closedBall (0 : ℂ) 1) := by
  set S : ℝ := ∑' k : ℕ, 26 * Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ))
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k => by positivity
  let C : NNReal := ⟨2 + S, by positivity⟩
  refine ⟨C, fun z₁ h₁ z₂ h₂ => ?_⟩
  have hrp : ENNReal.ofReal (dist z₁ z₂) ^ ((1 / 10 : NNReal) : ℝ) =
      ENNReal.ofReal (dist z₁ z₂ ^ (1 / 10 : ℝ)) := by
    rw [show ((1 / 10 : NNReal) : ℝ) = (1 / 10 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (2 + S) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [edist_dist, edist_dist, hrp, hC, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [dist_eq_norm]
  have hle2 : ‖z₁ - z₂‖ ≤ 2 :=
    (norm_sub_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp h₁, mem_closedBall_zero_iff.mp h₂])
  have hid : ‖z₁ - z₂‖ ≤ 2 * ‖z₁ - z₂‖ ^ ((1 / 10 : NNReal) : ℝ) := by
    have hcoe : ((1 / 10 : NNReal) : ℝ) = (1 / 10 : ℝ) := by norm_num
    rw [hcoe]
    by_cases h0 : ‖z₁ - z₂‖ = 0
    · rw [h0]; simp
    · have hp : 0 < ‖z₁ - z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h9 : (‖z₁ - z₂‖ / 2) ^ (9 / 10 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
      have h2p : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h9' : ‖z₁ - z₂‖ ^ (9 / 10 : ℝ) ≤ 2 := by
        rw [Real.div_rpow hp.le zero_le_two, div_le_one (by positivity)] at h9
        exact h9.trans h2p
      calc ‖z₁ - z₂‖ = ‖z₁ - z₂‖ ^ (9 / 10 : ℝ) * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_add hp]; norm_num
        _ ≤ 2 * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right h9' (by positivity)
  have hsum : ‖(∑' k : ℕ, phi k z₁) - ∑' k : ℕ, phi k z₂‖ ≤
      S * ‖z₁ - z₂‖ ^ ((1 / 10 : NNReal) : ℝ) := by
    have hcoe : ((1 / 10 : NNReal) : ℝ) = (1 / 10 : ℝ) := by norm_num
    rw [hcoe, ← Summable.tsum_sub (summable_phi h₁) (summable_phi h₂)]
    have hdom : Summable (fun k : ℕ =>
        26 * Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ)) :=
      ((summable_exp_idx (by norm_num)).mul_left 26).mul_right _
    calc ‖∑' k : ℕ, (phi k z₁ - phi k z₂)‖
        ≤ ∑' k : ℕ, ‖phi k z₁ - phi k z₂‖ :=
          norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
            fun k => holder_phi k h₁ h₂)
      _ ≤ ∑' k : ℕ, 26 * Real.exp (-(4 / 5 : ℝ) * (idx k : ℝ)) *
            ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) :=
          (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
            fun k => holder_phi k h₁ h₂).tsum_le_tsum (fun k => holder_phi k h₁ h₂) hdom
      _ = S * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) := tsum_mul_right
  unfold riemannF
  rw [show z₁ + (∑' k : ℕ, phi k z₁) - (z₂ + ∑' k : ℕ, phi k z₂) =
    (z₁ - z₂) + ((∑' k : ℕ, phi k z₁) - ∑' k : ℕ, phi k z₂) by ring]
  have hadd : 2 * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) + S * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) =
      (2 + S) * ‖z₁ - z₂‖ ^ (1 / 10 : ℝ) := by ring
  exact (norm_add_le _ _).trans ((add_le_add hid hsum).trans_eq hadd)

/-! ## Section 3: Global injectivity on `closedBall 0 1` and nonvanishing derivative -/

private def setV (k : ℕ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | ‖uFn k z‖ < Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ))}

private def setW (k : ℕ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | ‖uFn k z‖ < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))}

private def setU (k : ℕ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | ‖z - zeta k‖ < (1 / 2 : ℝ) ^ (k + 6)}

private lemma setV_subset_setW (k : ℕ) : setV k ⊆ setW k := fun _ hz =>
  ⟨hz.1, hz.2.trans (Real.exp_lt_exp.mpr (by linarith [idx_pos k]))⟩

private lemma setW_subset_setU (k : ℕ) : setW k ⊆ setU k := fun z hz => by
  refine ⟨hz.1, ?_⟩
  have h1 := norm_z_sub_zeta_le_uFn k z
  have hd : del k < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) :=
    Real.exp_lt_exp.mpr (by linarith [idx_pos k])
  have h2 := exp_22_le_quarter_pow k
  have h42 : (1 / 4 : ℝ) ^ (k + 6) ≤ (1 / 2 : ℝ) ^ (k + 6) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hz2 : ‖uFn k z‖ < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) := hz.2
  linarith [Real.exp_pos (-(11 / 5 : ℝ) * (idx k : ℝ))]

private lemma disjoint_setU {j k : ℕ} (hjk : j ≠ k) {z : ℂ}
    (hj : z ∈ setU j) (hk : z ∈ setU k) : False := by
  wlog hlt : j < k generalizing j k
  · exact this hjk.symm hk hj (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  have hsep := norm_zeta_sub_ge hlt
  have htri : ‖zeta j - zeta k‖ ≤ ‖z - zeta j‖ + ‖z - zeta k‖ := by
    rw [show zeta j - zeta k = (zeta j - z) + (z - zeta k) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_sub_rev])
  have hk_le : (1 / 2 : ℝ) ^ (k + 6) ≤ (1 / 2 : ℝ) ^ (j + 6) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hhalf : (1 / 2 : ℝ) ^ (j + 6) + (1 / 2 : ℝ) ^ (j + 6) = (1 / 2 : ℝ) ^ (j + 5) := by
    rw [show j + 6 = (j + 5) + 1 by omega, pow_succ]; ring
  linarith [hj.2, hk.2]

private lemma lipschitz_phi_outside_setU (i : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (hu₁ : z₁ ∉ setU i) (hu₂ : z₂ ∉ setU i) :
    ‖phi i z₁ - phi i z₂‖ ≤ 2 * wid i * (4 : ℝ) ^ (i + 7) * ‖z₁ - z₂‖ := by
  have hd₁ : (1 / 2 : ℝ) ^ (i + 6) ≤ ‖z₁ - zeta i‖ :=
    not_lt.mp fun h => hu₁ ⟨h₁, h⟩
  have hd₂ : (1 / 2 : ℝ) ^ (i + 6) ≤ ‖z₂ - zeta i‖ :=
    not_lt.mp fun h => hu₂ ⟨h₂, h⟩
  have hη1 : (1 / 2 : ℝ) ^ (i + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : ((1 / 2 : ℝ) ^ (i + 6)) ^ 2 / 4 = (1 / 4 : ℝ) ^ (i + 7) := by
    rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [div_eq_mul_inv, show ((2 : ℝ) ^ 2)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add]
    congr 1; omega
  have hr₁ : (1 / 4 : ℝ) ^ (i + 7) ≤ (uFn i z₁).re :=
    hsq ▸ re_uFn_ge_of_dist_zeta i h₁ (by positivity) hη1 hd₁
  have hr₂ : (1 / 4 : ℝ) ^ (i + 7) ≤ (uFn i z₂).re :=
    hsq ▸ re_uFn_ge_of_dist_zeta i h₂ (by positivity) hη1 hd₂
  let S : Set ℂ := {w ∈ closedBall (0 : ℂ) 1 | (1 / 4 : ℝ) ^ (i + 7) ≤ (uFn i w).re}
  have hconv : Convex ℝ S := by
    refine fun a ha b hb s t hs ht hst => ⟨convex_closedBall (0 : ℂ) 1 ha.1 hb.1 hs ht hst, ?_⟩
    have hlin : (uFn i (s • a + t • b)).re = s * (uFn i a).re + t * (uFn i b).re := by
      simp only [uFn_re, Complex.real_smul, mul_add, add_re]
      have h1 : (star (zeta i) * ((s : ℂ) * a)).re = s * (star (zeta i) * a).re := by
        rw [← mul_assoc, mul_comm (star (zeta i)) (s : ℂ), mul_assoc,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h2 : (star (zeta i) * ((t : ℂ) * b)).re = t * (star (zeta i) * b).re := by
        rw [← mul_assoc, mul_comm (star (zeta i)) (t : ℂ), mul_assoc,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1, h2]
      calc 1 + del i - (s * (star (zeta i) * a).re + t * (star (zeta i) * b).re)
          = (s + t) * (1 + del i) -
              (s * (star (zeta i) * a).re + t * (star (zeta i) * b).re) := by
                rw [hst, one_mul]
        _ = _ := by ring
    rw [hlin]
    calc (1 / 4 : ℝ) ^ (i + 7) = (s + t) * (1 / 4 : ℝ) ^ (i + 7) := by rw [hst, one_mul]
      _ = s * (1 / 4 : ℝ) ^ (i + 7) + t * (1 / 4 : ℝ) ^ (i + 7) := by ring
      _ ≤ s * (uFn i a).re + t * (uFn i b).re :=
          add_le_add (mul_le_mul_of_nonneg_left ha.2 hs) (mul_le_mul_of_nonneg_left hb.2 ht)
  exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hasDerivAt_phi i (re_uFn_pos i hw.1)).hasDerivWithinAt)
    (fun w hw => norm_dphi_le_far i (re_uFn_pos i hw.1) (hw.2.trans (Complex.re_le_norm _)))
    ⟨h₂, hr₂⟩ ⟨h₁, hr₁⟩

private lemma lower_bound_riemannF_sub (j : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (hfar₁ : ∀ i < j, z₁ ∉ setU i) (hfar₂ : ∀ i < j, z₂ ∉ setU i) :
    (99 / 100 : ℝ) * ‖z₁ - z₂‖ - 31 * rad j ≤ ‖riemannF z₁ - riemannF z₂‖ := by
  have hts : ‖(∑' i : ℕ, phi i z₁) - ∑' i : ℕ, phi i z₂‖ ≤
      (1 / 100 : ℝ) * ‖z₁ - z₂‖ + 31 * rad j := by
    rw [← Summable.tsum_sub (summable_phi h₁) (summable_phi h₂)]
    have hsm : Summable (fun i : ℕ => ‖phi i z₁ - phi i z₂‖) :=
      ((summable_phi h₁).sub (summable_phi h₂)).norm
    have hdom : ∀ i : ℕ, ‖phi i z₁ - phi i z₂‖ ≤
        (2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ +
          26 * (if j ≤ i then rad i else 0) := fun i => by
      by_cases hij : i < j
      · rw [if_neg (not_le.mpr hij), mul_zero, add_zero]
        exact lipschitz_phi_outside_setU i h₁ h₂ (hfar₁ i hij) (hfar₂ i hij)
      · rw [if_pos (not_lt.mp hij)]
        have : ‖phi i z₁ - phi i z₂‖ ≤ 26 * rad i :=
          (norm_sub_le _ _).trans (by linarith [norm_phi_le i h₁, norm_phi_le i h₂])
        have hnn : 0 ≤ 2 * wid i * (4 : ℝ) ^ (i + 7) * ‖z₁ - z₂‖ := by positivity
        linarith
    have hs1 : Summable (fun i : ℕ => (2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖) :=
      summable_far_lip.mul_right _
    have hs2 : Summable (fun i : ℕ => 26 * (if j ≤ i then rad i else 0)) :=
      (summable_rad.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        fun i => by split_ifs <;> [exact le_rfl; exact (rad_pos i).le]).mul_left 26
    calc ‖∑' i : ℕ, (phi i z₁ - phi i z₂)‖
        ≤ ∑' i : ℕ, ‖phi i z₁ - phi i z₂‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' i : ℕ, ((2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ +
            26 * (if j ≤ i then rad i else 0)) :=
          hsm.tsum_le_tsum hdom (hs1.add hs2)
      _ = (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ +
            26 * ∑' i : ℕ, (if j ≤ i then rad i else 0) := by
          rw [Summable.tsum_add hs1 hs2, tsum_mul_right, tsum_mul_left]
      _ ≤ (1 / 100 : ℝ) * ‖z₁ - z₂‖ + 31 * rad j := by
          have ha : (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ ≤
              (1 / 100 : ℝ) * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right (tsum_far_lip_le.trans (by norm_num)) (norm_nonneg _)
          have hb := tsum_rad_from_le j
          linarith [rad_pos j]
  unfold riemannF
  have htri : ‖z₁ - z₂‖ - ‖(∑' i : ℕ, phi i z₁) - ∑' i : ℕ, phi i z₂‖ ≤
      ‖(z₁ + ∑' i : ℕ, phi i z₁) - (z₂ + ∑' i : ℕ, phi i z₂)‖ := by
    have := norm_add_le
      ((z₁ + ∑' i : ℕ, phi i z₁) - (z₂ + ∑' i : ℕ, phi i z₂))
      (-((∑' i : ℕ, phi i z₁) - ∑' i : ℕ, phi i z₂))
    rw [norm_neg, show (z₁ + ∑' i : ℕ, phi i z₁) - (z₂ + ∑' i : ℕ, phi i z₂) +
      -((∑' i : ℕ, phi i z₁) - ∑' i : ℕ, phi i z₂) = z₁ - z₂ by ring] at this
    linarith
  linarith

/-! ### Remainder series `remF k` omitting the `k`-th mushroom -/

private noncomputable def remF (k : ℕ) (z : ℂ) : ℂ :=
  z + ∑' j : ℕ, if j = k then 0 else phi j z

private noncomputable def dremF (k : ℕ) (z : ℂ) : ℂ :=
  1 + ∑' j : ℕ, if j = k then 0 else dphi j z

private lemma riemannF_eq_phi_add_remF (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    riemannF z = phi k z + remF k z := by
  unfold riemannF remF
  have hs : Summable (fun j : ℕ => if j = k then (0 : ℂ) else phi j z) :=
    Summable.of_norm_bounded (summable_rad.mul_left 13) fun j => by
      split_ifs
      · simp [(rad_pos j).le]
      · exact norm_phi_le j hz
  have hsp : Summable (fun j : ℕ => if j = k then phi k z else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj =>
      if_neg (by simpa using hj)
  have hadd := Summable.tsum_add hsp hs
  rw [tsum_ite_eq] at hadd
  have heq : (fun j : ℕ => (if j = k then phi k z else 0) +
      (if j = k then 0 else phi j z)) = fun j : ℕ => phi j z := by
    ext j; split_ifs with h <;> simp [h]
  rw [heq] at hadd; rw [hadd]; ring

private lemma re_uFn_far_ball {k j : ℕ} (hjk : j ≠ k) {z : ℂ}
    (hz : z ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) :
    (1 / 4 : ℝ) ^ (j + 7) ≤ (uFn j z).re := by
  rw [mem_ball, dist_eq_norm] at hz
  have hcos : (star (zeta j) * zeta k).re = Real.cos (theta k - theta j) := by
    rw [star_zeta_eq]; unfold zeta; rw [← Complex.exp_add,
      show (-(theta j) : ℂ) * Complex.I + (theta k : ℂ) * Complex.I =
        ((theta k - theta j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hre : (star (zeta j) * z).re ≤ Real.cos (theta k - theta j) + ‖z - zeta k‖ := by
    have hsplit : (star (zeta j) * z).re =
        Real.cos (theta k - theta j) + (star (zeta j) * (z - zeta k)).re := by
      rw [← hcos, ← add_re, ← mul_add]; congr 2; ring
    have hbd : (star (zeta j) * (z - zeta k)).re ≤ ‖z - zeta k‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star_zeta, one_mul])
    linarith
  have habs : |theta k - theta j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [theta_le_eighth k, theta_le_eighth j,
      theta_pos k, theta_pos j]
  have hgap : (1 / 2 : ℝ) ^ (min j k + 4) ≤ |theta k - theta j| := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hts := theta_sub_ge hlt
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 4) := by positivity
      rw [Nat.min_eq_left hlt.le, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hts
    · have hts := theta_sub_ge hgt
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 4) := by positivity
      rw [Nat.min_eq_right hgt.le, abs_of_nonneg (by linarith)]
      exact hts
  have h1c : (1 / 4 : ℝ) ^ (min j k + 5) ≤ 1 - Real.cos (theta k - theta j) := by
    refine le_trans ?_ (one_sub_cos_ge habs)
    have hsq : ((1 / 2 : ℝ) ^ (min j k + 4)) ^ 2 ≤ |theta k - theta j| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    rw [sq_abs] at hsq
    have hrew : ((1 / 2 : ℝ) ^ (min j k + 4)) ^ 2 / 4 = (1 / 4 : ℝ) ^ (min j k + 5) := by
      rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        div_eq_mul_inv, show (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    linarith
  have hsmall : ‖z - zeta k‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (min j k + 5) := by
    have h22 := exp_22_le_quarter_pow k
    have hmk : (1 / 4 : ℝ) ^ (k + 6) ≤ (1 / 4 : ℝ) ^ (min j k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hrew : (1 / 4 : ℝ) ^ (min j k + 6) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (min j k + 5) := by
      rw [pow_succ]; ring
    have hp5 : (0 : ℝ) < (1 / 4 : ℝ) ^ (min j k + 5) := by positivity
    linarith
  have hmj : (1 / 4 : ℝ) ^ (j + 7) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (min j k + 5) := by
    have : (1 / 4 : ℝ) ^ (j + 6) ≤ (1 / 4 : ℝ) ^ (min j k + 5) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp5 : (0 : ℝ) < (1 / 4 : ℝ) ^ (min j k + 5) := by positivity
    rw [show j + 7 = (j + 6) + 1 by omega, pow_succ]
    linarith
  rw [uFn_re]; linarith [del_pos j]

private noncomputable def phiNe (k j : ℕ) (w : ℂ) : ℂ :=
  if j = k then 0 else phi j w

private noncomputable def dphiNe (k j : ℕ) (w : ℂ) : ℂ :=
  if j = k then 0 else dphi j w

private noncomputable def farBound (j : ℕ) : ℝ :=
  2 * wid j * (4 : ℝ) ^ (j + 7)

private lemma hasDerivAt_remF (k : ℕ) {z : ℂ}
    (hz : z ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) :
    HasDerivAt (remF k) (dremF k z) z := by
  have hrB : 0 < 2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) := by positivity
  have hz0 : zeta k ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))) :=
    mem_ball_self hrB
  have hdfk : ∀ (j : ℕ) (w : ℂ),
      w ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))) →
      HasDerivAt (phiNe k j) (dphiNe k j w) w := fun j w hw => by
    unfold phiNe dphiNe
    by_cases h : j = k
    · simp only [if_pos h]; exact hasDerivAt_const w 0
    · simp only [if_neg h]
      have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (j + 7) := by positivity
      exact hasDerivAt_phi j (lt_of_lt_of_le hp (re_uFn_far_ball h hw))
  have hbdfk : ∀ (j : ℕ) (w : ℂ),
      w ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))) →
      ‖dphiNe k j w‖ ≤ farBound j := fun j w hw => by
    unfold dphiNe farBound
    by_cases h : j = k
    · rw [if_pos h, norm_zero]; positivity
    · rw [if_neg h]
      have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (j + 7) := by positivity
      have hr := re_uFn_far_ball h hw
      exact norm_dphi_le_far j (lt_of_lt_of_le hp hr) (hr.trans (Complex.re_le_norm _))
  have hzk : zeta k ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (norm_zeta k).le
  have hsfk0 : Summable (fun j : ℕ => phiNe k j (zeta k)) :=
    Summable.of_norm_bounded (summable_rad.mul_left 13) fun j => by
      unfold phiNe
      by_cases h : j = k
      · rw [if_pos h, norm_zero]; exact mul_nonneg (by norm_num) (rad_pos j).le
      · rw [if_neg h]; exact norm_phi_le j hzk
  have hsfar : Summable farBound := summable_far_lip
  have hts : HasDerivAt (fun w : ℂ => ∑' j : ℕ, phiNe k j w) (∑' j : ℕ, dphiNe k j z) z :=
    hasDerivAt_tsum_of_isPreconnected (g := phiNe k) (g' := dphiNe k) (u := farBound)
      (t := ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) (y₀ := zeta k)
      hsfar isOpen_ball (convex_ball _ _).isPreconnected hdfk hbdfk hz0 hsfk0 hz
  exact (hasDerivAt_id z).add hts

private lemma norm_dremF_sub_one_le (k : ℕ) {z : ℂ}
    (hz : z ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) :
    ‖dremF k z - 1‖ ≤ (1 / 10000 : ℝ) := by
  unfold dremF; rw [add_sub_cancel_left]
  have hbound : ∀ j : ℕ, ‖if j = k then (0 : ℂ) else dphi j z‖ ≤
      2 * wid j * (4 : ℝ) ^ (j + 7) := fun j => by
    by_cases h : j = k
    · simp only [if_pos h, norm_zero]; positivity
    · simp only [if_neg h]
      have hr := re_uFn_far_ball h hz
      exact norm_dphi_le_far j (lt_of_lt_of_le (by positivity) hr)
        (hr.trans (Complex.re_le_norm _))
  have hsm : Summable (fun j : ℕ => ‖if j = k then (0 : ℂ) else dphi j z‖) :=
    summable_far_lip.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hsm).trans
    ((hsm.tsum_le_tsum hbound summable_far_lip).trans tsum_far_lip_le)

private lemma norm_dremF_le_two (k : ℕ) {z : ℂ}
    (hz : z ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) :
    ‖dremF k z‖ ≤ 2 := by
  have := norm_dremF_sub_one_le k hz
  have htri : ‖dremF k z‖ ≤ ‖(1 : ℂ)‖ + ‖dremF k z - 1‖ := by
    simpa using norm_add_le (1 : ℂ) (dremF k z - 1)
  rw [norm_one] at htri; linarith

private lemma norm_remF_sub_id_sub_le (k : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))))
    (h₂ : z₂ ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)))) :
    ‖(remF k z₁ - z₁) - (remF k z₂ - z₂)‖ ≤ (1 / 10000 : ℝ) * ‖z₁ - z₂‖ :=
  (convex_ball _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => ((hasDerivAt_remF k hw).sub (hasDerivAt_id w)).hasDerivWithinAt)
    (fun _ hw => norm_dremF_sub_one_le k hw) h₂ h₁

/-! ### Three-case proof of global injectivity on `closedBall 0 1` -/

private lemma re_deriv_pos_outside_V {z : ℂ} (hz : z ∈ OMA.S_mo_337084.unitDisk)
    (hre : ∀ k : ℕ, (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) ≤ (uFn k z).re) :
    (1 / 2 : ℝ) ≤ (1 + ∑' k : ℕ, dphi k z).re := by
  have hz1 : z ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall hz
  have hsm := summable_dphi hz
  have hre_tsum : (∑' k : ℕ, dphi k z).re = ∑' k : ℕ, (dphi k z).re :=
    Complex.reCLM.map_tsum hsm
  rw [add_re, one_re, hre_tsum]
  have hterm : ∀ k : ℕ, -Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) ≤ (dphi k z).re := fun k => by
    unfold dphi; rw [add_re]
    have h1 : 0 < ((wid k : ℂ) / uFn k z).re :=
      re_pos_div_pos (wid_pos k) (re_uFn_pos k hz1)
    set b : ℝ := (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ))
    have hb : 0 < b := by positivity
    have hub : b ≤ ‖uFn k z‖ := (hre k).trans (Complex.re_le_norm _)
    have h2 : ‖((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) /
        uFn k z‖ ≤ Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) (re_uFn_pos k hz1)),
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]
      have hdb : del k / ‖uFn k z‖ ≤ 4 * Real.exp (-7 * (idx k : ℝ)) := by
        calc del k / ‖uFn k z‖ ≤ del k / b :=
              div_le_div_of_nonneg_left (del_pos k).le hb hub
          _ = 4 * Real.exp (-7 * (idx k : ℝ)) := by
              dsimp [b, del]
              rw [div_eq_mul_inv, mul_inv,
                show ((1 / 4 : ℝ))⁻¹ = (4 : ℝ) by norm_num, ← Real.exp_neg,
                mul_comm (4 : ℝ), ← mul_assoc, ← Real.exp_add, mul_comm _ (4 : ℝ)]
              congr 2; ring
      have hsq : Real.sqrt (del k / ‖uFn k z‖) ≤
          2 * Real.exp (-(7 / 2 : ℝ) * (idx k : ℝ)) := by
        refine (Real.sqrt_le_sqrt hdb).trans ?_
        refine le_of_eq ?_
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two, Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 2; ring
      calc rad k / 8 * Real.sqrt (del k / ‖uFn k z‖) / ‖uFn k z‖
          ≤ rad k / 8 * (2 * Real.exp (-(7 / 2 : ℝ) * (idx k : ℝ))) / b :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsq (by positivity)) hb hub
        _ = Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) := by
            dsimp [b, rad]
            have hmul : Real.exp (-2 * (idx k : ℝ)) / 8 *
                (2 * Real.exp (-(7 / 2 : ℝ) * (idx k : ℝ))) /
                (1 / 4 * Real.exp (-5 * (idx k : ℝ))) =
                Real.exp (-2 * (idx k : ℝ)) * Real.exp (-(7 / 2 : ℝ) * (idx k : ℝ)) /
                Real.exp (-5 * (idx k : ℝ)) := by ring
            rw [hmul, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hre2 : -Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) ≤
        (((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) /
          uFn k z).re := by
      have := (neg_abs_le _).trans (neg_le_neg (Complex.abs_re_le_norm
        (((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) / uFn k z)))
      have := neg_le_neg (Complex.abs_re_le_norm
        (((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) / uFn k z))
      linarith [neg_abs_le (((rad k / 8 : ℝ) : ℂ) *
        (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))) / uFn k z).re, h2]
    linarith
  have hge := ((summable_exp_idx (by norm_num)).neg).tsum_le_tsum hterm
    (Complex.reCLM.summable hsm)
  rw [tsum_neg, tsum_exp_idx_eq (by norm_num),
    show (-20 : ℝ) * (1 / 2) = -10 by norm_num] at hge
  have hhalf : Real.exp (-(1 / 2 : ℝ)) ≤ (4 / 5 : ℝ) := by
    have : Real.exp (-(1 / 2 : ℝ)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num]
      exact exp_neg_one_le.trans (by norm_num)
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hts_le : Real.exp (-10) / (1 - Real.exp (-(1 / 2 : ℝ))) ≤ (1 / 2 : ℝ) := by
    calc Real.exp (-10) / (1 - Real.exp (-(1 / 2 : ℝ)))
        ≤ (1 / 1000 : ℝ) / (1 / 5 : ℝ) :=
          div_le_div₀ (by norm_num) exp_neg_ten_le (by norm_num) (by linarith)
      _ ≤ (1 / 2 : ℝ) := by norm_num
  linarith

private lemma strict_convex_closedBall {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (hne : z₁ ≠ z₂) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((1 - t) • z₁ + t • z₂) ∈ OMA.S_mo_337084.unitDisk := by
  simp only [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff]
  rw [mem_closedBall_zero_iff] at h₁ h₂
  have hs : 0 < 1 - t := sub_pos.mpr ht.2
  have h1sq : ‖z₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z₁]
  have h2sq : ‖z₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z₂]
  have hdiff : 0 < ‖z₁ - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hid : ‖(1 - t) • z₁ + t • z₂‖ ^ 2 + (1 - t) * t * ‖z₁ - z₂‖ ^ 2 =
      (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.real_smul,
      add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, sub_im, mul_im, add_zero]
    ring
  have hlt : ‖(1 - t) • z₁ + t • z₂‖ ^ 2 < 1 := by
    have hprod : 0 < (1 - t) * t * ‖z₁ - z₂‖ ^ 2 := mul_pos (mul_pos hs ht.1) hdiff
    have hrhs : (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 ≤ (1 - t) * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left h1sq hs.le)
        (mul_le_mul_of_nonneg_left h2sq ht.1.le)
    linarith
  nlinarith [norm_nonneg ((1 - t) • z₁ + t • z₂)]

private lemma pos_incr_of_re_deriv_pos {g : ℂ → ℂ} {g' : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (hcont : ContinuousOn g (segment ℝ a b))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' ((1 - t) • a + t • b))
      ((1 - t) • a + t • b))
    (hre : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (g' ((1 - t) • a + t • b)).re) :
    g a ≠ g b := by
  let φ : ℝ → ℝ := fun t => (star (b - a) * g ((1 - t) • a + t • b)).re
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ segment ℝ a b := fun t ht =>
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
  have hγ : Continuous (fun t : ℝ => (1 - t) • a + t • b) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul (hcont.comp hγ.continuousOn hseg))
  have hφd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ
      (‖b - a‖ ^ 2 * (g' ((1 - t) • a + t • b)).re) t := fun t ht => by
    have hlin : HasDerivAt (fun s : ℝ => (1 - s) • a + s • b) (b - a) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
      have h2 := (hasDerivAt_id t).smul_const b
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hcomp := ((hderiv t ht).comp t hlin).const_mul (star (b - a))
    have hre_d : HasDerivAt φ
        (star (b - a) * (g' ((1 - t) • a + t • b) * (b - a))).re t := by
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp)
    refine hre_d.congr_deriv ?_
    have hnorm : star (b - a) * (b - a) = ((‖b - a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, show star (b - a) = (starRingEnd ℂ) (b - a) from rfl,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show star (b - a) * (g' ((1 - t) • a + t • b) * (b - a)) =
      (star (b - a) * (b - a)) * g' ((1 - t) • a + t • b) by ring,
      hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpos_ba : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ zero_lt_one hφc
    (fun t ht => (hφd t ht).differentiableAt.differentiableWithinAt)
  rw [(hφd c hc).deriv, sub_zero, div_one] at hmv
  have hlt : φ 0 < φ 1 := by linarith [mul_pos hpos_ba (hre c hc)]
  intro heq
  have : φ 0 = φ 1 := by dsimp [φ]; simp [heq]
  linarith

private lemma inj_caseA {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (hv₁ : ∀ k : ℕ, z₁ ∉ setV k) (hv₂ : ∀ k : ℕ, z₂ ∉ setV k) (hne : z₁ ≠ z₂) :
    riemannF z₁ ≠ riemannF z₂ := by
  have hre_end : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ k : ℕ, z ∉ setV k) →
      ∀ k : ℕ, (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) ≤ (uFn k z).re :=
    fun z hz hv k => by
      set η : ℝ := Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ))
      have hη1 : η ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by linarith [idx_ge k] : -(5 / 2 : ℝ) * (idx k : ℝ) ≤ -1)).trans
          exp_neg_one_le
      have hu : η ≤ ‖uFn k z‖ := not_lt.mp fun h => hv k ⟨hz, h⟩
      have hsq : η ^ 2 / 4 = (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) := by
        dsimp [η]; rw [sq, ← Real.exp_add]; ring_nf
      exact hsq ▸ re_uFn_ge_of_norm_ge k hz (Real.exp_pos _) hη1 hu
  have hre_seg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
      (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) ≤
        (uFn k ((1 - t) • z₁ + t • z₂)).re := fun t ht k => by
    have hlin : (uFn k ((1 - t) • z₁ + t • z₂)).re =
        (1 - t) * (uFn k z₁).re + t * (uFn k z₂).re := by
      simp only [uFn_re, Complex.real_smul, mul_add, add_re]
      have ha : (star (zeta k) * (((1 - t : ℝ) : ℂ) * z₁)).re =
          (1 - t) * (star (zeta k) * z₁).re := by
        rw [← mul_assoc, mul_comm (star (zeta k)), mul_assoc,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hb : (star (zeta k) * ((t : ℂ) * z₂)).re =
          t * (star (zeta k) * z₂).re := by
        rw [← mul_assoc, mul_comm (star (zeta k)), mul_assoc,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [ha, hb]; ring
    rw [hlin]
    have ha := hre_end z₁ h₁ hv₁ k
    have hb := hre_end z₂ h₂ hv₂ k
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    nlinarith [ht.1]
  exact pos_incr_of_re_deriv_pos (g' := fun w => 1 + ∑' k : ℕ, dphi k w) hne
    (continuousOn_riemannF.mono ((convex_closedBall (0 : ℂ) 1).segment_subset h₁ h₂))
    (fun t ht => hasDerivAt_riemannF (strict_convex_closedBall h₁ h₂ hne ht))
    (fun t ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (re_deriv_pos_outside_V (strict_convex_closedBall h₁ h₂ hne ht) (hre_seg t ht)))

private noncomputable def zOfTau (k : ℕ) (τ : ℂ) : ℂ :=
  zeta k * (((1 + del k : ℝ) : ℂ) - (2 : ℂ) * Complex.exp (-τ))

private noncomputable def stripG (k : ℕ) (τ : ℂ) : ℂ :=
  (wid k : ℂ) * τ +
    ((rad k / 4 * Real.sqrt (del k / 2) : ℝ) : ℂ) * Complex.exp (τ / 2) +
    star (zeta k) * remF k (zOfTau k τ)

private noncomputable def dstripG (k : ℕ) (τ : ℂ) : ℂ :=
  (wid k : ℂ) +
    ((rad k / 8 * Real.sqrt (del k / 2) : ℝ) : ℂ) * Complex.exp (τ / 2) +
    star (zeta k) * (dremF k (zOfTau k τ) * (zeta k * ((2 : ℂ) * Complex.exp (-τ))))

private lemma stripG_hasDerivAt (k : ℕ) {τ : ℂ}
    (hτ : (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 < τ.re)
    (him : |τ.im| ≤ Real.pi / 2) :
    HasDerivAt (stripG k) (dstripG k τ) τ ∧ (0 : ℝ) < (dstripG k τ).re := by
  have hexp_lt : 2 * Real.exp (-τ.re) < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) := by
    have : Real.exp (-τ.re) < Real.exp (-((11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos,
      show -((11 / 5 : ℝ) * (idx k : ℝ)) = -(11 / 5 : ℝ) * (idx k : ℝ) by ring] at this
    linarith
  have hzball : zOfTau k τ ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))) := by
    rw [mem_ball, dist_eq_norm]
    unfold zOfTau
    rw [show zeta k * (((1 + del k : ℝ) : ℂ) - 2 * Complex.exp (-τ)) - zeta k =
      zeta k * ((del k : ℂ) - 2 * Complex.exp (-τ)) by push_cast; ring,
      norm_mul, norm_zeta, one_mul]
    have h1 := norm_sub_le (del k : ℂ) ((2 : ℂ) * Complex.exp (-τ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k), norm_mul,
      Complex.norm_ofNat, Complex.norm_exp, neg_re] at h1
    have hd : del k < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith [idx_pos k])
    linarith
  have hdz : HasDerivAt (zOfTau k) (zeta k * ((2 : ℂ) * Complex.exp (-τ))) τ := by
    unfold zOfTau
    have h1 := ((hasDerivAt_id τ).neg.cexp).const_mul (2 : ℂ)
    have h2 := ((hasDerivAt_const τ ((1 + del k : ℝ) : ℂ)).sub h1).const_mul (zeta k)
    exact h2.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hd1 : HasDerivAt (fun w : ℂ => (wid k : ℂ) * w) (wid k : ℂ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (wid k : ℂ)
  have hd2 : HasDerivAt
      (fun w : ℂ => ((rad k / 4 * Real.sqrt (del k / 2) : ℝ) : ℂ) * Complex.exp (w / 2))
      (((rad k / 8 * Real.sqrt (del k / 2) : ℝ) : ℂ) * Complex.exp (τ / 2)) τ := by
    have := (((hasDerivAt_id τ).div_const (2 : ℂ)).cexp).const_mul
      ((rad k / 4 * Real.sqrt (del k / 2) : ℝ) : ℂ)
    exact this.congr_deriv (by
      simp only [id_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring)
  have hd3 := ((hasDerivAt_remF k hzball).comp τ hdz).const_mul (star (zeta k))
  refine ⟨(hd1.add hd2).add hd3, ?_⟩
  unfold dstripG
  rw [add_re, add_re, ofReal_re]
  have h2_nn : 0 ≤ (((rad k / 8 * Real.sqrt (del k / 2) : ℝ) : ℂ) *
      Complex.exp (τ / 2)).re := by
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    refine mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ?_))
    have : (τ / 2).im = τ.im / 2 := by simp [div_eq_mul_inv]
    rw [this]; rw [abs_le] at him; constructor <;> linarith [Real.pi_pos]
  have h3_norm : ‖star (zeta k) * (dremF k (zOfTau k τ) *
      (zeta k * ((2 : ℂ) * Complex.exp (-τ))))‖ ≤ (4 / 5 : ℝ) * wid k := by
    rw [norm_mul, norm_star_zeta, one_mul, norm_mul, norm_mul, norm_zeta, one_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_exp, neg_re]
    calc ‖dremF k (zOfTau k τ)‖ * (2 * Real.exp (-τ.re))
        ≤ 2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) :=
          mul_le_mul (norm_dremF_le_two k hzball) hexp_lt.le (by positivity) zero_le_two
      _ = (2 * (idx k : ℝ) * Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ))) * wid k := by
          unfold wid rad
          have hm0 : (idx k : ℝ) ≠ 0 := (idx_pos k).ne'
          have hrew : 2 * (idx k : ℝ) * Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ)) *
              (Real.exp (-2 * (idx k : ℝ)) / (idx k : ℝ)) =
              2 * (Real.exp (-(1 / 5 : ℝ) * (idx k : ℝ)) * Real.exp (-2 * (idx k : ℝ))) := by
            field_simp [hm0]
          rw [hrew, ← Real.exp_add]; congr 2; ring
      _ ≤ (4 / 5 : ℝ) * wid k :=
          mul_le_mul_of_nonneg_right (m_mul_exp_neg_02_le k) (wid_pos k).le
  have h3_re : -((4 / 5 : ℝ) * wid k) ≤
      (star (zeta k) * (dremF k (zOfTau k τ) *
        (zeta k * ((2 : ℂ) * Complex.exp (-τ))))).re := by
    have := Complex.abs_re_le_norm
      (star (zeta k) * (dremF k (zOfTau k τ) * (zeta k * ((2 : ℂ) * Complex.exp (-τ)))))
    linarith [neg_abs_le (star (zeta k) * (dremF k (zOfTau k τ) *
      (zeta k * ((2 : ℂ) * Complex.exp (-τ))))).re]
  linarith [wid_pos k]

private lemma stripG_eq_riemannF (k : ℕ) {z : ℂ} (hz : z ∈ setW k) :
    let τ := Complex.log ((2 : ℂ) / uFn k z)
    (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 < τ.re ∧
      |τ.im| ≤ Real.pi / 2 ∧
      zOfTau k τ = z ∧
      stripG k τ = star (zeta k) * riemannF z := by
  intro τ
  have hre : 0 < (uFn k z).re := re_uFn_pos k hz.1
  have hne : uFn k z ≠ 0 := fun h => by simp [h] at hre
  have hupos : 0 < ‖uFn k z‖ := norm_pos_iff.mpr hne
  have h2ne : (2 : ℂ) / uFn k z ≠ 0 := div_ne_zero two_ne_zero hne
  have hτre : (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 < τ.re := by
    dsimp [τ]; rw [Complex.log_re, norm_div, Complex.norm_ofNat]
    have := Real.log_lt_log (by positivity)
      (div_lt_div_of_pos_left two_pos hupos hz.2)
    rwa [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp,
      show Real.log 2 - -(11 / 5 : ℝ) * (idx k : ℝ) =
        (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 by ring] at this
  have hτim : |τ.im| ≤ Real.pi / 2 := by
    dsimp [τ]; rw [Complex.log_im]
    exact (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (re_pos_div_pos two_pos hre))).le
  have hexp_neg : Complex.exp (-τ) = uFn k z / 2 := by
    rw [Complex.exp_neg, Complex.exp_log h2ne, inv_div]
  have hzt : zOfTau k τ = z := by
    unfold zOfTau; rw [hexp_neg, mul_div_cancel₀ _ two_ne_zero]
    unfold uFn
    rw [show ((1 + del k : ℝ) : ℂ) - (((1 + del k : ℝ) : ℂ) - star (zeta k) * z) =
      star (zeta k) * z by ring, ← mul_assoc, zeta_mul_star_zeta, one_mul]
  refine ⟨hτre, hτim, hzt, ?_⟩
  rw [riemannF_eq_phi_add_remF k hz.1, mul_add]
  unfold stripG phi
  rw [hzt, ← mul_assoc, star_zeta_mul_zeta, one_mul]
  congr 1; congr 1
  have hsqrt : ((Real.sqrt (del k / 2) : ℝ) : ℂ) * Complex.exp (τ / 2) =
      ((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ)) := by
    have hd2 : 0 < del k / 2 := by positivity
    have hq0 : (del k : ℂ) / uFn k z ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (del_pos k).ne') hne
    rw [Complex.cpow_def_of_ne_zero hq0,
      show ((Real.sqrt (del k / 2) : ℝ) : ℂ) =
        Complex.exp ((Real.log (del k / 2) : ℂ) / 2) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd2, Complex.ofReal_exp]; congr 1
        push_cast; ring,
      ← Complex.exp_add]
    have hlog_eq : Complex.log ((del k : ℂ) / uFn k z) =
        (Real.log (del k / 2) : ℂ) + τ := by
      dsimp [τ]
      rw [show (del k : ℂ) / uFn k z = ((del k / 2 : ℝ) : ℂ) * ((2 : ℂ) / uFn k z) by
        push_cast; field_simp [hne],
        Complex.log_ofReal_mul hd2 h2ne]
    rw [hlog_eq]; congr 1; ring
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, mul_assoc, hsqrt]

private lemma inj_caseB (k : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ setW k) (h₂ : z₂ ∈ setW k) (hne : z₁ ≠ z₂) :
    riemannF z₁ ≠ riemannF z₂ := by
  obtain ⟨hr₁, hi₁, hz₁, hg₁⟩ := stripG_eq_riemannF k h₁
  obtain ⟨hr₂, hi₂, hz₂, hg₂⟩ := stripG_eq_riemannF k h₂
  set τ₁ := Complex.log ((2 : ℂ) / uFn k z₁)
  set τ₂ := Complex.log ((2 : ℂ) / uFn k z₂)
  have hτne : τ₁ ≠ τ₂ := fun h => hne (by rw [← hz₁, ← hz₂, h])
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 < ((1 - t) • τ₁ + t • τ₂).re ∧
        |((1 - t) • τ₁ + t • τ₂).im| ≤ Real.pi / 2 := fun t ht => by
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hre : ((1 - t) • τ₁ + t • τ₂).re = (1 - t) * τ₁.re + t * τ₂.re := by
      simp [Complex.real_smul]
    have him : ((1 - t) • τ₁ + t • τ₂).im = (1 - t) * τ₁.im + t * τ₂.im := by
      simp [Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hre]
      by_cases ht0 : t = 0
      · subst ht0; simpa using hr₁
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        calc (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2
            = (1 - t) * ((11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2) +
                t * ((11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2) := by ring
          _ < (1 - t) * τ₁.re + t * τ₂.re :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr₁.le hs)
                (mul_lt_mul_of_pos_left hr₂ htp)
    · rw [him, abs_le]; rw [abs_le] at hi₁ hi₂
      constructor <;> nlinarith [ht.1]
  have hcont : ContinuousOn (stripG k) (segment ℝ τ₁ τ₂) := by
    intro w hw
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    exact (stripG_hasDerivAt k (hseg b hb_mem).1
      (hseg b hb_mem).2).1.continuousAt.continuousWithinAt
  have hgne := pos_incr_of_re_deriv_pos hτne hcont
    (fun t ht => (stripG_hasDerivAt k (hseg t ⟨ht.1.le, ht.2.le⟩).1
      (hseg t ⟨ht.1.le, ht.2.le⟩).2).1)
    (fun t ht => (stripG_hasDerivAt k (hseg t ⟨ht.1.le, ht.2.le⟩).1
      (hseg t ⟨ht.1.le, ht.2.le⟩).2).2)
  intro heq; apply hgne; rw [hg₁, hg₂, heq]

private lemma inj_caseC (k : ℕ) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ setV k) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1) (hw₂ : z₂ ∉ setW k) :
    riemannF z₁ ≠ riemannF z₂ := by
  have hu₁ : z₁ ∈ setU k := setW_subset_setU k (setV_subset_setW k h₁)
  by_cases hc1 : ∃ j < k, z₂ ∈ setU j
  · rcases hc1 with ⟨j, hjk, hj₂⟩
    have hfar₁ : ∀ i < j, z₁ ∉ setU i := fun i hi hm =>
      disjoint_setU (show i ≠ k by omega) hm hu₁
    have hfar₂ : ∀ i < j, z₂ ∉ setU i := fun i hi hm =>
      disjoint_setU (Nat.ne_of_lt hi) hm hj₂
    have hlb := lower_bound_riemannF_sub j h₁.1 h₂ hfar₁ hfar₂
    have hsep := norm_zeta_sub_ge hjk
    have htri : ‖zeta j - zeta k‖ ≤ ‖z₁ - z₂‖ + ‖z₂ - zeta j‖ + ‖z₁ - zeta k‖ := by
      have ha := norm_add_le (zeta j - z₂) (z₂ - zeta k)
      have hb := norm_add_le (z₂ - z₁) (z₁ - zeta k)
      simp only [sub_add_sub_cancel] at ha hb
      rw [norm_sub_rev (zeta j) z₂] at ha; rw [norm_sub_rev z₂ z₁] at hb
      linarith
    have hk_le : (1 / 2 : ℝ) ^ (k + 6) ≤ (1 / 2 : ℝ) ^ (j + 7) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hdist : (1 / 2 : ℝ) ^ (j + 7) ≤ ‖z₁ - z₂‖ := by
      have hrew : (1 / 2 : ℝ) ^ (j + 5) =
          (1 / 2 : ℝ) ^ (j + 6) + 2 * (1 / 2 : ℝ) ^ (j + 7) := by
        rw [show j + 6 = (j + 5) + 1 by omega, show j + 7 = (j + 5) + 2 by omega,
          pow_succ, pow_add]; ring
      linarith [hj₂.2, hu₁.2]
    have hrad_small : 31 * rad j < (99 / 100 : ℝ) * (1 / 2 : ℝ) ^ (j + 7) := by
      have := rad_le_small_pow j
      rw [show j + 8 = (j + 7) + 1 by omega, pow_succ] at this
      linarith [rad_pos j]
    intro heq
    have : ‖riemannF z₁ - riemannF z₂‖ = 0 := by simp [heq]
    linarith
  · push Not at hc1
    have hfar₁ : ∀ i < k, z₁ ∉ setU i := fun i hi hm =>
      disjoint_setU (Nat.ne_of_lt hi) hm hu₁
    by_cases hc2 : 35 * rad k ≤ ‖z₁ - z₂‖
    · have hlb := lower_bound_riemannF_sub k h₁.1 h₂ hfar₁ hc1
      intro heq
      have : ‖riemannF z₁ - riemannF z₂‖ = 0 := by simp [heq]
      linarith [rad_pos k]
    · push Not at hc2
      have hfar₂_all : ∀ i : ℕ, i ≠ k → z₂ ∉ setU i := fun i hik hm => by
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · exact hc1 i hlt hm
        · have hsep := norm_zeta_sub_ge hgt
          have htri : ‖zeta k - zeta i‖ ≤ ‖z₁ - zeta k‖ + ‖z₁ - z₂‖ + ‖z₂ - zeta i‖ := by
            have ha := norm_add_le (zeta k - z₁) (z₁ - zeta i)
            have hb := norm_add_le (z₁ - z₂) (z₂ - zeta i)
            simp only [sub_add_sub_cancel] at ha hb
            rw [norm_sub_rev (zeta k) z₁] at ha; linarith
          have h1z : ‖z₁ - zeta k‖ ≤ 2 * Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ)) := by
            have := norm_z_sub_zeta_le_uFn k z₁
            have hd : del k ≤ Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith [idx_pos k])
            linarith [h₁.2]
          have h1r : Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ)) ≤ rad k :=
            Real.exp_le_exp.mpr (by linarith [idx_pos k])
          have hi_le : (1 / 2 : ℝ) ^ (i + 6) ≤ (1 / 2 : ℝ) ^ (k + 6) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hrad_s := rad_le_small_pow k
          have hrew : (1 / 2 : ℝ) ^ (k + 5) =
              (1 / 2 : ℝ) ^ (k + 6) + 4 * (1 / 2 : ℝ) ^ (k + 8) := by
            rw [show k + 6 = (k + 5) + 1 by omega, show k + 8 = (k + 5) + 3 by omega,
              pow_succ, pow_add]; ring
          linarith [hm.2, rad_pos k]
      have hfar₁_all : ∀ i : ℕ, i ≠ k → z₁ ∉ setU i := fun i hik hm =>
        disjoint_setU hik hm hu₁
      have hrem_diff : ‖(remF k z₁ - z₁) - (remF k z₂ - z₂)‖ ≤ (1 / 100 : ℝ) * rad k := by
        unfold remF
        simp only [add_sub_cancel_left]
        have hs1 : Summable (fun i : ℕ => if i = k then (0 : ℂ) else phi i z₁) :=
          Summable.of_norm_bounded (summable_rad.mul_left 13) fun i => by
            split_ifs <;> [simp [(rad_pos i).le]; exact norm_phi_le i h₁.1]
        have hs2 : Summable (fun i : ℕ => if i = k then (0 : ℂ) else phi i z₂) :=
          Summable.of_norm_bounded (summable_rad.mul_left 13) fun i => by
            split_ifs <;> [simp [(rad_pos i).le]; exact norm_phi_le i h₂]
        rw [← Summable.tsum_sub hs1 hs2]
        have hbd : ∀ i : ℕ,
            ‖(if i = k then (0 : ℂ) else phi i z₁) -
              (if i = k then (0 : ℂ) else phi i z₂)‖ ≤
              (2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ := fun i => by
          by_cases h : i = k
          · simp only [if_pos h, sub_self, norm_zero]; positivity
          · simp only [if_neg h]
            exact lipschitz_phi_outside_setU i h₁.1 h₂ (hfar₁_all i h) (hfar₂_all i h)
        have hsm := (hs1.sub hs2).norm
        calc ‖∑' i : ℕ, ((if i = k then (0 : ℂ) else phi i z₁) -
              (if i = k then (0 : ℂ) else phi i z₂))‖
            ≤ ∑' i : ℕ, ‖(if i = k then (0 : ℂ) else phi i z₁) -
                (if i = k then (0 : ℂ) else phi i z₂)‖ := norm_tsum_le_tsum_norm hsm
          _ ≤ ∑' i : ℕ, (2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ :=
              hsm.tsum_le_tsum hbd (summable_far_lip.mul_right _)
          _ = (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z₁ - z₂‖ := tsum_mul_right
          _ ≤ (1 / 10000 : ℝ) * (35 * rad k) :=
              mul_le_mul tsum_far_lip_le hc2.le (norm_nonneg _) (by norm_num)
          _ ≤ (1 / 100 : ℝ) * rad k := by linarith [rad_pos k]
      have hphi1 : (5 / 2 : ℝ) * rad k + wid k * Real.log 2 ≤
          (star (zeta k) * phi k z₁).re := by
        unfold phi
        rw [← mul_assoc, star_zeta_mul_zeta, one_mul, add_re,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.log_re, norm_div, Complex.norm_ofNat]
        have hre1 := re_uFn_pos k h₁.1
        have hup1 : 0 < ‖uFn k z₁‖ := lt_of_lt_of_le (del_pos k) (norm_uFn_ge k h₁.1)
        have hlg : (5 / 2 : ℝ) * (idx k : ℝ) + Real.log 2 ≤ Real.log (2 / ‖uFn k z₁‖) := by
          have := Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left zero_le_two hup1 h₁.2.le)
          rwa [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp,
            show Real.log 2 - -(5 / 2 : ℝ) * (idx k : ℝ) =
              (5 / 2 : ℝ) * (idx k : ℝ) + Real.log 2 by ring] at this
        have hbulb : 0 ≤ (((del k : ℂ) / uFn k z₁) ^ ((1 / 2 : ℂ))).re :=
          re_half_cpow_nonneg (re_pos_div_pos (del_pos k) hre1)
        have hwm : wid k * ((5 / 2 : ℝ) * (idx k : ℝ) + Real.log 2) =
            (5 / 2 : ℝ) * rad k + wid k * Real.log 2 := by
          unfold wid; field_simp [(idx_pos k).ne']
        have := mul_le_mul_of_nonneg_left hlg (wid_pos k).le
        have := mul_nonneg (show 0 ≤ rad k / 4 by positivity) hbulb
        linarith
      have hphi2 : (star (zeta k) * phi k z₂).re ≤
          (11 / 5 : ℝ) * rad k + wid k * Real.log 2 + (1 / 100 : ℝ) * rad k := by
        have hu2 : Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) ≤ ‖uFn k z₂‖ :=
          not_lt.mp fun h => hw₂ ⟨h₂, h⟩
        unfold phi
        rw [← mul_assoc, star_zeta_mul_zeta, one_mul, add_re,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.log_re, norm_div, Complex.norm_ofNat]
        have hlg : Real.log (2 / ‖uFn k z₂‖) ≤
            (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 := by
          have hu2p : 0 < ‖uFn k z₂‖ := lt_of_lt_of_le (Real.exp_pos _) hu2
          have := Real.log_le_log (div_pos two_pos hu2p)
            (div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hu2)
          rwa [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp,
            show Real.log 2 - -(11 / 5 : ℝ) * (idx k : ℝ) =
              (11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2 by ring] at this
        have hbulb : (((del k : ℂ) / uFn k z₂) ^ ((1 / 2 : ℂ))).re ≤ (1 / 25 : ℝ) := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) (re_uFn_pos k h₂)),
            norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]
          have hq : del k / ‖uFn k z₂‖ ≤ Real.exp (-20) := by
            calc del k / ‖uFn k z₂‖
                ≤ del k / Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) :=
                  div_le_div_of_nonneg_left (del_pos k).le (Real.exp_pos _) hu2
              _ = Real.exp (-(49 / 5 : ℝ) * (idx k : ℝ)) := by
                  unfold del; rw [← Real.exp_sub]; congr 1; ring
              _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by linarith [idx_ge k])
          exact (Real.sqrt_le_sqrt (hq.trans exp_neg_twenty_le)).trans
            (by rw [Real.sqrt_le_iff]; norm_num)
        have hwm : wid k * ((11 / 5 : ℝ) * (idx k : ℝ) + Real.log 2) =
            (11 / 5 : ℝ) * rad k + wid k * Real.log 2 := by
          unfold wid; field_simp [(idx_pos k).ne']
        have := mul_le_mul_of_nonneg_left hlg (wid_pos k).le
        have := mul_le_mul_of_nonneg_left hbulb (show 0 ≤ rad k / 4 by positivity)
        linarith
      have hz_diff : -((1 / 100 : ℝ) * rad k) ≤ (star (zeta k) * (z₁ - z₂)).re := by
        rw [mul_sub, sub_re]
        have hz2_re : (star (zeta k) * z₂).re ≤ 1 :=
          (Complex.re_le_norm _).trans
            (by rw [norm_mul, norm_star_zeta, one_mul]; exact mem_closedBall_zero_iff.mp h₂)
        have hz1_re : 1 - (1 / 100 : ℝ) * rad k ≤ (star (zeta k) * z₁).re := by
          have : (uFn k z₁).re ≤ Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ)) :=
            (Complex.re_le_norm _).trans h₁.2.le
          rw [uFn_re] at this
          have hexp : Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ)) ≤ (1 / 100 : ℝ) * rad k := by
            unfold rad
            rw [show -(5 / 2 : ℝ) * (idx k : ℝ) =
              -(1 / 2 : ℝ) * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring, Real.exp_add]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact (Real.exp_le_exp.mpr (by linarith [idx_ge k])).trans
              (exp_neg_ten_le.trans (by norm_num))
          linarith [del_pos k]
        linarith
      have hrem_re : -((1 / 100 : ℝ) * rad k) ≤
          (star (zeta k) * ((remF k z₁ - z₁) - (remF k z₂ - z₂))).re := by
        have ha := Complex.abs_re_le_norm
          (star (zeta k) * ((remF k z₁ - z₁) - (remF k z₂ - z₂)))
        rw [norm_mul, norm_star_zeta, one_mul] at ha
        linarith [neg_abs_le (star (zeta k) * ((remF k z₁ - z₁) - (remF k z₂ - z₂))).re,
          hrem_diff]
      intro heq
      have htot : (star (zeta k) * (riemannF z₁ - riemannF z₂)).re = 0 := by simp [heq]
      rw [riemannF_eq_phi_add_remF k h₁.1, riemannF_eq_phi_add_remF k h₂,
        show phi k z₁ + remF k z₁ - (phi k z₂ + remF k z₂) =
          phi k z₁ - phi k z₂ + (z₁ - z₂) + ((remF k z₁ - z₁) - (remF k z₂ - z₂)) by ring,
        mul_add, mul_add, mul_sub, add_re, add_re, sub_re] at htot
      linarith [rad_pos k]

private lemma injOn_riemannF : InjOn riemannF (closedBall (0 : ℂ) 1) := by
  intro z₁ h₁ z₂ h₂ heq
  by_contra hne
  by_cases hv₁ : ∃ k : ℕ, z₁ ∈ setV k
  · rcases hv₁ with ⟨k, hk₁⟩
    by_cases hw₂ : z₂ ∈ setW k
    · exact inj_caseB k (setV_subset_setW k hk₁) hw₂ hne heq
    · exact inj_caseC k hk₁ h₂ hw₂ heq
  · by_cases hv₂ : ∃ k : ℕ, z₂ ∈ setV k
    · rcases hv₂ with ⟨k, hk₂⟩
      by_cases hw₁ : z₁ ∈ setW k
      · exact inj_caseB k hw₁ (setV_subset_setW k hk₂) hne heq
      · exact inj_caseC k hk₂ h₁ hw₁ heq.symm
    · push Not at hv₁ hv₂
      exact inj_caseA h₁ h₂ hv₁ hv₂ hne heq

private lemma deriv_riemannF_ne_zero {z : ℂ} (hz : z ∈ OMA.S_mo_337084.unitDisk) :
    deriv riemannF z ≠ 0 := by
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  by_cases hv : ∃ k : ℕ, z ∈ setV k
  · rcases hv with ⟨k, hzk⟩
    have hzw : z ∈ setW k := setV_subset_setW k hzk
    obtain ⟨hτre, hτim, hzt, _⟩ := stripG_eq_riemannF k hzw
    set τ₀ := Complex.log ((2 : ℂ) / uFn k z)
    obtain ⟨hdG, hreG⟩ := stripG_hasDerivAt k hτre hτim
    have hdz : HasDerivAt (zOfTau k) (zeta k * ((2 : ℂ) * Complex.exp (-τ₀))) τ₀ := by
      unfold zOfTau
      have h1 := ((hasDerivAt_id τ₀).neg.cexp).const_mul (2 : ℂ)
      exact (((hasDerivAt_const τ₀ ((1 + del k : ℝ) : ℂ)).sub h1).const_mul
        (zeta k)).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    have hopen : ∀ᶠ τ in 𝓝 τ₀, zOfTau k τ ∈ OMA.S_mo_337084.unitDisk ∧
        zOfTau k τ ∈ setW k := by
      have hc : Continuous (zOfTau k) := by unfold zOfTau; fun_prop
      have h1 : ∀ᶠ τ in 𝓝 τ₀, zOfTau k τ ∈ OMA.S_mo_337084.unitDisk :=
        hc.continuousAt.preimage_mem_nhds (by rw [hzt]; exact isOpen_ball.mem_nhds hz)
      have h2 : ∀ᶠ τ in 𝓝 τ₀, ‖uFn k (zOfTau k τ)‖ <
          Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) := by
        have hcu : Continuous (fun τ => ‖uFn k (zOfTau k τ)‖) := by
          unfold uFn zOfTau; fun_prop
        exact hcu.continuousAt.preimage_mem_nhds (by rw [hzt]; exact Iio_mem_nhds hzw.2)
      filter_upwards [h1, h2] with τ ha hb
      exact ⟨ha, ⟨ball_subset_closedBall ha, hb⟩⟩
    have him_nhds : ∀ᶠ τ : ℂ in 𝓝 τ₀, |τ.im| < Real.pi := by
      have hc : Continuous (fun τ : ℂ => |τ.im|) := continuous_abs.comp Complex.continuous_im
      exact hc.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (lt_of_le_of_lt hτim (by linarith [Real.pi_pos])))
    have hev : stripG k =ᶠ[𝓝 τ₀] fun τ => star (zeta k) * riemannF (zOfTau k τ) := by
      filter_upwards [hopen, him_nhds] with τ ⟨_, hw⟩ him
      obtain ⟨_, _, _, hgg⟩ := stripG_eq_riemannF k hw
      have hu : (2 : ℂ) / uFn k (zOfTau k τ) = Complex.exp τ := by
        unfold uFn zOfTau
        rw [← mul_assoc, star_zeta_mul_zeta, one_mul,
          show ((1 + del k : ℝ) : ℂ) - (((1 + del k : ℝ) : ℂ) - 2 * Complex.exp (-τ)) =
            2 * Complex.exp (-τ) by ring,
          div_mul_eq_div_div, div_self two_ne_zero, one_div, Complex.exp_neg, inv_inv]
      have hlog : Complex.log ((2 : ℂ) / uFn k (zOfTau k τ)) = τ := by
        rw [hu]; rw [abs_lt] at him
        exact Complex.log_exp him.1 him.2.le
      simpa only [hlog] using hgg
    have hfd : HasDerivAt riemannF (deriv riemannF z) (zOfTau k τ₀) := by
      rw [hzt]; exact (hasDerivAt_riemannF hz).deriv ▸ hasDerivAt_riemannF hz
    have hcomp := (hfd.comp τ₀ hdz).const_mul (star (zeta k))
    have heq_d : dstripG k τ₀ =
        star (zeta k) * (deriv riemannF z * (zeta k * ((2 : ℂ) * Complex.exp (-τ₀)))) :=
      (hdG.congr_of_eventuallyEq hev.symm).unique hcomp
    intro h0; rw [h0] at heq_d; simp at heq_d; rw [heq_d] at hreG; simp at hreG
  · push Not at hv
    have hre : ∀ k : ℕ, (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) ≤ (uFn k z).re := fun k => by
      set η : ℝ := Real.exp (-(5 / 2 : ℝ) * (idx k : ℝ))
      have hη1 : η ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr
          (by linarith [idx_ge k] : -(5 / 2 : ℝ) * (idx k : ℝ) ≤ -1)).trans exp_neg_one_le
      have hu : η ≤ ‖uFn k z‖ := not_lt.mp fun h => hv k ⟨hz1, h⟩
      have hsq : η ^ 2 / 4 = (1 / 4 : ℝ) * Real.exp (-5 * (idx k : ℝ)) := by
        dsimp [η]; rw [sq, ← Real.exp_add]; ring_nf
      exact hsq ▸ re_uFn_ge_of_norm_ge k hz1 (Real.exp_pos _) hη1 hu
    have hpos := re_deriv_pos_outside_V hz hre
    rw [(hasDerivAt_riemannF hz).deriv]
    intro h0; rw [h0, zero_re] at hpos; norm_num at hpos

/-! ## Section 4: Quantitative open-ball lemma and Jordan Hölder domain structure -/

private lemma ball_subset_image_of_deriv_approx {f f' : ℂ → ℂ} {z₀ A : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hA : A ≠ 0) (hcont : ContinuousOn f (closedBall z₀ ρ))
    (hderiv : ∀ z ∈ ball z₀ ρ, HasDerivAt f (f' z) z)
    (happrox : ∀ z ∈ ball z₀ ρ, ‖f' z - A‖ ≤ ‖A‖ / 2) :
    ball (f z₀) (‖A‖ * ρ / 2) ⊆ f '' closedBall z₀ ρ := by
  have hAp : 0 < ‖A‖ := norm_pos_iff.mpr hA
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  let T : ℂ → ℂ := fun z => z + A⁻¹ * (y - f z)
  have hTd : ∀ z ∈ ball z₀ ρ, HasDerivAt T (1 - A⁻¹ * f' z) z := fun z hz => by
    have := (hasDerivAt_id z).add (((hasDerivAt_const z y).sub (hderiv z hz)).const_mul A⁻¹)
    exact this.congr_deriv (by ring)
  have hTbd : ∀ z ∈ ball z₀ ρ, ‖1 - A⁻¹ * f' z‖ ≤ (1 / 2 : ℝ) := fun z hz => by
    have hrew : (1 : ℂ) - A⁻¹ * f' z = -A⁻¹ * (f' z - A) := by
      rw [neg_mul, mul_sub, inv_mul_cancel₀ hA, neg_sub]
    rw [hrew, norm_mul, norm_neg, norm_inv]
    calc ‖A‖⁻¹ * ‖f' z - A‖ ≤ ‖A‖⁻¹ * (‖A‖ / 2) :=
          mul_le_mul_of_nonneg_left (happrox z hz) (by positivity)
      _ = 1 / 2 := by field_simp [hAp.ne']
  have hTc : ContinuousOn T (closedBall z₀ ρ) :=
    continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub hcont))
  have hlip_ball : ∀ u ∈ ball z₀ ρ, ∀ v ∈ ball z₀ ρ, ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ :=
    fun u hu v hv => (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hTd w hw).hasDerivWithinAt) hTbd hv hu
  have hlip : ∀ u ∈ closedBall z₀ ρ, ∀ v ∈ closedBall z₀ ρ,
      ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := fun u hu v hv => by
    let uSeq : ℕ → ℂ := fun n => z₀ + (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • (u - z₀)
    let vSeq : ℕ → ℂ := fun n => z₀ + (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • (v - z₀)
    have hrat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hz
      rw [sub_zero] at h1
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]
      have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, one_sub_div hn]; push_cast; ring
    have hmem : ∀ w ∈ closedBall z₀ ρ, ∀ n : ℕ,
        z₀ + (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • (w - z₀) ∈ ball z₀ ρ :=
      fun w hw n => by
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hlt1 : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 :=
          (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self (n + 1))
        rw [abs_of_pos (by positivity)]
        calc ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * ‖w - z₀‖
            ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * ρ :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ < 1 * ρ := mul_lt_mul_of_pos_right hlt1 hρ
          _ = ρ := one_mul ρ
    have htu : Tendsto uSeq atTop (𝓝 u) := by
      simpa [uSeq] using tendsto_const_nhds (x := z₀).add (hrat.smul_const (u - z₀))
    have htv : Tendsto vSeq atTop (𝓝 v) := by
      simpa [vSeq] using tendsto_const_nhds (x := z₀).add (hrat.smul_const (v - z₀))
    have htTu : Tendsto (T ∘ uSeq) atTop (𝓝 (T u)) :=
      (hTc u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htu
        (Eventually.of_forall fun n => ball_subset_closedBall (hmem u hu n)))
    have htTv : Tendsto (T ∘ vSeq) atTop (𝓝 (T v)) :=
      (hTc v hv).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htv
        (Eventually.of_forall fun n => ball_subset_closedBall (hmem v hv n)))
    exact le_of_tendsto_of_tendsto (htTu.sub htTv).norm
      ((htu.sub htv).norm.const_mul (1 / 2 : ℝ))
      (Eventually.of_forall fun n => hlip_ball _ (hmem u hu n) _ (hmem v hv n))
  have hmaps : MapsTo T (closedBall z₀ ρ) (closedBall z₀ ρ) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h0 : ‖T z₀ - z₀‖ < ρ / 2 := by
      dsimp [T]; rw [add_sub_cancel_left, norm_mul, norm_inv]
      calc ‖A‖⁻¹ * ‖y - f z₀‖ < ‖A‖⁻¹ * (‖A‖ * ρ / 2) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = ρ / 2 := by field_simp [hAp.ne']
    have h1 := hlip z (by rwa [mem_closedBall, dist_eq_norm]) z₀ (mem_closedBall_self hρ.le)
    have htri : ‖T z - z₀‖ ≤ ‖T z - T z₀‖ + ‖T z₀ - z₀‖ := by
      simpa using norm_add_le (T z - T z₀) (T z₀ - z₀)
    linarith
  let S := closedBall z₀ ρ
  have : Nonempty S := ⟨⟨z₀, mem_closedBall_self hρ.le⟩⟩
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let Ts : S → S := fun x => ⟨T x.1, hmaps x.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Ts := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    simpa [Ts, Subtype.dist_eq, dist_eq_norm,
      show ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) by norm_num] using hlip a.1 a.2 b.1 b.2
  let x : S := ContractingWith.fixedPoint Ts hcontr
  have hx : Ts x = x := hcontr.fixedPoint_isFixedPt
  refine ⟨x.1, x.2, ?_⟩
  have hval : T x.1 = x.1 := congrArg Subtype.val hx
  dsimp [T] at hval
  have hmul : A⁻¹ * (y - f x.1) = 0 := by linear_combination hval
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hA))).symm

private lemma isOpen_mushroomDomain : IsOpen mushroomDomain := by
  rw [Metric.isOpen_iff]
  intro y hy
  rcases hy with ⟨z₀, hz₀, rfl⟩
  have hopen : IsOpen OMA.S_mo_337084.unitDisk := isOpen_ball
  have hA : deriv riemannF z₀ ≠ 0 := deriv_riemannF_ne_zero hz₀
  have hAp : 0 < ‖deriv riemannF z₀‖ := norm_pos_iff.mpr hA
  have hcd : ContinuousAt (deriv riemannF) z₀ :=
    (differentiableOn_riemannF.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds hz₀)
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  obtain ⟨δ₂, hδ₂, hclose⟩ := Metric.continuousAt_iff.mp hcd (‖deriv riemannF z₀‖ / 2)
    (half_pos hAp)
  set ρ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hcb : closedBall z₀ ρ ⊆ OMA.S_mo_337084.unitDisk := fun z hz =>
    hsub (lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)))
  refine ⟨‖deriv riemannF z₀‖ * ρ / 2, by positivity, ?_⟩
  refine (ball_subset_image_of_deriv_approx hρ hA
    (continuousOn_riemannF.mono (hcb.trans ball_subset_closedBall))
    (fun z hz => ((differentiableOn_riemannF z
      (hcb (ball_subset_closedBall hz))).differentiableAt
      (hopen.mem_nhds (hcb (ball_subset_closedBall hz)))).hasDerivAt)
    (fun z hz => ?_)).trans (image_mono hcb)
  have hd : dist z z₀ < δ₂ :=
    lt_trans (mem_ball.mp hz) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
  simpa only [dist_eq_norm] using (hclose hd).le

private lemma closure_unitDisk_eq :
    closure OMA.S_mo_337084.unitDisk = closedBall (0 : ℂ) 1 :=
  closure_ball (0 : ℂ) one_ne_zero

private lemma closure_mushroomDomain :
    closure mushroomDomain = riemannF '' closedBall (0 : ℂ) 1 := by
  have hcomp : IsCompact (riemannF '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn continuousOn_riemannF
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed) ?_
  rw [← closure_unitDisk_eq]
  intro y ⟨z, hz, hzy⟩
  rw [← hzy, mem_closure_iff_seq_limit]
  obtain ⟨u, hu, htu⟩ := mem_closure_iff_seq_limit.mp hz
  exact ⟨riemannF ∘ u, fun n => mem_image_of_mem _ (hu n),
    (continuousOn_riemannF z (closure_unitDisk_eq ▸ hz)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htu
        (Eventually.of_forall fun n => ball_subset_closedBall (hu n)))⟩

private lemma frontier_mushroomDomain :
    frontier mushroomDomain = riemannF '' sphere (0 : ℂ) 1 := by
  rw [frontier, closure_mushroomDomain, isOpen_mushroomDomain.interior_eq]
  unfold mushroomDomain OMA.S_mo_337084.unitDisk
  ext y; constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    have hle := mem_closedBall_zero_iff.mp hz
    have hge : ¬ ‖z‖ < 1 := fun h => hnot ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    linarith
  · rintro ⟨z, hz, rfl⟩
    have hzc : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    refine ⟨⟨z, hzc, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    have heq : w = z := injOn_riemannF (ball_subset_closedBall hw) hzc hwz
    subst heq
    linarith [mem_ball_zero_iff.mp hw, mem_sphere_zero_iff_norm.mp hz]

private lemma homeomorph_closedDisk :
    ∃ e : (closedBall (0 : ℂ) 1 : Set ℂ) ≃ₜ (closure mushroomDomain : Set ℂ),
      ∀ x : (closedBall (0 : ℂ) 1 : Set ℂ), (e x : ℂ) = riemannF x.1 := by
  have hbij : BijOn riemannF (closedBall (0 : ℂ) 1) (closure mushroomDomain) := by
    rw [closure_mushroomDomain]
    exact ⟨mapsTo_image _ _, injOn_riemannF, surjOn_image _ _⟩
  let f₀ : (closedBall (0 : ℂ) 1 : Set ℂ) → (closure mushroomDomain : Set ℂ) :=
    fun x => ⟨riemannF x.1, hbij.mapsTo x.2⟩
  have hf_bij : Function.Bijective f₀ :=
    ⟨fun a b h => Subtype.ext (hbij.injOn a.2 b.2 (congrArg Subtype.val h)),
      fun y => let ⟨z, hz, hzy⟩ := hbij.surjOn y.2; ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
  have hf_cont : Continuous f₀ :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_riemannF).subtype_mk _
  have : CompactSpace (closedBall (0 : ℂ) 1 : Set ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let eq0 := Equiv.ofBijective f₀ hf_bij
  have hcl : IsClosedMap eq0 := hf_cont.isClosedMap
  have hinv : Continuous eq0.symm := continuous_iff_isClosed.mpr fun U hU => by
    have hpre : eq0.symm ⁻¹' U = eq0 '' U := by
      ext y; constructor
      · intro hy; exact ⟨eq0.symm y, hy, eq0.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]; exact hcl U hU
  exact ⟨{ toEquiv := eq0, continuous_toFun := hf_cont, continuous_invFun := hinv }, fun _ => rfl⟩

private lemma simplyConnected_mushroomDomain : SimplyConnectedSpace mushroomDomain := by
  obtain ⟨e, he⟩ := homeomorph_closedDisk
  let g : OMA.S_mo_337084.unitDisk → mushroomDomain :=
    fun x => ⟨riemannF x.1, ⟨x.1, x.2, rfl⟩⟩
  have hg_bij : Function.Bijective g :=
    ⟨fun a b h => Subtype.ext (injOn_riemannF (ball_subset_closedBall a.2)
        (ball_subset_closedBall b.2) (congrArg Subtype.val h)),
      fun y => let ⟨z, hz, hzy⟩ := y.2; ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
  let eqv := Equiv.ofBijective g hg_bij
  have hg_cont : Continuous eqv :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_riemannF.mono ball_subset_closedBall)).subtype_mk _
  have hginv_cont : Continuous eqv.symm := by
    let incD : mushroomDomain → (closure mushroomDomain : Set ℂ) :=
      fun y => ⟨y.1, subset_closure y.2⟩
    have hinc : Continuous incD := continuous_subtype_val.subtype_mk _
    have hval : Continuous (fun y : mushroomDomain => (eqv.symm y : ℂ)) := by
      have hfun : (fun y : mushroomDomain => (eqv.symm y : ℂ)) =
          fun y => (e.symm (incD y)).1 := by
        ext y
        have h1 : riemannF (eqv.symm y).1 = y.1 :=
          congrArg Subtype.val (eqv.apply_symm_apply y)
        have h2 : riemannF (e.symm (incD y)).1 = y.1 := by
          rw [← he (e.symm (incD y)), e.apply_symm_apply]
        exact injOn_riemannF (ball_subset_closedBall (eqv.symm y).2)
          (e.symm (incD y)).2 (h1.trans h2.symm)
      rw [hfun]; exact continuous_subtype_val.comp (e.symm.continuous.comp hinc)
    exact hval.subtype_mk _
  let hHomeo : OMA.S_mo_337084.unitDisk ≃ₜ mushroomDomain :=
    { toEquiv := eqv, continuous_toFun := hg_cont, continuous_invFun := hginv_cont }
  have : ContractibleSpace OMA.S_mo_337084.unitDisk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  exact hHomeo.symm.toHomotopyEquiv.simplyConnectedSpace

private lemma isJordanDomain_mushroomDomain :
    OMA.S_mo_337084.IsJordanDomain mushroomDomain := by
  refine ⟨isOpen_mushroomDomain, ?_, ?_, simplyConnected_mushroomDomain, ?_⟩
  · exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image
      riemannF (continuousOn_riemannF.mono ball_subset_closedBall)
  · exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      continuousOn_riemannF).isBounded.subset (image_mono ball_subset_closedBall)
  · let γ : (sphere (0 : ℂ) 1 : Set ℂ) → ℂ := fun x => riemannF x.1
    have hγc : Continuous γ :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_riemannF.mono sphere_subset_closedBall)
    have hγi : Function.Injective γ := fun a b h =>
      Subtype.ext (injOn_riemannF (sphere_subset_closedBall a.2)
        (sphere_subset_closedBall b.2) h)
    have : CompactSpace (sphere (0 : ℂ) 1 : Set ℂ) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
    refine ⟨γ, (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hγc hγi hγc.isClosedMap).isEmbedding, ?_⟩
    rw [frontier_mushroomDomain]; ext y; simp [γ]

private lemma isHolderDomain_mushroomDomain :
    OMA.S_mo_337084.IsHolderDomain mushroomDomain := by
  obtain ⟨C, hC⟩ := holderOnWith_riemannF
  refine ⟨riemannF, C, (1 / 10 : NNReal), by norm_num, ?_, hC.mono ball_subset_closedBall⟩
  refine ⟨differentiableOn_riemannF,
    ⟨mapsTo_image _ _, injOn_riemannF.mono ball_subset_closedBall, surjOn_image _ _⟩,
    closure_unitDisk_eq.symm ▸ continuousOn_riemannF, ?_⟩
  rw [closure_unitDisk_eq, closure_mushroomDomain]
  exact ⟨mapsTo_image _ _, injOn_riemannF, surjOn_image _ _⟩

/-! ## Section 5: Bulb ball, body ball, and radial intrinsic distance bounds -/

private noncomputable def zMid (k : ℕ) : ℂ :=
  zeta k * (((1 - Real.exp (-6 * (idx k : ℝ)) : ℝ) : ℂ))

private noncomputable def zCap (k : ℕ) : ℂ :=
  zeta k * (((1 - del k : ℝ) : ℂ))

private noncomputable def zBody (k : ℕ) : ℂ :=
  zeta k * (((1 - rad k / 2 : ℝ) : ℂ))

private noncomputable def basePt (k : ℕ) : ℂ :=
  remF k (zeta k)

private noncomputable def coordS (k : ℕ) (y : ℂ) : ℝ :=
  (star (zeta k) * (y - basePt k)).re

private noncomputable def coordT (k : ℕ) (y : ℂ) : ℝ :=
  (star (zeta k) * (y - basePt k)).im

private lemma zMid_mem (k : ℕ) : zMid k ∈ OMA.S_mo_337084.unitDisk := by
  simp only [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff, zMid, norm_mul, norm_zeta,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : Real.exp (-6 * (idx k : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [idx_pos k])
  rw [abs_of_pos (by linarith)]; linarith [Real.exp_pos (-6 * (idx k : ℝ))]

private lemma zCap_mem (k : ℕ) : zCap k ∈ OMA.S_mo_337084.unitDisk := by
  simp only [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff, zCap, norm_mul, norm_zeta,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by linarith [del_lt_one k])]; linarith [del_pos k]

private lemma zBody_mem (k : ℕ) : zBody k ∈ OMA.S_mo_337084.unitDisk := by
  simp only [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff, zBody, norm_mul, norm_zeta,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by linarith [rad_lt_one k])]; linarith [rad_pos k]

private lemma coordS_sub_le (k : ℕ) (y₁ y₂ : ℂ) :
    |coordS k y₁ - coordS k y₂| ≤ ‖y₁ - y₂‖ := by
  unfold coordS
  rw [← sub_re, ← mul_sub, show y₁ - basePt k - (y₂ - basePt k) = y₁ - y₂ by ring]
  exact (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul, norm_star_zeta, one_mul])

private lemma coordS_riemannF_eq (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    coordS k (riemannF z) =
      (star (zeta k) * phi k z).re + (star (zeta k) * (z - zeta k)).re +
        (star (zeta k) * ((remF k z - z) - (remF k (zeta k) - zeta k))).re := by
  unfold coordS basePt
  rw [riemannF_eq_phi_add_remF k hz,
    show phi k z + remF k z - remF k (zeta k) =
      phi k z + (z - zeta k) + ((remF k z - z) - (remF k (zeta k) - zeta k)) by ring,
    mul_add, mul_add, add_re, add_re]

private lemma coordT_riemannF_eq (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    coordT k (riemannF z) =
      (star (zeta k) * phi k z).im + (star (zeta k) * (z - zeta k)).im +
        (star (zeta k) * ((remF k z - z) - (remF k (zeta k) - zeta k))).im := by
  unfold coordT basePt
  rw [riemannF_eq_phi_add_remF k hz,
    show phi k z + remF k z - remF k (zeta k) =
      phi k z + (z - zeta k) + ((remF k z - z) - (remF k (zeta k) - zeta k)) by ring,
    mul_add, mul_add, add_im, add_im]

private lemma remF_err_near_zeta (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hd : ‖z - zeta k‖ ≤ 60 * rad k) :
    ‖(remF k z - z) - (remF k (zeta k) - zeta k)‖ ≤ (1 / 1000 : ℝ) * ‖z - zeta k‖ := by
  have hzk : zeta k ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (norm_zeta k).le
  have hfar_zk : ∀ i : ℕ, i ≠ k → zeta k ∉ setU i := fun i hik hm => by
    have := norm_zeta_sub_symm hik
    have hle : (1 / 2 : ℝ) ^ (i + 6) ≤ (1 / 2 : ℝ) ^ (min i k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hrew : (1 / 2 : ℝ) ^ (min i k + 5) = 2 * (1 / 2 : ℝ) ^ (min i k + 6) := by
      rw [show min i k + 6 = (min i k + 5) + 1 by omega, pow_succ]; ring
    have hm2 := hm.2; rw [norm_sub_rev] at hm2
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (min i k + 6) by positivity]
  have hfar_z : ∀ i : ℕ, i ≠ k → z ∉ setU i := fun i hik hm => by
    have hsep := norm_zeta_sub_symm hik
    have htri : ‖zeta i - zeta k‖ ≤ ‖z - zeta i‖ + ‖z - zeta k‖ := by
      simpa [norm_sub_rev] using norm_add_le (zeta i - z) (z - zeta k)
    have hrad := rad_le_small_pow k
    have hi_le : (1 / 2 : ℝ) ^ (i + 6) ≤ (1 / 2 : ℝ) ^ (min i k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hk_le : (1 / 2 : ℝ) ^ (k + 8) ≤ (1 / 2 : ℝ) ^ (min i k + 8) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hrew : (1 / 2 : ℝ) ^ (min i k + 5) =
        (1 / 2 : ℝ) ^ (min i k + 6) + 4 * (1 / 2 : ℝ) ^ (min i k + 8) := by
      rw [show min i k + 6 = (min i k + 5) + 1 by omega,
        show min i k + 8 = (min i k + 5) + 3 by omega, pow_succ, pow_add]; ring
    linarith [hm.2, rad_pos k]
  unfold remF; simp only [add_sub_cancel_left]
  have hs1 : Summable (fun i : ℕ => if i = k then (0 : ℂ) else phi i z) :=
    Summable.of_norm_bounded (summable_rad.mul_left 13) fun i => by
      split_ifs <;> [simp [(rad_pos i).le]; exact norm_phi_le i hz]
  have hs2 : Summable (fun i : ℕ => if i = k then (0 : ℂ) else phi i (zeta k)) :=
    Summable.of_norm_bounded (summable_rad.mul_left 13) fun i => by
      split_ifs <;> [simp [(rad_pos i).le]; exact norm_phi_le i hzk]
  rw [← Summable.tsum_sub hs1 hs2]
  have hsm := (hs1.sub hs2).norm
  calc ‖∑' i : ℕ, ((if i = k then (0 : ℂ) else phi i z) -
        (if i = k then (0 : ℂ) else phi i (zeta k)))‖
      ≤ ∑' i : ℕ, ‖(if i = k then (0 : ℂ) else phi i z) -
          (if i = k then (0 : ℂ) else phi i (zeta k))‖ := norm_tsum_le_tsum_norm hsm
    _ ≤ ∑' i : ℕ, (2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z - zeta k‖ :=
        hsm.tsum_le_tsum (fun i => by
          by_cases h : i = k
          · simp only [if_pos h, sub_self, norm_zero]; positivity
          · simp only [if_neg h]
            exact lipschitz_phi_outside_setU i hz hzk (hfar_z i h) (hfar_zk i h))
          (summable_far_lip.mul_right _)
    _ = (∑' i : ℕ, 2 * wid i * (4 : ℝ) ^ (i + 7)) * ‖z - zeta k‖ := tsum_mul_right
    _ ≤ (1 / 1000 : ℝ) * ‖z - zeta k‖ :=
        mul_le_mul_of_nonneg_right (tsum_far_lip_le.trans (by norm_num)) (norm_nonneg _)

private lemma uFn_radial (k : ℕ) (s : ℝ) :
    uFn k (zeta k * (s : ℂ)) = ((1 + del k - s : ℝ) : ℂ) := by
  unfold uFn
  rw [← mul_assoc, star_zeta_mul_zeta, one_mul]; push_cast; ring

private lemma capBall_subset (k : ℕ) :
    ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k) ⊆ mushroomDomain ∧
      ∀ y ∈ ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k), 11 * rad k ≤ coordS k y := by
  set ρ : ℝ := del k / 5
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hcb : closedBall (zCap k) ρ ⊆ OMA.S_mo_337084.unitDisk := fun z hz => by
    rw [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖zCap k‖ + ‖z - zCap k‖ := by
      simpa using norm_add_le (zCap k) (z - zCap k)
    have h2 : ‖zCap k‖ = 1 - del k := by
      unfold zCap; rw [norm_mul, norm_zeta, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [del_lt_one k])]
    dsimp only [ρ] at hz; linarith [del_pos k]
  have hzball : ∀ z ∈ closedBall (zCap k) ρ,
      z ∈ ball (zeta k) (2 * Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ))) := fun z hz => by
    rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz
    have htri : ‖z - zeta k‖ ≤ ‖z - zCap k‖ + ‖zCap k - zeta k‖ := by
      simpa using norm_add_le (z - zCap k) (zCap k - zeta k)
    have hcap : ‖zCap k - zeta k‖ = del k := by
      unfold zCap
      rw [show zeta k * ((1 - del k : ℝ) : ℂ) - zeta k = zeta k * (-(del k : ℂ)) by
        push_cast; ring, norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (del_pos k)]
    have hd : del k < Real.exp (-(11 / 5 : ℝ) * (idx k : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith [idx_pos k])
    dsimp only [ρ] at hz; linarith [del_pos k]
  set A : ℂ := dphi k (zCap k) + dremF k (zCap k)
  have hu_cap : uFn k (zCap k) = ((2 * del k : ℝ) : ℂ) := by
    unfold zCap; rw [uFn_radial]; congr 1; ring
  have hdphi_cap : (44 / 1000 : ℝ) * (rad k / del k) ≤ ‖dphi k (zCap k)‖ := by
    unfold dphi
    rw [hu_cap, show (del k : ℂ) / ((2 * del k : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
      have hd0 : (del k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (del_pos k).ne'
      push_cast; field_simp [hd0],
]
    have hcp : (((1 / 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ))) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
    have hval : (wid k : ℂ) / ((2 * del k : ℝ) : ℂ) +
        ((rad k / 8 : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) /
          ((2 * del k : ℝ) : ℂ) =
        ((wid k / (2 * del k) +
          (rad k / 8) * Real.sqrt (1 / 2) / (2 * del k) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcp, hval,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq : (44 / 1000 : ℝ) ≤ Real.sqrt (1 / 2) / 16 := by
      rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hnn : 0 ≤ wid k / (2 * del k) := by positivity
    have hrew : rad k / 8 * Real.sqrt (1 / 2) / (2 * del k) =
        (Real.sqrt (1 / 2) / 16) * (rad k / del k) := by ring
    rw [hrew]
    linarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ rad k / del k by positivity)]
  have hrd_big : (20000 : ℝ) ≤ rad k / del k := by
    unfold rad del; rw [← Real.exp_sub, show -2 * (idx k : ℝ) - -12 * (idx k : ℝ) =
      10 * (idx k : ℝ) by ring]
    have h1 : Real.exp 20 ≤ Real.exp (10 * (idx k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [idx_ge k])
    have h2 : (20000 : ℝ) ≤ Real.exp 20 := by
      rw [← inv_inv (Real.exp 20), ← Real.exp_neg]
      have := inv_anti₀ (Real.exp_pos (-20)) exp_neg_twenty_le
      linarith
    exact h2.trans h1
  have hA_ge : (43 / 1000 : ℝ) * (rad k / del k) ≤ ‖A‖ := by
    have hrem : ‖dremF k (zCap k)‖ ≤ 2 :=
      norm_dremF_le_two k (hzball _ (mem_closedBall_self hρ.le))
    have htri : ‖dphi k (zCap k)‖ ≤ ‖A‖ + ‖dremF k (zCap k)‖ := by
      dsimp [A]; simpa using norm_add_le (dphi k (zCap k) + dremF k (zCap k)) (-dremF k (zCap k))
    linarith
  have hA_ne : A ≠ 0 := fun h => by
    rw [h, norm_zero] at hA_ge; linarith [show 0 < rad k / del k by positivity]
  have hd2phi : ∀ w ∈ ball (zCap k) ρ,
      HasDerivAt (dphi k)
        ((wid k : ℂ) * star (zeta k) / uFn k w ^ 2 +
          ((3 * rad k / 16 : ℝ) : ℂ) * (((del k : ℂ) / uFn k w) ^ ((1 / 2 : ℂ))) *
            star (zeta k) / uFn k w ^ 2) w ∧
        ‖(wid k : ℂ) * star (zeta k) / uFn k w ^ 2 +
          ((3 * rad k / 16 : ℝ) : ℂ) * (((del k : ℂ) / uFn k w) ^ ((1 / 2 : ℂ))) *
            star (zeta k) / uFn k w ^ 2‖ ≤
          (8 / 100 : ℝ) * (rad k / del k ^ 2) := fun w hw => by
    have hwc : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hcb (ball_subset_closedBall hw))
    have hre := re_uFn_pos k hwc
    have hne : uFn k w ≠ 0 := fun h => by simp [h] at hre
    have hu_ge : (9 / 5 : ℝ) * del k ≤ ‖uFn k w‖ := by
      have hdiff : ‖uFn k w - uFn k (zCap k)‖ < del k / 5 := by
        unfold uFn
        rw [show ((1 + del k : ℝ) : ℂ) - star (zeta k) * w -
          (((1 + del k : ℝ) : ℂ) - star (zeta k) * zCap k) =
          -(star (zeta k) * (w - zCap k)) by ring,
          norm_neg, norm_mul, norm_star_zeta, one_mul]
        simpa only [mem_ball, dist_eq_norm, ρ] using hw
      have htri : ‖uFn k (zCap k)‖ ≤ ‖uFn k w‖ + ‖uFn k w - uFn k (zCap k)‖ := by
        simpa [norm_sub_rev] using norm_add_le (uFn k w) (uFn k (zCap k) - uFn k w)
      have hnorm_cap : ‖uFn k (zCap k)‖ = 2 * del k := by
        rw [hu_cap, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos two_pos (del_pos k))]
      rw [hnorm_cap] at htri; linarith
    have hdu := hasDerivAt_uFn k w
    have hd1 : HasDerivAt (fun x => (wid k : ℂ) / uFn k x)
        ((wid k : ℂ) * star (zeta k) / uFn k w ^ 2) w :=
      ((hasDerivAt_const w (wid k : ℂ)).div hdu hne).congr_deriv (by ring)
    have hdd : HasDerivAt (fun x => (del k : ℂ) / uFn k x)
        ((del k : ℂ) * star (zeta k) / uFn k w ^ 2) w :=
      ((hasDerivAt_const w (del k : ℂ)).div hdu hne).congr_deriv (by ring)
    have hdel0 : (del k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (del_pos k).ne'
    have hq0 : (del k : ℂ) / uFn k w ≠ 0 := div_ne_zero hdel0 hne
    have hpow : HasDerivAt (fun x => ((del k : ℂ) / uFn k x) ^ ((1 / 2 : ℂ)))
        ((1 / 2 : ℂ) * (((del k : ℂ) / uFn k w) ^ ((1 / 2 : ℂ))) *
          star (zeta k) / uFn k w) w := by
      refine (hdd.cpow_const (pos_div_slitPlane (del_pos k) hre)).congr_deriv ?_
      rw [Complex.cpow_sub _ _ hq0, Complex.cpow_one]
      field_simp [hne, hdel0]
    have hd2 : HasDerivAt
        (fun x => ((rad k / 8 : ℝ) : ℂ) * (((del k : ℂ) / uFn k x) ^ ((1 / 2 : ℂ))) / uFn k x)
        (((3 * rad k / 16 : ℝ) : ℂ) * (((del k : ℂ) / uFn k w) ^ ((1 / 2 : ℂ))) *
          star (zeta k) / uFn k w ^ 2) w := by
      refine ((hpow.const_mul ((rad k / 8 : ℝ) : ℂ)).div hdu hne).congr_deriv ?_
      push_cast; field_simp [hne]; ring
    refine ⟨hd1.add hd2, ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_star_zeta, mul_one, mul_one,
      norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (wid_pos k), abs_of_pos (by positivity),
      norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) hre),
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]
    have hsq1 : Real.sqrt (del k / ‖uFn k w‖) ≤ (4 / 5 : ℝ) := by
      have : del k / ‖uFn k w‖ ≤ (5 / 9 : ℝ) := by
        calc del k / ‖uFn k w‖ ≤ del k / ((9 / 5 : ℝ) * del k) :=
              div_le_div_of_nonneg_left (del_pos k).le (by positivity) hu_ge
          _ = 5 / 9 := by field_simp [(del_pos k).ne']
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_le_iff]; norm_num)
    have hu2 : ((9 / 5 : ℝ) ^ 2) * del k ^ 2 ≤ ‖uFn k w‖ ^ 2 := by
      calc ((9 / 5 : ℝ) ^ 2) * del k ^ 2 = ((9 / 5 : ℝ) * del k) ^ 2 := by ring
        _ ≤ ‖uFn k w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
    have ht1 : wid k / ‖uFn k w‖ ^ 2 ≤ (2 / 100 : ℝ) * (rad k / del k ^ 2) := by
      calc wid k / ‖uFn k w‖ ^ 2
          ≤ (rad k / 20) / (((9 / 5 : ℝ) ^ 2) * del k ^ 2) :=
            div_le_div₀ (by positivity) (wid_le_rad_div_20 k) (by positivity) hu2
        _ = (25 / 1620 : ℝ) * (rad k / del k ^ 2) := by ring
        _ ≤ (2 / 100 : ℝ) * (rad k / del k ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have ht2 : 3 * rad k / 16 * Real.sqrt (del k / ‖uFn k w‖) / ‖uFn k w‖ ^ 2 ≤
        (6 / 100 : ℝ) * (rad k / del k ^ 2) := by
      calc 3 * rad k / 16 * Real.sqrt (del k / ‖uFn k w‖) / ‖uFn k w‖ ^ 2
          ≤ (3 * rad k / 16 * (4 / 5 : ℝ)) / (((9 / 5 : ℝ) ^ 2) * del k ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsq1 (by positivity)) (by positivity) hu2
        _ = (25 / 540 : ℝ) * (rad k / del k ^ 2) := by ring
        _ ≤ (6 / 100 : ℝ) * (rad k / del k ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hsub_img : ball (riemannF (zCap k)) (‖A‖ * ρ / 2) ⊆
      riemannF '' closedBall (zCap k) ρ := by
    refine ball_subset_image_of_deriv_approx hρ hA_ne
      (continuousOn_riemannF.mono (hcb.trans ball_subset_closedBall))
      (fun z hz => by
        have hzc := ball_subset_closedBall (hcb (ball_subset_closedBall hz))
        have hhd := (hasDerivAt_phi k (re_uFn_pos k hzc)).add
          (hasDerivAt_remF k (hzball z (ball_subset_closedBall hz)))
        refine hhd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (hcb (ball_subset_closedBall hz))] with w hw
        exact riemannF_eq_phi_add_remF k (ball_subset_closedBall hw))
      (fun z hz => ?_)
    dsimp [A]
    rw [show dphi k z + dremF k z - (dphi k (zCap k) + dremF k (zCap k)) =
      (dphi k z - dphi k (zCap k)) + (dremF k z - dremF k (zCap k)) by ring]
    have hp_diff : ‖dphi k z - dphi k (zCap k)‖ ≤ (16 / 1000 : ℝ) * (rad k / del k) := by
      have hmvt := (convex_ball (zCap k) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hd2phi w hw).1.hasDerivWithinAt)
        (fun w hw => (hd2phi w hw).2) (mem_ball_self hρ) hz
      have hdist : ‖z - zCap k‖ ≤ del k / 5 := by
        simpa only [mem_ball, dist_eq_norm, ρ] using (mem_ball.mp hz).le
      calc ‖dphi k z - dphi k (zCap k)‖
          ≤ (8 / 100 : ℝ) * (rad k / del k ^ 2) * (del k / 5) :=
            hmvt.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (16 / 1000 : ℝ) * (rad k / del k) := by
            have hd0 : del k ≠ 0 := (del_pos k).ne'
            field_simp [hd0]; ring
    have hr_diff : ‖dremF k z - dremF k (zCap k)‖ ≤ 4 :=
      (norm_sub_le _ _).trans (by
        linarith [norm_dremF_le_two k (hzball z (ball_subset_closedBall hz)),
          norm_dremF_le_two k (hzball (zCap k) (mem_closedBall_self hρ.le))])
    exact (norm_add_le _ _).trans (by linarith)
  have hrad_cmp : (4 / 1000 : ℝ) * rad k ≤ ‖A‖ * ρ / 2 := by
    dsimp only [ρ]
    calc (4 / 1000 : ℝ) * rad k
        ≤ ((43 / 1000 : ℝ) * (rad k / del k)) * (del k / 5) / 2 := by
          have hd0 : del k ≠ 0 := (del_pos k).ne'
          rw [show (43 / 1000 : ℝ) * (rad k / del k) * (del k / 5) / 2 =
            (43 / 10000 : ℝ) * (rad k / del k * del k) by ring,
            div_mul_cancel₀ _ hd0]
          linarith [rad_pos k]
      _ ≤ ‖A‖ * (del k / 5) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA_ge (by positivity)) zero_le_two
  have hsubD : ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k) ⊆ mushroomDomain :=
    (ball_subset_ball hrad_cmp).trans (hsub_img.trans (image_mono hcb))
  refine ⟨hsubD, fun y hy => ?_⟩
  have hcap_c : zCap k ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (zCap_mem k)
  have hcs : (23 / 2 : ℝ) * rad k ≤ coordS k (riemannF (zCap k)) := by
    rw [coordS_riemannF_eq k hcap_c]
    have h1 : 12 * rad k ≤ (star (zeta k) * phi k (zCap k)).re := by
      unfold phi
      rw [← mul_assoc, star_zeta_mul_zeta, one_mul, hu_cap, add_re,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.log_re, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity),
        show (2 : ℝ) / (2 * del k) = (del k)⁻¹ by field_simp [(del_pos k).ne'],
        Real.log_inv]
      unfold del; rw [Real.log_exp]
      have hwm : wid k * -(-12 * (idx k : ℝ)) = 12 * rad k := by
        unfold wid; field_simp [(idx_pos k).ne']
      have hre2 : 0 ≤ (((Real.exp (-12 * (idx k : ℝ)) : ℂ) /
          ((2 * Real.exp (-12 * (idx k : ℝ)) : ℝ) : ℂ)) ^ ((1 / 2 : ℂ))).re :=
        re_half_cpow_nonneg (re_pos_div_pos (Real.exp_pos _) (by rw [ofReal_re]; positivity))
      linarith [mul_nonneg (show 0 ≤ rad k / 4 by positivity) hre2]
    have hdz : ‖zCap k - zeta k‖ = del k := by
      unfold zCap
      rw [show zeta k * ((1 - del k : ℝ) : ℂ) - zeta k = zeta k * (-(del k : ℂ)) by
        push_cast; ring, norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (del_pos k)]
    have h2 : -rad k / 10 ≤ (star (zeta k) * (zCap k - zeta k)).re := by
      have ha := (Complex.abs_re_le_norm (star (zeta k) * (zCap k - zeta k))).trans
        (by rw [norm_mul, norm_star_zeta, one_mul, hdz])
      have hdl : del k ≤ rad k / 10 := by
        unfold del rad
        rw [show -12 * (idx k : ℝ) = -10 * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring,
          Real.exp_add]
        have : Real.exp (-10 * (idx k : ℝ)) ≤ (1 / 10 : ℝ) :=
          (Real.exp_le_exp.mpr (by linarith [idx_ge k])).trans
            (exp_neg_ten_le.trans (by norm_num))
        have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2 * (idx k : ℝ))).le
        linarith
      linarith [neg_abs_le (star (zeta k) * (zCap k - zeta k)).re]
    have h3 : -rad k / 10 ≤
        (star (zeta k) * ((remF k (zCap k) - zCap k) - (remF k (zeta k) - zeta k))).re := by
      have hr := remF_err_near_zeta k hcap_c
        (by rw [hdz]; linarith [del_le_rad k, rad_pos k])
      rw [hdz] at hr
      have ha : |(star (zeta k) * ((remF k (zCap k) - zCap k) -
          (remF k (zeta k) - zeta k))).re| ≤ (1 / 1000 : ℝ) * del k :=
        (Complex.abs_re_le_norm _).trans
          ((le_of_eq (by rw [norm_mul, norm_star_zeta, one_mul])).trans hr)
      linarith [neg_abs_le (star (zeta k) * ((remF k (zCap k) - zCap k) -
        (remF k (zeta k) - zeta k))).re, del_le_rad k, rad_pos k]
    linarith [rad_pos k]
  have hdiff : |coordS k y - coordS k (riemannF (zCap k))| ≤ (4 / 1000 : ℝ) * rad k :=
    (coordS_sub_le k y (riemannF (zCap k))).trans
      (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)
  linarith [neg_abs_le (coordS k y - coordS k (riemannF (zCap k))), rad_pos k]

private lemma bodyBall_subset (k : ℕ) :
    ball (riemannF (zBody k)) ((1 / 10 : ℝ) * rad k) ⊆ mushroomDomain ∧
      ∀ y ∈ ball (riemannF (zBody k)) ((1 / 10 : ℝ) * rad k), coordS k y ≤ 3 * rad k := by
  set ρ : ℝ := rad k / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hcb : closedBall (zBody k) ρ ⊆ OMA.S_mo_337084.unitDisk := fun z hz => by
    rw [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖zBody k‖ + ‖z - zBody k‖ := by
      simpa using norm_add_le (zBody k) (z - zBody k)
    have h2 : ‖zBody k‖ = 1 - rad k / 2 := by
      unfold zBody; rw [norm_mul, norm_zeta, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [rad_lt_one k])]
    dsimp only [ρ] at hz; linarith [rad_pos k]
  have hsub_img : ball (riemannF (zBody k)) (‖(1 : ℂ)‖ * ρ / 2) ⊆
      riemannF '' closedBall (zBody k) ρ := by
    refine ball_subset_image_of_deriv_approx hρ one_ne_zero
      (continuousOn_riemannF.mono (hcb.trans ball_subset_closedBall))
      (fun z hz => hasDerivAt_riemannF (hcb (ball_subset_closedBall hz)))
      (fun z hz => ?_)
    rw [norm_one, add_sub_cancel_left]
    have hzu : z ∈ OMA.S_mo_337084.unitDisk := hcb (ball_subset_closedBall hz)
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hzu
    have hfar : ∀ j : ℕ, j ≠ k → (1 / 4 : ℝ) ^ (j + 7) ≤ ‖uFn j z‖ := fun j hjk => by
      have hsep := norm_zeta_sub_symm hjk
      have hdzk : ‖z - zeta k‖ ≤ rad k := by
        have h1 : ‖z - zBody k‖ < rad k / 4 := by simpa only [mem_ball, dist_eq_norm, ρ] using hz
        have h2 : ‖zBody k - zeta k‖ = rad k / 2 := by
          unfold zBody
          rw [show zeta k * ((1 - rad k / 2 : ℝ) : ℂ) - zeta k =
            zeta k * (-(rad k / 2 : ℝ) : ℂ) by push_cast; ring,
            norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
        have hzr : ‖z - zBody k‖ < rad k / 4 := by simpa only [mem_ball, dist_eq_norm, ρ] using hz
        have := norm_add_le (z - zBody k) (zBody k - zeta k)
        simp only [sub_add_sub_cancel] at this; linarith [rad_pos k]
      have hdzj : (1 / 2 : ℝ) ^ (j + 6) ≤ ‖z - zeta j‖ := by
        have htri : ‖zeta j - zeta k‖ ≤ ‖z - zeta j‖ + ‖z - zeta k‖ := by
          simpa [norm_sub_rev] using norm_add_le (zeta j - z) (z - zeta k)
        have hrad := rad_le_small_pow k
        have hmj : (1 / 2 : ℝ) ^ (j + 6) ≤ (1 / 2 : ℝ) ^ (min j k + 6) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hmk : (1 / 2 : ℝ) ^ (k + 8) ≤ (1 / 2 : ℝ) ^ (min j k + 8) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hrew : (1 / 2 : ℝ) ^ (min j k + 5) =
            (1 / 2 : ℝ) ^ (min j k + 6) + 4 * (1 / 2 : ℝ) ^ (min j k + 8) := by
          rw [show min j k + 6 = (min j k + 5) + 1 by omega,
            show min j k + 8 = (min j k + 5) + 3 by omega, pow_succ, pow_add]; ring
        linarith [rad_pos k]
      have hre := re_uFn_ge_of_dist_zeta j hzc (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hdzj
      have hsq : ((1 / 2 : ℝ) ^ (j + 6)) ^ 2 / 4 = (1 / 4 : ℝ) ^ (j + 7) := by
        rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
          div_eq_mul_inv, show (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add]
        congr 1; omega
      exact (hsq ▸ hre).trans (Complex.re_le_norm _)
    have huk : rad k / 4 ≤ ‖uFn k z‖ := by
      have hub : uFn k (zBody k) = ((del k + rad k / 2 : ℝ) : ℂ) := by
        unfold zBody; rw [uFn_radial]; congr 1; ring
      have hdiff : ‖uFn k z - uFn k (zBody k)‖ < rad k / 4 := by
        unfold uFn
        rw [show ((1 + del k : ℝ) : ℂ) - star (zeta k) * z -
          (((1 + del k : ℝ) : ℂ) - star (zeta k) * zBody k) =
          -(star (zeta k) * (z - zBody k)) by ring,
          norm_neg, norm_mul, norm_star_zeta, one_mul]
        simpa only [mem_ball, dist_eq_norm, ρ] using hz
      have htri : ‖uFn k (zBody k)‖ ≤ ‖uFn k z‖ + ‖uFn k z - uFn k (zBody k)‖ := by
        simpa [norm_sub_rev] using norm_add_le (uFn k z) (uFn k (zBody k) - uFn k z)
      have hnorm_b : ‖uFn k (zBody k)‖ = del k + rad k / 2 := by
        rw [hub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (add_pos (del_pos k) (half_pos (rad_pos k)))]
      rw [hnorm_b] at htri; linarith [del_pos k]
    have hdk : ‖dphi k z‖ ≤ (3 / 10 : ℝ) := by
      refine (norm_dphi_le k (re_uFn_pos k hzc) (by positivity) huk).trans ?_
      have hsq : Real.sqrt (del k / (rad k / 4)) ≤ (1 / 10 : ℝ) := by
        have hq : del k / (rad k / 4) ≤ (1 / 100 : ℝ) := by
          unfold del rad
          rw [div_div_eq_mul_div, mul_comm _ (4 : ℝ), mul_div_assoc, ← Real.exp_sub,
            show -12 * (idx k : ℝ) - -2 * (idx k : ℝ) = -10 * (idx k : ℝ) by ring]
          have : Real.exp (-10 * (idx k : ℝ)) ≤ Real.exp (-10) :=
            Real.exp_le_exp.mpr (by linarith [idx_ge k])
          linarith [exp_neg_ten_le]
        exact (Real.sqrt_le_sqrt hq).trans (by rw [Real.sqrt_le_iff]; norm_num)
      rw [add_div]
      have ht1 : wid k / (rad k / 4) ≤ (1 / 5 : ℝ) := by
        calc wid k / (rad k / 4) ≤ (rad k / 20) / (rad k / 4) :=
              div_le_div_of_nonneg_right (wid_le_rad_div_20 k) (by positivity)
          _ = 1 / 5 := by field_simp [(rad_pos k).ne']; ring
      have ht2 : rad k / 8 * Real.sqrt (del k / (rad k / 4)) / (rad k / 4) ≤ (1 / 10 : ℝ) := by
        calc rad k / 8 * Real.sqrt (del k / (rad k / 4)) / (rad k / 4)
            ≤ (rad k / 8 * (1 / 10 : ℝ)) / (rad k / 4) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
          _ = 1 / 20 := by field_simp [(rad_pos k).ne']; ring
          _ ≤ 1 / 10 := by norm_num
      linarith
    have hsm := (summable_dphi hzu).norm
    have hbd : ∀ j : ℕ, ‖dphi j z‖ ≤
        (if j = k then (3 / 10 : ℝ) else 0) + 2 * wid j * (4 : ℝ) ^ (j + 7) := fun j => by
      by_cases h : j = k
      · rw [if_pos h]
        have hnn : 0 ≤ 2 * wid j * (4 : ℝ) ^ (j + 7) := by positivity
        have hdk' : ‖dphi j z‖ ≤ 3 / 10 := h ▸ hdk
        linarith
      · rw [if_neg h, zero_add]; exact norm_dphi_le_far j (re_uFn_pos j hzc) (hfar j h)
    have hsp : Summable (fun j : ℕ => if j = k then (3 / 10 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {k}) fun j hj => if_neg (by simpa using hj)
    calc ‖∑' j : ℕ, dphi j z‖
        ≤ ∑' j : ℕ, ‖dphi j z‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' j : ℕ, ((if j = k then (3 / 10 : ℝ) else 0) +
            2 * wid j * (4 : ℝ) ^ (j + 7)) := hsm.tsum_le_tsum hbd (hsp.add summable_far_lip)
      _ = (3 / 10 : ℝ) + ∑' j : ℕ, 2 * wid j * (4 : ℝ) ^ (j + 7) := by
          rw [Summable.tsum_add hsp summable_far_lip, tsum_ite_eq]
      _ ≤ 1 / 2 := by linarith [tsum_far_lip_le]
  have hrad_cmp : (1 / 10 : ℝ) * rad k ≤ ‖(1 : ℂ)‖ * ρ / 2 := by
    rw [norm_one]; dsimp only [ρ]; linarith [rad_pos k]
  refine ⟨(ball_subset_ball hrad_cmp).trans (hsub_img.trans (image_mono hcb)), fun y hy => ?_⟩
  have hbc : zBody k ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (zBody_mem k)
  have hcs : coordS k (riemannF (zBody k)) ≤ (5 / 2 : ℝ) * rad k := by
    rw [coordS_riemannF_eq k hbc]
    have hub : uFn k (zBody k) = ((del k + rad k / 2 : ℝ) : ℂ) := by
      unfold zBody; rw [uFn_radial]; congr 1; ring
    have h1 : (star (zeta k) * phi k (zBody k)).re ≤ (12 / 5 : ℝ) * rad k := by
      unfold phi
      rw [← mul_assoc, star_zeta_mul_zeta, one_mul, hub, add_re,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.log_re, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hlg : Real.log (2 / (del k + rad k / 2)) ≤ 2 * (idx k : ℝ) + 2 := by
        calc Real.log (2 / (del k + rad k / 2))
            ≤ Real.log (2 / (rad k / 2)) :=
              Real.log_le_log (by positivity)
                (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith [del_pos k]))
          _ = Real.log 4 - Real.log (rad k) := by
              rw [show (2 : ℝ) / (rad k / 2) = 4 / rad k by ring,
                Real.log_div (by norm_num) (rad_pos k).ne']
          _ = 2 * (idx k : ℝ) + 2 * Real.log 2 := by
              unfold rad; rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
              push_cast; ring
          _ ≤ 2 * (idx k : ℝ) + 2 := by
              linarith [(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]
      have hbulb : (((del k : ℂ) / ((del k + rad k / 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ))).re ≤ 1 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k)
          (by rw [ofReal_re]; positivity)),
          norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (del_pos k), abs_of_pos (by positivity)]
        exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith [rad_pos k]))
      have hwm : wid k * (2 * (idx k : ℝ) + 2) = 2 * rad k + 2 * wid k := by
        unfold wid; field_simp [(idx_pos k).ne']
      have := mul_le_mul_of_nonneg_left hlg (wid_pos k).le
      have := mul_le_mul_of_nonneg_left hbulb (show 0 ≤ rad k / 4 by positivity)
      linarith [wid_le_rad_div_20 k, rad_pos k]
    have h2 : (star (zeta k) * (zBody k - zeta k)).re = -(rad k / 2) := by
      unfold zBody
      rw [show zeta k * ((1 - rad k / 2 : ℝ) : ℂ) - zeta k =
        zeta k * (-(rad k / 2 : ℝ) : ℂ) by push_cast; ring,
        ← mul_assoc, star_zeta_mul_zeta, one_mul, neg_re, ofReal_re]
    have hdz : ‖zBody k - zeta k‖ = rad k / 2 := by
      unfold zBody
      rw [show zeta k * ((1 - rad k / 2 : ℝ) : ℂ) - zeta k =
        zeta k * (-(rad k / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have h3 : (star (zeta k) *
        ((remF k (zBody k) - zBody k) - (remF k (zeta k) - zeta k))).re ≤
        (1 / 100 : ℝ) * rad k := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star_zeta, one_mul]
      refine (remF_err_near_zeta k hbc (by rw [hdz]; linarith [rad_pos k])).trans ?_
      rw [hdz]; linarith [rad_pos k]
    linarith [rad_pos k]
  have hdiff : |coordS k y - coordS k (riemannF (zBody k))| ≤ (1 / 10 : ℝ) * rad k :=
    (coordS_sub_le k y (riemannF (zBody k))).trans
      (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)
  linarith [le_abs_self (coordS k y - coordS k (riemannF (zBody k))), rad_pos k]

/-! ### Radial path variation and intrinsic ball inclusions -/

private lemma eVariationOn_le_of_sub_bound {γ : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hbd : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖γ t - γ s‖ ≤ g t - g s) :
    eVariationOn γ (Icc a b) ≤ ENNReal.ofReal (g b - g a) := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, hmem⟩⟩
  have hstep : ∀ i : ℕ,
      edist (γ (u (i + 1))) (γ (u i)) ≤
        ENNReal.ofReal (g (u (i + 1)) - g (u i)) := fun i => by
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (hbd _ _ (hmem i).1 (hu (Nat.le_succ i)) (hmem (i + 1)).2)
  have hnn : ∀ i : ℕ, 0 ≤ g (u (i + 1)) - g (u i) := fun i =>
    le_trans (norm_nonneg _)
      (hbd _ _ (hmem i).1 (hu (Nat.le_succ i)) (hmem (i + 1)).2)
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i + 1)) - g (u i)) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i]
    _ = ENNReal.ofReal (g (u n) - g (u 0)) := by
        rw [Finset.sum_range_sub (fun i => g (u i)) n]
    _ ≤ ENNReal.ofReal (g b - g a) := by
        have hga : g a ≤ g (u 0) := by
          have := hbd a (u 0) le_rfl (hmem 0).1 (hmem 0).2
          linarith [norm_nonneg (γ (u 0) - γ a)]
        have hgb : g (u n) ≤ g b := by
          have := hbd (u n) b (hmem n).1 (hmem n).2 le_rfl
          linarith [norm_nonneg (γ b - γ (u n))]
        exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma innerDist_le_of_path {D : Set ℂ} {x y : ℂ} {γ : ℝ → ℂ} {L : ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hm : MapsTo γ (Ioo 0 1) D) (hv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L) :
    OMA.S_mo_337084.innerDist D x y ≤ ENNReal.ofReal L :=
  iInf_le_of_le γ (iInf_le_of_le hc (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le hm hv))))

private lemma innerDist_triangle_in {D : Set ℂ} {x y z : ℂ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hy : y ∈ D)
    (γ₁ γ₂ : ℝ → ℂ)
    (hc₁ : ContinuousOn γ₁ (Icc 0 1)) (h10 : γ₁ 0 = x) (h11 : γ₁ 1 = y)
    (hm₁ : MapsTo γ₁ (Ioo 0 1) D) (hv₁ : eVariationOn γ₁ (Icc 0 1) ≤ ENNReal.ofReal L₁)
    (hc₂ : ContinuousOn γ₂ (Icc 0 1)) (h20 : γ₂ 0 = y) (h21 : γ₂ 1 = z)
    (hm₂ : MapsTo γ₂ (Ioo 0 1) D) (hv₂ : eVariationOn γ₂ (Icc 0 1) ≤ ENNReal.ofReal L₂) :
    OMA.S_mo_337084.innerDist D x z ≤ ENNReal.ofReal (L₁ + L₂) := by
  let η : ℝ → ℂ := fun t => if t ≤ (1 / 2 : ℝ) then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hηc : ContinuousOn η (Icc 0 1) := by
    have hleft : ContinuousOn (fun t : ℝ => γ₁ (2 * t)) (Icc 0 (1 / 2)) :=
      hc₁.comp (continuous_const.mul continuous_id).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hright : ContinuousOn (fun t : ℝ => γ₂ (2 * t - 1)) (Icc (1 / 2) 1) :=
      hc₂.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    by_cases hlt : t < 1 / 2
    · have hmem_l : Icc (0 : ℝ) (1 / 2) ∈ 𝓝[Icc 0 1] t :=
        mem_of_superset (inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds hlt))
          fun s hs => ⟨hs.1.1, le_of_lt hs.2⟩
      exact ((hleft t ⟨ht.1, hlt.le⟩).congr
        (fun s hs => if_pos hs.2) (if_pos hlt.le)).mono_of_mem_nhdsWithin hmem_l
    · by_cases hgt : 1 / 2 < t
      · have hcongr : ContinuousWithinAt η (Icc (1 / 2) 1) t := by
          refine (hright t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq ?_ (if_neg (not_le.mpr hgt))
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s (hs : 1 / 2 < s)
          exact if_neg (not_le.mpr hs)
        exact hcongr.mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
            fun s hs => ⟨hs.2.le, hs.1.2⟩)
      · have heq : t = 1 / 2 := by linarith
        subst heq
        have hval : η (1 / 2) = y := by
          simp only [η, le_refl, ↓reduceIte]; norm_num; exact h11
        have hl : ContinuousWithinAt η (Icc 0 (1 / 2)) (1 / 2) :=
          (hleft (1 / 2) ⟨by norm_num, le_rfl⟩).congr
            (fun s hs => if_pos hs.2) (if_pos le_rfl)
        have hr : ContinuousWithinAt η (Icc (1 / 2) 1) (1 / 2) := by
          refine (hright (1 / 2) ⟨le_rfl, by norm_num⟩).congr (fun s hs => ?_) ?_
          · by_cases hs0 : s = 1 / 2
            · subst hs0; simp [η]; rw [h11, h20]
            · exact if_neg (not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs0)))
          · simp [η]; rw [h11, h20]
        have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
          ext s; simp only [mem_Icc, mem_union]; constructor
          · intro hs; by_cases h : s ≤ 1 / 2
            · exact Or.inl ⟨hs.1, h⟩
            · exact Or.inr ⟨by linarith, hs.2⟩
          · rintro (hs | hs) <;> constructor <;> linarith [hs.1, hs.2]
        rw [hunion]; exact hl.union hr
  have hη0 : η 0 = x := by simp [η, h10]
  have hη1 : η 1 = z := by simp [η]; norm_num; exact h21
  have hηm : MapsTo η (Ioo 0 1) D := fun t ht => by
    dsimp [η]
    split_ifs with h
    · by_cases he : t = 1 / 2
      · subst he; norm_num; rwa [h11]
      · exact hm₁ ⟨by linarith [ht.1], by linarith [lt_of_le_of_ne h he]⟩
    · exact hm₂ ⟨by linarith, by linarith [ht.2]⟩
  have hv_left : eVariationOn η (Icc 0 (1 / 2)) ≤ ENNReal.ofReal L₁ := by
    have heq : EqOn η (γ₁ ∘ fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) :=
      fun t ht => if_pos ht.2
    rw [eVariationOn.congr heq]
    refine (eVariationOn.comp_le_of_monotoneOn γ₁ (s := Icc 0 1) (t := Icc 0 (1 / 2))
      (fun t : ℝ => 2 * t) (fun a _ b _ hab => by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans hv₁
  have hv_right : eVariationOn η (Icc (1 / 2) 1) ≤ ENNReal.ofReal L₂ := by
    have heq : EqOn η (γ₂ ∘ fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) := fun t ht => by
      dsimp [η, Function.comp]
      split_ifs with h
      · have : t = 1 / 2 := by linarith [ht.1]
        subst this; norm_num; rw [h11, h20]
      · rfl
    rw [eVariationOn.congr heq]
    refine (eVariationOn.comp_le_of_monotoneOn γ₂ (s := Icc 0 1) (t := Icc (1 / 2) 1)
      (fun t : ℝ => 2 * t - 1) (fun a _ b _ hab => by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans hv₂
  have hv_tot : eVariationOn η (Icc 0 1) ≤ ENNReal.ofReal (L₁ + L₂) := by
    calc eVariationOn η (Icc 0 1)
        = eVariationOn η (Icc 0 (1 / 2)) + eVariationOn η (Icc (1 / 2) 1) := by
          simpa only [univ_inter] using
            (eVariationOn.Icc_add_Icc η (s := univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
              (by norm_num) (by norm_num) (mem_univ _)).symm
      _ ≤ ENNReal.ofReal L₁ + ENNReal.ofReal L₂ := add_le_add hv_left hv_right
      _ = ENNReal.ofReal (L₁ + L₂) := (ENNReal.ofReal_add hL₁ hL₂).symm
  exact innerDist_le_of_path hηc hη0 hη1 hηm hv_tot

private lemma radial_path_variation (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ rad k / 2) :
    let γ : ℝ → ℂ := fun t => riemannF (zeta k * (((1 - (a + t * (b - a)) : ℝ) : ℂ)))
    ContinuousOn γ (Icc 0 1) ∧
      MapsTo γ (Ioo 0 1) mushroomDomain ∧
      eVariationOn γ (Icc 0 1) ≤
        ENNReal.ofReal (wid k * Real.log ((b + del k) / (a + del k)) +
          (rad k / 4) * Real.sqrt (del k / (a + del k)) + 2 * (b - a)) := by
  intro γ
  let σ : ℝ → ℂ := fun s => riemannF (zeta k * (((1 - s : ℝ) : ℂ)))
  let g : ℝ → ℝ := fun s =>
    wid k * Real.log (s + del k) -
      (rad k / 4) * Real.sqrt (del k) * (s + del k) ^ (-(1 / 2 : ℝ)) + 2 * s
  have hmemD : ∀ s ∈ Icc a b, zeta k * (((1 - s : ℝ) : ℂ)) ∈ OMA.S_mo_337084.unitDisk :=
    fun s hs => by
      simp only [OMA.S_mo_337084.unitDisk, mem_ball_zero_iff, norm_mul, norm_zeta,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
      have hs1 : s < 1 := lt_of_le_of_lt (hs.2.trans hb) (by linarith [rad_lt_one k])
      rw [abs_of_pos (by linarith)]; linarith
  have hnorm_deriv : ∀ s ∈ Icc a b,
      ∃ σ' : ℂ, HasDerivAt σ σ' s ∧
        ‖σ'‖ ≤ wid k / (s + del k) +
          (rad k / 8) * Real.sqrt (del k) * (s + del k) ^ (-(3 / 2 : ℝ)) + 2 :=
    fun s hs => by
      set z : ℂ := zeta k * (((1 - s : ℝ) : ℂ))
      have hzu : z ∈ OMA.S_mo_337084.unitDisk := hmemD s hs
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hzu
      have hlin : HasDerivAt (fun r : ℝ => zeta k * (((1 - r : ℝ) : ℂ))) (-zeta k) s := by
        have h1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1 : ℂ) s := by
          have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s this).congr_deriv (by simp)
        exact (h1.const_mul (zeta k)).congr_deriv (by ring)
      have hfd := (hasDerivAt_riemannF hzu).comp s hlin
      refine ⟨_, hfd, ?_⟩
      rw [norm_mul, norm_neg, norm_zeta, mul_one]
      have hus : uFn k z = ((s + del k : ℝ) : ℂ) := by
        dsimp [z]; rw [uFn_radial]; congr 1; ring
      have hsp : 0 < s + del k := add_pos (lt_of_lt_of_le ha hs.1) (del_pos k)
      have hunorm : ‖uFn k z‖ = s + del k := by
        rw [hus, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
      have hdk : ‖dphi k z‖ ≤ wid k / (s + del k) +
          (rad k / 8) * Real.sqrt (del k) * (s + del k) ^ (-(3 / 2 : ℝ)) := by
        refine (norm_dphi_le k (re_uFn_pos k hzc) hsp hunorm.ge).trans ?_
        rw [add_div, Real.sqrt_div (del_pos k).le, Real.sqrt_eq_rpow (s + del k)]
        refine add_le_add le_rfl (le_of_eq ?_)
        rw [mul_div_assoc, div_div, ← Real.rpow_add_one hsp.ne',
          div_eq_mul_inv (Real.sqrt (del k)), ← Real.rpow_neg hsp.le, ← mul_assoc,
          show -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by norm_num]
      have hfar : ∀ j : ℕ, j ≠ k → (1 / 4 : ℝ) ^ (j + 7) ≤ ‖uFn j z‖ := fun j hjk => by
        have hdzk : ‖z - zeta k‖ = s := by
          dsimp [z]
          rw [show zeta k * ((1 - s : ℝ) : ℂ) - zeta k = zeta k * (-(s : ℂ)) by
            push_cast; ring, norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha hs.1)]
        have hsep := norm_zeta_sub_symm hjk
        have htri : ‖zeta j - zeta k‖ ≤ ‖z - zeta j‖ + ‖z - zeta k‖ := by
          simpa [norm_sub_rev] using norm_add_le (zeta j - z) (z - zeta k)
        have hrad := rad_le_small_pow k
        have hmj : (1 / 2 : ℝ) ^ (j + 6) ≤ (1 / 2 : ℝ) ^ (min j k + 6) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hmk : (1 / 2 : ℝ) ^ (k + 8) ≤ (1 / 2 : ℝ) ^ (min j k + 8) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hrew : (1 / 2 : ℝ) ^ (min j k + 5) =
            (1 / 2 : ℝ) ^ (min j k + 6) + 4 * (1 / 2 : ℝ) ^ (min j k + 8) := by
          rw [show min j k + 6 = (min j k + 5) + 1 by omega,
            show min j k + 8 = (min j k + 5) + 3 by omega, pow_succ, pow_add]; ring
        have hdzj : (1 / 2 : ℝ) ^ (j + 6) ≤ ‖z - zeta j‖ := by
          linarith [hs.2, hb, rad_pos k]
        have hre := re_uFn_ge_of_dist_zeta j hzc (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)) hdzj
        have hsq : ((1 / 2 : ℝ) ^ (j + 6)) ^ 2 / 4 = (1 / 4 : ℝ) ^ (j + 7) := by
          rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
            div_eq_mul_inv, show (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add]
          congr 1; omega
        exact (hsq ▸ hre).trans (Complex.re_le_norm _)
      have hsm := (summable_dphi hzu).norm
      have hsp1 : Summable (fun j : ℕ => if j = k then ‖dphi k z‖ else 0) :=
        summable_of_ne_finset_zero (s := {k}) fun j hj => if_neg (by simpa using hj)
      have hts : ‖∑' j : ℕ, dphi j z‖ ≤ ‖dphi k z‖ + 1 := by
        calc ‖∑' j : ℕ, dphi j z‖
            ≤ ∑' j : ℕ, ‖dphi j z‖ := norm_tsum_le_tsum_norm hsm
          _ ≤ ∑' j : ℕ, ((if j = k then ‖dphi k z‖ else 0) +
                2 * wid j * (4 : ℝ) ^ (j + 7)) :=
              hsm.tsum_le_tsum (fun j => by
                by_cases h : j = k
                · subst h; rw [if_pos rfl]
                  have : 0 ≤ 2 * wid j * (4 : ℝ) ^ (j + 7) := by positivity
                  linarith
                · rw [if_neg h, zero_add]; exact norm_dphi_le_far j (re_uFn_pos j hzc) (hfar j h))
                (hsp1.add summable_far_lip)
          _ = ‖dphi k z‖ + ∑' j : ℕ, 2 * wid j * (4 : ℝ) ^ (j + 7) := by
              rw [Summable.tsum_add hsp1 summable_far_lip, tsum_ite_eq]
          _ ≤ ‖dphi k z‖ + 1 := by linarith [tsum_far_lip_le]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hgd : ∀ s ∈ Icc a b,
      HasDerivAt g (wid k / (s + del k) +
        (rad k / 8) * Real.sqrt (del k) * (s + del k) ^ (-(3 / 2 : ℝ)) + 2) s :=
    fun s hs => by
      have hsp : 0 < s + del k := add_pos (lt_of_lt_of_le ha hs.1) (del_pos k)
      have hsh : HasDerivAt (fun r : ℝ => r + del k) 1 s := by
        simpa using (hasDerivAt_id s).add_const (del k)
      have h1 : HasDerivAt (fun r : ℝ => wid k * Real.log (r + del k))
          (wid k / (s + del k)) s :=
        ((hsh.log hsp.ne').const_mul (wid k)).congr_deriv (by ring)
      have h2 : HasDerivAt
          (fun r : ℝ => ((rad k / 4) * Real.sqrt (del k)) * (r + del k) ^ (-(1 / 2 : ℝ)))
          (-((rad k / 8) * Real.sqrt (del k) * (s + del k) ^ (-(3 / 2 : ℝ)))) s :=
        ((hsh.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hsp.ne')).const_mul
          ((rad k / 4) * Real.sqrt (del k))).congr_deriv (by
            rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
      have h3 : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hsub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖σ t - σ s‖ ≤ g t - g s :=
    fun s t has hst htb => by
      let g' : ℝ → ℝ := fun r => wid k / (r + del k) +
        (rad k / 8) * Real.sqrt (del k) * (r + del k) ^ (-(3 / 2 : ℝ)) + 2
      have hσd : ∀ r ∈ Icc s t, HasDerivAt σ (deriv σ r) r := fun r hr => by
        obtain ⟨σ', hd, _⟩ := hnorm_deriv r ⟨has.trans hr.1, hr.2.trans htb⟩
        exact hd.deriv.symm ▸ hd
      have hσb : ∀ r ∈ Icc s t, ‖deriv σ r‖ ≤ g' r := fun r hr => by
        obtain ⟨σ', hd, hb'⟩ := hnorm_deriv r ⟨has.trans hr.1, hr.2.trans htb⟩
        rwa [hd.deriv]
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        (f := fun r => σ r - σ s) (f' := deriv σ)
        (fun r hr => ((hσd r hr).sub_const (σ s)).continuousAt.continuousWithinAt)
        (fun r hr => ((hσd r ⟨hr.1, hr.2.le⟩).sub_const (σ s)).hasDerivWithinAt)
        (B := fun r => g r - g s) (B' := g')
        (by simp)
        (fun r hr => ((hgd r ⟨has.trans hr.1, hr.2.trans htb⟩).sub_const
          (g s)).continuousAt.continuousWithinAt)
        (fun r hr => ((hgd r ⟨has.trans hr.1, hr.2.le.trans htb⟩).sub_const (g s)).hasDerivWithinAt)
        (fun r hr => hσb r ⟨hr.1, hr.2.le⟩)
        (right_mem_Icc.mpr hst)
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine (continuousOn_riemannF.mono ball_subset_closedBall).comp ?_
      fun t ht => hmemD _ (hmap t ht)
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.add
        (continuous_id.mul continuous_const)))).continuousOn
  have hγm : MapsTo γ (Ioo 0 1) mushroomDomain := fun t ht =>
    ⟨_, hmemD _ (hmap t ⟨ht.1.le, ht.2.le⟩), rfl⟩
  have hvar : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (g b - g a) :=
    (eVariationOn.comp_le_of_monotoneOn σ (fun t : ℝ => a + t * (b - a))
      (fun s _ t _ hst => by nlinarith) hmap).trans
      (eVariationOn_le_of_sub_bound hab hsub)
  refine ⟨hγc, hγm, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp only [g]
  have hap : 0 < a + del k := add_pos ha (del_pos k)
  have hbp : 0 < b + del k := add_pos (lt_of_lt_of_le ha hab) (del_pos k)
  rw [Real.log_div hbp.ne' hap.ne']
  have hnn : 0 ≤ (rad k / 4) * Real.sqrt (del k) * (b + del k) ^ (-(1 / 2 : ℝ)) := by positivity
  have hrew : Real.sqrt (del k) * (a + del k) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (del k / (a + del k)) := by
    rw [Real.sqrt_div (del_pos k).le, Real.rpow_neg hap.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  linarith [show (rad k / 4) * Real.sqrt (del k) * (a + del k) ^ (-(1 / 2 : ℝ)) =
    (rad k / 4) * Real.sqrt (del k / (a + del k)) by rw [mul_assoc, hrew]]

private lemma capBall_subset_innerBall (k : ℕ) :
    ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k) ⊆
      OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k) := by
  have hcapD := (capBall_subset k).1
  intro y hy
  refine ⟨hcapD hy, ?_⟩
  set a : ℝ := del k
  set b : ℝ := Real.exp (-6 * (idx k : ℝ))
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith [idx_pos k])
  have hb : b ≤ rad k / 2 := by
    dsimp [b]; unfold rad
    rw [show -6 * (idx k : ℝ) = -4 * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring, Real.exp_add]
    have : Real.exp (-4 * (idx k : ℝ)) ≤ (1 / 2 : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith [idx_ge k])).trans exp_neg_one_le
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2 * (idx k : ℝ))).le
    linarith
  obtain ⟨hγc, hγm, hγv⟩ := radial_path_variation k (del_pos k) hab hb
  set L₁ : ℝ := wid k * Real.log ((b + del k) / (a + del k)) +
    (rad k / 4) * Real.sqrt (del k / (a + del k)) + 2 * (b - a)
  have hL₁_le : L₁ ≤ 8 * rad k := by
    have hlg : Real.log ((b + del k) / (a + del k)) ≤ 6 * (idx k : ℝ) := by
      dsimp only [a, b]
      calc Real.log ((Real.exp (-6 * (idx k : ℝ)) + del k) / (del k + del k))
          ≤ Real.log ((2 * Real.exp (-6 * (idx k : ℝ))) / (2 * del k)) :=
            Real.log_le_log (by positivity)
              (by
                have hle : del k ≤ Real.exp (-6 * (idx k : ℝ)) := hab
                have hnum : Real.exp (-6 * (idx k : ℝ)) + del k ≤
                    2 * Real.exp (-6 * (idx k : ℝ)) := by linarith
                rw [← two_mul (del k)]
                exact div_le_div_of_nonneg_right hnum
                  (mul_nonneg zero_le_two (del_pos k).le))
        _ = 6 * (idx k : ℝ) := by
            rw [mul_div_mul_left _ _ two_ne_zero]; unfold del
            rw [← Real.exp_sub, Real.log_exp]; ring
    have hsq : Real.sqrt (del k / (a + del k)) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one (by dsimp [a]; positivity)).mpr
        (by dsimp [a]; linarith [del_pos k]))
    have hwm : wid k * (6 * (idx k : ℝ)) = 6 * rad k := by
      unfold wid; field_simp [(idx_pos k).ne']
    dsimp only [L₁]
    linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
      mul_le_of_le_one_right (show 0 ≤ rad k / 4 by positivity) hsq,
      del_pos k, hb, rad_pos k]
  let γ₁ : ℝ → ℂ := fun t =>
    riemannF (zeta k * (((1 - (a + (1 - t) * (b - a)) : ℝ) : ℂ)))
  have hγ₁c : ContinuousOn γ₁ (Icc 0 1) :=
    hγc.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγ₁v : eVariationOn γ₁ (Icc 0 1) ≤ ENNReal.ofReal (8 * rad k) := by
    refine (eVariationOn.comp_le_of_antitoneOn _ (s := Icc 0 1) (t := Icc 0 1)
      (fun t : ℝ => 1 - t) (fun s _ t _ hst => by linarith)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).trans
      (hγv.trans (ENNReal.ofReal_le_ofReal hL₁_le))
  let γ₂ : ℝ → ℂ := fun t => (1 - t) • riemannF (zCap k) + t • y
  have hγ₂c : ContinuousOn γ₂ (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hγ₂m : MapsTo γ₂ (Ioo 0 1) mushroomDomain := fun t ht =>
    hcapD ((convex_ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k))
      (mem_ball_self (by positivity)) hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring))
  have hγ₂v : eVariationOn γ₂ (Icc 0 1) ≤ ENNReal.ofReal (rad k) := by
    refine (eVariationOn_le_of_sub_bound zero_le_one
      (g := fun t => t * ‖y - riemannF (zCap k)‖) fun s t _ hst _ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · dsimp only [γ₂]
      rw [show ((1 - t) • riemannF (zCap k) + t • y) -
        ((1 - s) • riemannF (zCap k) + s • y) = (t - s) • (y - riemannF (zCap k)) by
        simp [Complex.real_smul]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul]
    · have : ‖y - riemannF (zCap k)‖ < (4 / 1000 : ℝ) * rad k := by
        simpa [mem_ball, dist_eq_norm] using hy
      linarith [rad_pos k]
  refine lt_of_le_of_lt
    (innerDist_triangle_in (by positivity) (rad_pos k).le
      ⟨zCap k, zCap_mem k, rfl⟩ γ₁ γ₂
      hγ₁c (by simp [γ₁, zMid, b]) (by simp [γ₁, zCap, a])
      (fun t ht => hγm ⟨by linarith [ht.2], by linarith [ht.1]⟩) hγ₁v
      hγ₂c (by simp [γ₂]) (by simp [γ₂]) hγ₂m hγ₂v) ?_
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [rad_pos k])

private lemma bodyBall_subset_innerBall (k : ℕ) :
    ball (riemannF (zBody k)) ((1 / 10 : ℝ) * rad k) ⊆
      OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k) := by
  have hbodyD := (bodyBall_subset k).1
  intro y hy
  refine ⟨hbodyD hy, ?_⟩
  set a : ℝ := Real.exp (-6 * (idx k : ℝ))
  set b : ℝ := rad k / 2
  have hab : a ≤ b := by
    dsimp only [a, b]; unfold rad
    rw [show -6 * (idx k : ℝ) = -4 * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring, Real.exp_add]
    have : Real.exp (-4 * (idx k : ℝ)) ≤ (1 / 2 : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith [idx_ge k])).trans exp_neg_one_le
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2 * (idx k : ℝ))).le
    linarith
  obtain ⟨hγc, hγm, hγv⟩ := radial_path_variation k (Real.exp_pos _) hab le_rfl
  set L₁ : ℝ := wid k * Real.log ((b + del k) / (a + del k)) +
    (rad k / 4) * Real.sqrt (del k / (a + del k)) + 2 * (b - a)
  have hL₁_le : L₁ ≤ 8 * rad k := by
    have hlg : Real.log ((b + del k) / (a + del k)) ≤ 4 * (idx k : ℝ) := by
      dsimp only [a, b]
      have hd_le : del k ≤ rad k / 2 := by
        exact (Real.exp_le_exp.mpr (by linarith [idx_pos k] :
          -12 * (idx k : ℝ) ≤ -6 * (idx k : ℝ))).trans hab
      calc Real.log ((rad k / 2 + del k) / (Real.exp (-6 * (idx k : ℝ)) + del k))
          ≤ Real.log (rad k / Real.exp (-6 * (idx k : ℝ))) :=
            Real.log_le_log (by positivity)
              (div_le_div₀ (rad_pos k).le (by linarith) (Real.exp_pos _)
                (by linarith [del_pos k]))
        _ = 4 * (idx k : ℝ) := by unfold rad; rw [← Real.exp_sub, Real.log_exp]; ring
    have hsq : Real.sqrt (del k / (a + del k)) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr
        (by linarith [Real.exp_pos (-6 * (idx k : ℝ))]))
    have hwm : wid k * (4 * (idx k : ℝ)) = 4 * rad k := by
      unfold wid; field_simp [(idx_pos k).ne']
    dsimp only [L₁]
    linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
      mul_le_of_le_one_right (show 0 ≤ rad k / 4 by positivity) hsq,
      show 0 < a from Real.exp_pos _, show b = rad k / 2 from rfl, rad_pos k]
  let γ₂ : ℝ → ℂ := fun t => (1 - t) • riemannF (zBody k) + t • y
  have hγ₂c : ContinuousOn γ₂ (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hγ₂m : MapsTo γ₂ (Ioo 0 1) mushroomDomain := fun t ht =>
    hbodyD ((convex_ball (riemannF (zBody k)) ((1 / 10 : ℝ) * rad k))
      (mem_ball_self (by positivity)) hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring))
  have hγ₂v : eVariationOn γ₂ (Icc 0 1) ≤ ENNReal.ofReal (rad k) := by
    refine (eVariationOn_le_of_sub_bound zero_le_one
      (g := fun t => t * ‖y - riemannF (zBody k)‖) fun s t _ hst _ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · dsimp only [γ₂]
      rw [show ((1 - t) • riemannF (zBody k) + t • y) -
        ((1 - s) • riemannF (zBody k) + s • y) = (t - s) • (y - riemannF (zBody k)) by
        simp [Complex.real_smul]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul]
    · have : ‖y - riemannF (zBody k)‖ < (1 / 10 : ℝ) * rad k := by
        simpa [mem_ball, dist_eq_norm] using hy
      linarith [rad_pos k]
  refine lt_of_le_of_lt
    (innerDist_triangle_in (by positivity) (rad_pos k).le
      ⟨zBody k, zBody_mem k, rfl⟩ _ γ₂
      hγc (by simp [zMid]) (by simp [zBody, b]) hγm
      (hγv.trans (ENNReal.ofReal_le_ofReal hL₁_le))
      hγ₂c (by simp [γ₂]) (by simp [γ₂]) hγ₂m hγ₂v) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [rad_pos k])

/-! ## Section 6: Neck localization and 2D Lebesgue measure bounds -/

private lemma innerBall_subset_euclidBall (D : Set ℂ) (x : ℂ) (r : ℝ) :
    OMA.S_mo_337084.innerBall D x r ⊆ D ∩ ball x r := by
  rintro y ⟨hyD, hlt⟩
  refine ⟨hyD, ?_⟩
  simp only [OMA.S_mo_337084.innerDist, iInf_lt_iff] at hlt
  rcases hlt with ⟨γ, hc, h0, h1, _, hv⟩
  have hed : edist x y ≤ eVariationOn γ (Icc 0 1) := by
    rw [← h0, ← h1]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [mem_ball, dist_comm, ← edist_lt_ofReal]
  exact lt_of_le_of_lt hed hv

private lemma isOpen_innerBall {D : Set ℂ} (hD : IsOpen D) (x : ℂ) (r : ℝ) :
    IsOpen (OMA.S_mo_337084.innerBall D x r) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨hyD, hlt⟩
  have hr : 0 < r := by
    by_contra h; push Not at h; rw [ENNReal.ofReal_of_nonpos h] at hlt; exact not_lt_zero hlt
  simp only [OMA.S_mo_337084.innerDist, iInf_lt_iff] at hlt
  rcases hlt with ⟨γ, hc, h0, h1, hm, hv⟩
  have hfin : eVariationOn γ (Icc 0 1) ≠ ⊤ := ne_top_of_lt hv
  set L₁ : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL₁_eq : ENNReal.ofReal L₁ = eVariationOn γ (Icc 0 1) :=
    ENNReal.ofReal_toReal hfin
  have hL₁_lt : L₁ < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mp (hL₁_eq.symm ▸ hv)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD y hyD
  set ε : ℝ := min δ ((r - L₁) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith)
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hzδ : z ∈ ball y δ := ball_subset_ball (min_le_left _ _) hz
  refine ⟨hball hzδ, ?_⟩
  let γ₂ : ℝ → ℂ := fun t => (1 - t) • y + t • z
  have hγ₂c : ContinuousOn γ₂ (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hγ₂m : MapsTo γ₂ (Ioo 0 1) D := fun t ht =>
    hball ((convex_ball y δ) (mem_ball_self hδ) hzδ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring))
  have hγ₂v : eVariationOn γ₂ (Icc 0 1) ≤ ENNReal.ofReal ε := by
    refine (eVariationOn_le_of_sub_bound zero_le_one
      (g := fun t => t * ‖z - y‖) fun s t _ hst _ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · dsimp only [γ₂]
      rw [show ((1 - t) • y + t • z) - ((1 - s) • y + s • z) = (t - s) • (z - y) by
        simp [Complex.real_smul]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul]
    · have : ‖z - y‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
      linarith
  refine lt_of_le_of_lt
    (innerDist_triangle_in ENNReal.toReal_nonneg hε.le hyD γ γ₂
      hc h0 h1 hm hL₁_eq.ge hγ₂c (by simp [γ₂]) (by simp [γ₂]) hγ₂m hγ₂v) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    (by have : ε ≤ (r - L₁) / 2 := min_le_right _ _; linarith)

private lemma neck_localize (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hd : ‖riemannF z - riemannF (zMid k)‖ < 16 * rad k)
    (hs1 : (48 / 10 : ℝ) * rad k ≤ coordS k (riemannF z))
    (hs2 : coordS k (riemannF z) ≤ (72 / 10 : ℝ) * rad k) :
    |coordT k (riemannF z)| ≤ 2 * wid k := by
  have hmc : zMid k ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (zMid_mem k)
  have hmid_zk : ‖zMid k - zeta k‖ = Real.exp (-6 * (idx k : ℝ)) := by
    unfold zMid
    rw [show zeta k * ((1 - Real.exp (-6 * (idx k : ℝ)) : ℝ) : ℂ) - zeta k =
      zeta k * (-(Real.exp (-6 * (idx k : ℝ)) : ℂ)) by push_cast; ring,
      norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hmid_rad : Real.exp (-6 * (idx k : ℝ)) ≤ rad k :=
    Real.exp_le_exp.mpr (by linarith [idx_pos k])
  have hmid_U : zMid k ∈ setU k := by
    refine ⟨hmc, ?_⟩
    rw [hmid_zk]
    have := rad_le_small_pow k
    have hle : (1 / 2 : ℝ) ^ (k + 8) ≤ (1 / 2 : ℝ) ^ (k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [rad_pos k]
  have hz_close : ‖z - zMid k‖ < 50 * rad k := by
    by_contra hge; push Not at hge
    by_cases hU : ∃ j < k, z ∈ setU j
    · rcases hU with ⟨j, hjk, hjz⟩
      have hf1 : ∀ i < j, z ∉ setU i := fun i hi hm =>
        disjoint_setU (Nat.ne_of_lt hi) hm hjz
      have hf2 : ∀ i < j, zMid k ∉ setU i := fun i hi hm =>
        disjoint_setU (show i ≠ k by omega) hm hmid_U
      have hlb := lower_bound_riemannF_sub j hz hmc hf1 hf2
      have hsep := norm_zeta_sub_ge hjk
      have htri : ‖zeta j - zeta k‖ ≤ ‖z - zMid k‖ + ‖z - zeta j‖ + ‖zMid k - zeta k‖ := by
        have ha := norm_add_le (zeta j - z) (z - zeta k)
        have hb := norm_add_le (z - zMid k) (zMid k - zeta k)
        simp only [sub_add_sub_cancel] at ha hb
        rw [norm_sub_rev (zeta j) z] at ha; linarith
      have hk_le : (1 / 2 : ℝ) ^ (k + 6) ≤ (1 / 2 : ℝ) ^ (j + 7) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hdist : (1 / 2 : ℝ) ^ (j + 7) ≤ ‖z - zMid k‖ := by
        have hrew : (1 / 2 : ℝ) ^ (j + 5) =
            (1 / 2 : ℝ) ^ (j + 6) + 2 * (1 / 2 : ℝ) ^ (j + 7) := by
          rw [show j + 6 = (j + 5) + 1 by omega, show j + 7 = (j + 5) + 2 by omega,
            pow_succ, pow_add]; ring
        linarith [hjz.2, hmid_U.2]
      have hrad_j := rad_le_small_pow j
      have hrk_le : rad k ≤ rad j :=
        Real.exp_le_exp.mpr (by
          have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk.le; push_cast; linarith)
      rw [show j + 8 = (j + 7) + 1 by omega, pow_succ] at hrad_j
      linarith [rad_pos j, rad_pos k]
    · push Not at hU
      have hf2 : ∀ i < k, zMid k ∉ setU i := fun i hi hm =>
        disjoint_setU (Nat.ne_of_lt hi) hm hmid_U
      have hlb := lower_bound_riemannF_sub k hz hmc hU hf2
      linarith [rad_pos k]
  have hzzk : ‖z - zeta k‖ ≤ 51 * rad k := by
    have := norm_add_le (z - zMid k) (zMid k - zeta k)
    simp only [sub_add_sub_cancel] at this; linarith
  have hrem0 := remF_err_near_zeta k hz (by linarith [rad_pos k])
  have hu_lt : ‖uFn k z‖ < Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) := by
    by_contra hge; push Not at hge
    have hcs := coordS_riemannF_eq k hz
    have h1 : (star (zeta k) * phi k z).re ≤ (46 / 10 : ℝ) * rad k := by
      unfold phi
      rw [← mul_assoc, star_zeta_mul_zeta, one_mul, add_re,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.log_re, norm_div, Complex.norm_ofNat]
      have hlg : Real.log (2 / ‖uFn k z‖) ≤ (9 / 2 : ℝ) * (idx k : ℝ) + 1 := by
        have hgep : 0 < ‖uFn k z‖ := lt_of_lt_of_le (Real.exp_pos _) hge
        have := Real.log_le_log (div_pos two_pos hgep)
          (div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hge)
        rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
        linarith [(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]
      have hbulb : (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))).re ≤ (1 / 25 : ℝ) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) (re_uFn_pos k hz)),
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)]
        have hq : del k / ‖uFn k z‖ ≤ Real.exp (-20) := by
          calc del k / ‖uFn k z‖ ≤ del k / Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) :=
                div_le_div_of_nonneg_left (del_pos k).le (Real.exp_pos _) hge
            _ = Real.exp (-(15 / 2 : ℝ) * (idx k : ℝ)) := by
                unfold del; rw [← Real.exp_sub]; congr 1; ring
            _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by linarith [idx_ge k])
        exact (Real.sqrt_le_sqrt (hq.trans exp_neg_twenty_le)).trans
          (by rw [Real.sqrt_le_iff]; norm_num)
      have hwm : wid k * ((9 / 2 : ℝ) * (idx k : ℝ) + 1) = (9 / 2 : ℝ) * rad k + wid k := by
        unfold wid; field_simp [(idx_pos k).ne']
      linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
        mul_le_mul_of_nonneg_left hbulb (show 0 ≤ rad k / 4 by positivity),
        wid_le_rad_div_20 k, rad_pos k]
    have h2 : (star (zeta k) * (z - zeta k)).re ≤ 0 := by
      rw [mul_sub, star_zeta_mul_zeta, sub_re, one_re]
      have : (star (zeta k) * z).re ≤ 1 := (Complex.re_le_norm _).trans
        (by rw [norm_mul, norm_star_zeta, one_mul]; exact mem_closedBall_zero_iff.mp hz)
      linarith
    have h3 : (star (zeta k) *
        ((remF k z - z) - (remF k (zeta k) - zeta k))).re ≤ (1 / 10 : ℝ) * rad k := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star_zeta, one_mul]
      exact hrem0.trans (by linarith [rad_pos k])
    linarith [rad_pos k]
  have hu_gt : Real.exp (-(15 / 2 : ℝ) * (idx k : ℝ)) < ‖uFn k z‖ := by
    by_contra hle; push Not at hle
    have hcs := coordS_riemannF_eq k hz
    have hup : 0 < ‖uFn k z‖ := lt_of_lt_of_le (del_pos k) (norm_uFn_ge k hz)
    have h1 : (15 / 2 : ℝ) * rad k ≤ (star (zeta k) * phi k z).re := by
      unfold phi
      rw [← mul_assoc, star_zeta_mul_zeta, one_mul, add_re,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.log_re, norm_div, Complex.norm_ofNat]
      have hlg : (15 / 2 : ℝ) * (idx k : ℝ) ≤ Real.log (2 / ‖uFn k z‖) := by
        have := Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left zero_le_two hup hle)
        rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have hbulb : 0 ≤ (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))).re :=
        re_half_cpow_nonneg (re_pos_div_pos (del_pos k) (re_uFn_pos k hz))
      have hwm : wid k * ((15 / 2 : ℝ) * (idx k : ℝ)) = (15 / 2 : ℝ) * rad k := by
        unfold wid; field_simp [(idx_pos k).ne']
      linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
        mul_nonneg (show 0 ≤ rad k / 4 by positivity) hbulb]
    have hdz_tiny : ‖z - zeta k‖ ≤ (1 / 10 : ℝ) * rad k := by
      have hn := norm_z_sub_zeta_le_uFn k z
      have hd1 : del k ≤ Real.exp (-(15 / 2 : ℝ) * (idx k : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [idx_pos k])
      have he1 : 2 * Real.exp (-(15 / 2 : ℝ) * (idx k : ℝ)) ≤ (1 / 10 : ℝ) * rad k := by
        unfold rad
        rw [show -(15 / 2 : ℝ) * (idx k : ℝ) =
          -(11 / 2 : ℝ) * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring, Real.exp_add, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have : Real.exp (-(11 / 2 : ℝ) * (idx k : ℝ)) ≤ Real.exp (-10) :=
          Real.exp_le_exp.mpr (by linarith [idx_ge k])
        linarith [exp_neg_ten_le]
      linarith
    have h2 : -((1 / 10 : ℝ) * rad k) ≤ (star (zeta k) * (z - zeta k)).re := by
      have ha : |(star (zeta k) * (z - zeta k)).re| ≤ (1 / 10 : ℝ) * rad k :=
        (Complex.abs_re_le_norm _).trans
          ((le_of_eq (by rw [norm_mul, norm_star_zeta, one_mul])).trans hdz_tiny)
      linarith [neg_abs_le (star (zeta k) * (z - zeta k)).re]
    have h3 : -((1 / 10 : ℝ) * rad k) ≤
        (star (zeta k) * ((remF k z - z) - (remF k (zeta k) - zeta k))).re := by
      have ha : |(star (zeta k) * ((remF k z - z) - (remF k (zeta k) - zeta k))).re| ≤
          (1 / 1000 : ℝ) * ‖z - zeta k‖ :=
        (Complex.abs_re_le_norm _).trans
          ((le_of_eq (by rw [norm_mul, norm_star_zeta, one_mul])).trans hrem0)
      linarith [neg_abs_le (star (zeta k) * ((remF k z - z) - (remF k (zeta k) - zeta k))).re,
        hdz_tiny, rad_pos k]
    linarith [rad_pos k]
  -- Now `exp(-7.5 m) < ‖uFn k z‖ < exp(-4.5 m)`, giving `|coordT k (riemannF z)| ≤ 2 * wid k`.
  rw [coordT_riemannF_eq k hz]
  have hdz_neck : ‖z - zeta k‖ ≤ (1 / 100 : ℝ) * wid k := by
    have hn := norm_z_sub_zeta_le_uFn k z
    have hd1 : del k ≤ Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [idx_pos k])
    have he1 : 2 * Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) ≤ (1 / 100 : ℝ) * wid k := by
      unfold wid
      rw [mul_div_assoc', le_div_iff₀ (idx_pos k)]
      unfold rad
      rw [show 2 * Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) * (idx k : ℝ) =
        (2 * (idx k : ℝ) * Real.exp (-2 * (idx k : ℝ))) *
          Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) * Real.exp (-2 * (idx k : ℝ)) by
          calc 2 * Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) * (idx k : ℝ)
              = 2 * (idx k : ℝ) * (Real.exp (-2 * (idx k : ℝ)) *
                  (Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) * Real.exp (-2 * (idx k : ℝ)))) := by
                rw [← Real.exp_add, ← Real.exp_add]
                rw [show -2 * (idx k : ℝ) + (-(1 / 2 : ℝ) * (idx k : ℝ) + -2 * (idx k : ℝ)) =
                  -(9 / 2 : ℝ) * (idx k : ℝ) by ring]; ring
            _ = _ := by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have ha := m_mul_exp_neg_two_le k
      have hb : Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ)) ≤ Real.exp (-10) :=
        Real.exp_le_exp.mpr (by linarith [idx_ge k])
      calc 2 * (idx k : ℝ) * Real.exp (-2 * (idx k : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * (idx k : ℝ))
          ≤ (2 / 1000 : ℝ) * (1 / 1000 : ℝ) :=
            mul_le_mul (by linarith) (hb.trans exp_neg_ten_le) (by positivity) (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    linarith
  have ht1 : |(star (zeta k) * phi k z).im| ≤ (17 / 10 : ℝ) * wid k := by
    unfold phi
    rw [← mul_assoc, star_zeta_mul_zeta, one_mul, add_im,
      Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.log_im]
    have harg : |Complex.arg ((2 : ℂ) / uFn k z)| ≤ (16 / 10 : ℝ) :=
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (re_pos_div_pos two_pos (re_uFn_pos k hz)))).le.trans
        (by linarith [Real.pi_lt_d2])
    have hbulb : (rad k / 4) * |(((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))).im| ≤
        (1 / 10 : ℝ) * wid k := by
      have him := (Complex.abs_im_le_norm (((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ)))).trans_eq
        (norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k) (re_uFn_pos k hz)))
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (del_pos k)] at him
      have hsq : Real.sqrt (del k / ‖uFn k z‖) ≤ Real.exp (-2 * (idx k : ℝ)) := by
        have hq : del k / ‖uFn k z‖ ≤ Real.exp (-4 * (idx k : ℝ)) := by
          calc del k / ‖uFn k z‖ ≤ del k / Real.exp (-(15 / 2 : ℝ) * (idx k : ℝ)) :=
                div_le_div_of_nonneg_left (del_pos k).le (Real.exp_pos _) hu_gt.le
            _ = Real.exp (-(9 / 2 : ℝ) * (idx k : ℝ)) := by
                unfold del; rw [← Real.exp_sub]; congr 1; ring
            _ ≤ Real.exp (-4 * (idx k : ℝ)) := Real.exp_le_exp.mpr (by linarith [idx_pos k])
        refine (Real.sqrt_le_sqrt hq).trans ?_
        refine le_of_eq ?_; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      unfold wid; rw [mul_div_assoc', le_div_iff₀ (idx_pos k)]
      calc rad k / 4 * |(((del k : ℂ) / uFn k z) ^ ((1 / 2 : ℂ))).im| * (idx k : ℝ)
          ≤ rad k / 4 * ((idx k : ℝ) * Real.exp (-2 * (idx k : ℝ))) := by
            have := mul_le_mul_of_nonneg_left (him.trans hsq)
              (show 0 ≤ rad k / 4 * (idx k : ℝ) by positivity)
            linarith
        _ ≤ rad k / 4 * (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (m_mul_exp_neg_two_le k) (by positivity)
        _ ≤ (1 / 10 : ℝ) * rad k := by linarith [rad_pos k]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (wid_pos k),
      abs_of_pos (show 0 < rad k / 4 by positivity)]
    linarith [mul_le_mul_of_nonneg_left harg (wid_pos k).le]
  have ht2 : |(star (zeta k) * (z - zeta k)).im| ≤ (1 / 100 : ℝ) * wid k :=
    (Complex.abs_im_le_norm _).trans (by rw [norm_mul, norm_star_zeta, one_mul]; exact hdz_neck)
  have ht3 : |(star (zeta k) *
      ((remF k z - z) - (remF k (zeta k) - zeta k))).im| ≤ (1 / 100 : ℝ) * wid k :=
    (Complex.abs_im_le_norm _).trans
      (by rw [norm_mul, norm_star_zeta, one_mul]
          exact hrem0.trans (by linarith [wid_pos k]))
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    (by linarith [wid_pos k])

private lemma volume_ball_ge_sq (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R ^ 2) ≤ volume (ball c R) := by
  let box : Set (ℝ × ℝ) := Ioo (c.re - R / 2) (c.re + R / 2) ×ˢ
    Ioo (c.im - R / 2) (c.im + R / 2)
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hsub : Complex.equivRealProd ⁻¹' box ⊆ ball c R := fun z hz => by
    rcases hz with ⟨hre, him⟩
    change z.re ∈ Ioo _ _ at hre
    change z.im ∈ Ioo _ _ at him
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 < R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im]
      have h1 : (z.re - c.re) ^ 2 < (R / 2) ^ 2 := by nlinarith [hre.1, hre.2]
      have h2 : (z.im - c.im) ^ 2 < (R / 2) ^ 2 := by nlinarith [him.1, him.2]
      nlinarith
    nlinarith [norm_nonneg (z - c)]
  have hmeas : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo
  calc ENNReal.ofReal (R ^ 2)
      = ENNReal.ofReal R * ENNReal.ofReal R := by rw [sq, ENNReal.ofReal_mul hR.le]
    _ = volume box := by
        dsimp [box]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        ring_nf
    _ = volume (Complex.equivRealProd ⁻¹' box) :=
        (hmp.measure_preimage hmeas.nullMeasurableSet).symm
    _ ≤ volume (ball c R) := measure_mono hsub

private lemma volume_rotRect_le (k : ℕ) {a b h : ℝ} (hab : a ≤ b) (_hh : 0 ≤ h) :
    volume {y : ℂ | a ≤ coordS k y ∧ coordS k y ≤ b ∧ |coordT k y| ≤ h} ≤
      ENNReal.ofReal ((b - a) * (2 * h)) := by
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w => star (zeta k) * w
      invFun := fun w => zeta k * w
      left_inv := fun w => by dsimp only; rw [← mul_assoc, zeta_mul_star_zeta, one_mul]
      right_inv := fun w => by dsimp only; rw [← mul_assoc, star_zeta_mul_zeta, one_mul]
      map_add' := fun u v => mul_add _ u v
      map_smul' := fun r u => by simp [Complex.real_smul]; ring
      norm_map' := fun u => by
        change ‖star (zeta k) * u‖ = ‖u‖; rw [norm_mul, norm_star_zeta, one_mul] }
  let φ : ℂ → ℂ := fun y => rot (y - basePt k)
  have hmp_rot : MeasurePreserving rot volume volume := rot.measurePreserving
  have hmp_sub : MeasurePreserving (fun y : ℂ => y - basePt k) volume volume :=
    measurePreserving_sub_right volume (basePt k)
  have hmp : MeasurePreserving φ volume volume := hmp_rot.comp hmp_sub
  let rect : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-h) h
  have hsub : {y : ℂ | a ≤ coordS k y ∧ coordS k y ≤ b ∧ |coordT k y| ≤ h} ⊆
      φ ⁻¹' (Complex.equivRealProd ⁻¹' rect) := fun y ⟨h1, h2, h3⟩ =>
    ⟨⟨h1, h2⟩, abs_le.mp h3⟩
  have hm1 : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hm2 : MeasurableSet (Complex.equivRealProd ⁻¹' rect) :=
    Complex.equivRealProdCLM.continuous.measurable hm1
  calc volume {y : ℂ | a ≤ coordS k y ∧ coordS k y ≤ b ∧ |coordT k y| ≤ h}
      ≤ volume (φ ⁻¹' (Complex.equivRealProd ⁻¹' rect)) := measure_mono hsub
    _ = volume (Complex.equivRealProd ⁻¹' rect) := hmp.measure_preimage hm2.nullMeasurableSet
    _ = volume rect :=
        Complex.volume_preserving_equiv_real_prod.measure_preimage hm1.nullMeasurableSet
    _ = ENNReal.ofReal ((b - a) * (2 * h)) := by
        dsimp [rect]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), show h - -h = 2 * h by ring]

private lemma coordS_zMid_bounds (k : ℕ) :
    (59 / 10 : ℝ) * rad k ≤ coordS k (riemannF (zMid k)) ∧
      coordS k (riemannF (zMid k)) ≤ (61 / 10 : ℝ) * rad k := by
  have hmc : zMid k ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (zMid_mem k)
  rw [coordS_riemannF_eq k hmc]
  set s : ℝ := Real.exp (-6 * (idx k : ℝ))
  have hum : uFn k (zMid k) = ((del k + s : ℝ) : ℂ) := by
    unfold zMid; rw [uFn_radial]; dsimp only [s]; congr 1; ring
  have hds : del k ≤ s := Real.exp_le_exp.mpr (by linarith [idx_pos k])
  have h1_lo : 6 * rad k ≤ (star (zeta k) * phi k (zMid k)).re := by
    unfold phi
    rw [← mul_assoc, star_zeta_mul_zeta, one_mul, hum, add_re,
      Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.log_re, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlg : 6 * (idx k : ℝ) ≤ Real.log (2 / (del k + s)) := by
      calc 6 * (idx k : ℝ) = Real.log (2 / (2 * s)) := by
            have hs0 : s ≠ 0 := by dsimp only [s]; positivity
            rw [show (2 : ℝ) / (2 * s) = s⁻¹ by field_simp [hs0]]
            dsimp only [s]; rw [Real.log_inv, Real.log_exp]; ring
        _ ≤ Real.log (2 / (del k + s)) :=
            Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith))
    have hbulb : 0 ≤ (((del k : ℂ) / ((del k + s : ℝ) : ℂ)) ^ ((1 / 2 : ℂ))).re :=
      re_half_cpow_nonneg (re_pos_div_pos (del_pos k) (by rw [ofReal_re]; positivity))
    have hwm : wid k * (6 * (idx k : ℝ)) = 6 * rad k := by
      unfold wid; field_simp [(idx_pos k).ne']
    linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
      mul_nonneg (show 0 ≤ rad k / 4 by positivity) hbulb]
  have h1_hi : (star (zeta k) * phi k (zMid k)).re ≤ (608 / 100 : ℝ) * rad k := by
    unfold phi
    rw [← mul_assoc, star_zeta_mul_zeta, one_mul, hum, add_re,
      Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.log_re, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlg : Real.log (2 / (del k + s)) ≤ 6 * (idx k : ℝ) + 1 := by
      calc Real.log (2 / (del k + s)) ≤ Real.log (2 / s) :=
            Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith [del_pos k]))
        _ = Real.log 2 + 6 * (idx k : ℝ) := by
            rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
        _ ≤ 6 * (idx k : ℝ) + 1 := by
            linarith [(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]
    have hbulb : (((del k : ℂ) / ((del k + s : ℝ) : ℂ)) ^ ((1 / 2 : ℂ))).re ≤ (1 / 25 : ℝ) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_half_cpow_of_re_pos (re_pos_div_pos (del_pos k)
        (by rw [ofReal_re]; positivity)),
        norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (del_pos k), abs_of_pos (by positivity)]
      have hq : del k / (del k + s) ≤ Real.exp (-20) := by
        calc del k / (del k + s) ≤ del k / s :=
              div_le_div_of_nonneg_left (del_pos k).le (by positivity) (by linarith [del_pos k])
          _ = Real.exp (-6 * (idx k : ℝ)) := by
              unfold del; dsimp only [s]; rw [← Real.exp_sub]; ring_nf
          _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by linarith [idx_ge k])
      exact (Real.sqrt_le_sqrt (hq.trans exp_neg_twenty_le)).trans
        (by rw [Real.sqrt_le_iff]; norm_num)
    have hwm : wid k * (6 * (idx k : ℝ) + 1) = 6 * rad k + wid k := by
      unfold wid; field_simp [(idx_pos k).ne']
    linarith [mul_le_mul_of_nonneg_left hlg (wid_pos k).le,
      mul_le_mul_of_nonneg_left hbulb (show 0 ≤ rad k / 4 by positivity),
      wid_le_rad_div_20 k, rad_pos k]
  have hs_small : s ≤ (1 / 100 : ℝ) * rad k := by
    dsimp only [s]; unfold rad
    rw [show -6 * (idx k : ℝ) = -4 * (idx k : ℝ) + (-2 * (idx k : ℝ)) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr (by linarith [idx_ge k])).trans
      (exp_neg_ten_le.trans (by norm_num))
  have hdz : ‖zMid k - zeta k‖ = s := by
    unfold zMid
    rw [show zeta k * ((1 - s : ℝ) : ℂ) - zeta k = zeta k * (-(s : ℂ)) by push_cast; ring,
      norm_mul, norm_zeta, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have h2 : |(star (zeta k) * (zMid k - zeta k)).re| ≤ (1 / 100 : ℝ) * rad k :=
    (Complex.abs_re_le_norm _).trans
      (by rw [norm_mul, norm_star_zeta, one_mul, hdz]; exact hs_small)
  have h3 : |(star (zeta k) *
      ((remF k (zMid k) - zMid k) - (remF k (zeta k) - zeta k))).re| ≤
      (1 / 100 : ℝ) * rad k :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_star_zeta, one_mul]
      exact (remF_err_near_zeta k hmc (by rw [hdz]; linarith [rad_pos k])).trans
        (by rw [hdz]; linarith [rad_pos k]))
  rw [abs_le] at h2 h3
  constructor <;> linarith [rad_pos k]

private lemma volume_small_innerBall_le (k : ℕ) :
    volume (OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (rad k)) ≤
      ENNReal.ofReal (10 * rad k ^ 2 / (idx k : ℝ)) := by
  have hsub : OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (rad k) ⊆
      {y : ℂ | (48 / 10 : ℝ) * rad k ≤ coordS k y ∧ coordS k y ≤ (72 / 10 : ℝ) * rad k ∧
        |coordT k y| ≤ 2 * wid k} := fun y hy => by
    obtain ⟨⟨z, hz, rfl⟩, hball⟩ := innerBall_subset_euclidBall _ _ _ hy
    have hd : ‖riemannF z - riemannF (zMid k)‖ < rad k := by
      simpa [mem_ball, dist_eq_norm] using hball
    have hdiff := (coordS_sub_le k (riemannF z) (riemannF (zMid k))).trans hd.le
    rw [abs_le] at hdiff
    have hmid := coordS_zMid_bounds k
    have hs1 : (48 / 10 : ℝ) * rad k ≤ coordS k (riemannF z) := by linarith [rad_pos k]
    have hs2 : coordS k (riemannF z) ≤ (72 / 10 : ℝ) * rad k := by linarith [rad_pos k]
    exact ⟨hs1, hs2, neck_localize k (ball_subset_closedBall hz)
      (hd.trans (by linarith [rad_pos k])) hs1 hs2⟩
  refine (measure_mono hsub).trans ((volume_rotRect_le k (by linarith [rad_pos k])
    (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  unfold wid
  rw [show ((72 / 10 : ℝ) * rad k - (48 / 10 : ℝ) * rad k) * (2 * (2 * (rad k / (idx k : ℝ)))) =
    (48 / 5 : ℝ) * (rad k ^ 2 / (idx k : ℝ)) by ring,
    show 10 * rad k ^ 2 / (idx k : ℝ) = 10 * (rad k ^ 2 / (idx k : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## Section 7: Refutation of volume doubling and uniform Poincaré inequality -/

private lemma not_hasVolumeDoubling_mushroomDomain :
    ¬ OMA.S_mo_337084.HasVolumeDoubling mushroomDomain := by
  rintro ⟨C, hC, hvd⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 4 * 1000000)
  have hx : riemannF (zMid k) ∈ closure mushroomDomain :=
    subset_closure ⟨zMid k, zMid_mem k, rfl⟩
  have hr : 0 < rad k := rad_pos k
  have h1 := hvd _ hx (rad k) hr
  have h2 := hvd _ hx (2 * rad k) (by positivity)
  have h3 := hvd _ hx (4 * rad k) (by positivity)
  have h4 := hvd _ hx (8 * rad k) (by positivity)
  rw [show 2 * (2 * rad k) = 4 * rad k by ring] at h2
  rw [show 2 * (4 * rad k) = 8 * rad k by ring] at h3
  rw [show 2 * (8 * rad k) = 16 * rad k by ring] at h4
  have hbig : ENNReal.ofReal (((4 / 1000 : ℝ) * rad k) ^ 2) ≤
      volume (OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k)) :=
    (volume_ball_ge_sq (riemannF (zCap k)) (by positivity)).trans
      (measure_mono (capBall_subset_innerBall k))
  have hiter : volume (OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k)) ≤
      ENNReal.ofReal (C ^ 4 * (10 * rad k ^ 2 / (idx k : ℝ))) := by
    have hc0 : 0 ≤ C := hC.le
    calc volume (OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k))
        ≤ ENNReal.ofReal C * (ENNReal.ofReal C * (ENNReal.ofReal C *
            (ENNReal.ofReal C * ENNReal.ofReal (10 * rad k ^ 2 / (idx k : ℝ))))) :=
          h4.trans (mul_le_mul_right (h3.trans (mul_le_mul_right
            (h2.trans (mul_le_mul_right
              (h1.trans (mul_le_mul_right (volume_small_innerBall_le k) _)) _)) _)) _)
      _ = ENNReal.ofReal (C ^ 4 * (10 * rad k ^ 2 / (idx k : ℝ))) := by
          simp only [← mul_assoc, ← ENNReal.ofReal_mul hc0,
            show C * C * C * C = C ^ 4 by ring]
  have hreal : ((4 / 1000 : ℝ) * rad k) ^ 2 ≤ C ^ 4 * (10 * rad k ^ 2 / (idx k : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hbig.trans hiter)
  have hpos_sq : 0 < rad k ^ 2 := sq_pos_of_pos hr
  rw [mul_pow, show C ^ 4 * (10 * rad k ^ 2 / (idx k : ℝ)) =
    (10 * C ^ 4 / (idx k : ℝ)) * rad k ^ 2 by ring] at hreal
  have hcanc : (4 / 1000 : ℝ) ^ 2 ≤ 10 * C ^ 4 / (idx k : ℝ) :=
    le_of_mul_le_mul_right hreal hpos_sq
  rw [le_div_iff₀ (idx_pos k)] at hcanc
  have hkm : (k : ℝ) ≤ (idx k : ℝ) := by unfold idx; push_cast; linarith
  linarith

private lemma not_hasUniformPoincare_mushroomDomain :
    ¬ OMA.S_mo_337084.HasUniformPoincare mushroomDomain := by
  rintro ⟨P₀, hP₀, hpi⟩
  -- Uniform bound on the derivative of `Real.smoothTransition` on `[0, 1]`.
  have hst_c1 : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hcd : Continuous (deriv Real.smoothTransition) :=
    hst_c1.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcd.continuousOn
  set K : ℝ := max M 1
  have hK : 1 ≤ K := le_max_right _ _
  have hst_deriv : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K := fun t => by
    by_cases h0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith
    · by_cases h1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const, abs_zero]; linarith
      · exact (Real.norm_eq_abs _ ▸ hM t ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  have hst_supp : ∀ t : ℝ, t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0 := fun t ht => by
    rcases ht with h0 | h1
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨k, hk⟩ := exists_nat_gt (P₀ * K ^ 2 * 200000000)
  set B : Set ℂ := OMA.S_mo_337084.innerBall mushroomDomain (riemannF (zMid k)) (16 * rad k)
  have hB_open : IsOpen B := isOpen_innerBall isOpen_mushroomDomain _ _
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne)
      (measure_mono ((innerBall_subset_euclidBall _ _ _).trans inter_subset_right))
  let L : ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (zeta k)))
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun w => by
    simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.mul_apply', one_mul]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star_zeta, one_mul])
  let g : ℂ → ℝ := fun y => (coordS k y - 5 * rad k) / (2 * rad k)
  have hg_eq : ∀ y : ℂ, g y = (2 * rad k)⁻¹ * (L y - (L (basePt k) + 5 * rad k)) := fun y => by
    dsimp [g, coordS, L]
    rw [mul_sub, sub_re, div_eq_inv_mul]; ring
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [show g = fun y => (2 * rad k)⁻¹ * (L y - (L (basePt k) + 5 * rad k)) from funext hg_eq]
    exact contDiff_const.mul (L.contDiff.sub contDiff_const)
  let u : ℂ → ℝ := fun y => Real.smoothTransition (g y)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := hst_c1.comp hg_smooth
  have hg_fderiv : ∀ y : ℂ, HasFDerivAt g ((2 * rad k)⁻¹ • L) y := fun y => by
    rw [show g = fun w => (2 * rad k)⁻¹ * (L w - (L (basePt k) + 5 * rad k)) from funext hg_eq]
    simpa using ((L.hasFDerivAt (x := y)).sub (hasFDerivAt_const _ y)).const_mul (2 * rad k)⁻¹
  have hu_fderiv : ∀ y : ℂ,
      fderiv ℝ u y = (deriv Real.smoothTransition (g y) * (2 * rad k)⁻¹) • L := fun y => by
    have hd : HasFDerivAt u
        (deriv Real.smoothTransition (g y) • ((2 * rad k)⁻¹ • L)) y :=
      (hst_c1.differentiable (by simp) (g y)).hasDerivAt.comp_hasFDerivAt y (hg_fderiv y)
    rw [hd.fderiv, smul_smul]
  have hu_grad_le : ∀ y : ℂ, ‖fderiv ℝ u y‖ ≤ K / (2 * rad k) := fun y => by
    rw [hu_fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos two_pos (rad_pos k)))]
    calc |deriv Real.smoothTransition (g y)| * (2 * rad k)⁻¹ * ‖L‖
        ≤ |deriv Real.smoothTransition (g y)| * (2 * rad k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hL_norm (by positivity)
      _ ≤ K * (2 * rad k)⁻¹ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (hst_deriv (g y)) (by positivity)
      _ = K / (2 * rad k) := (div_eq_mul_inv _ _).symm
  have hint_u2 : IntegrableOn (fun y => (u y) ^ 2) B := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hB_fin)
      ((hu_smooth.continuous.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ u y := Real.smoothTransition.nonneg _
    have h1 : u y ≤ 1 := Real.smoothTransition.le_one _
    nlinarith
  have hint_du2 : IntegrableOn (fun y => ‖fderiv ℝ u y‖ ^ 2) B := by
    have hcf : Continuous (fun y : ℂ => ‖fderiv ℝ u y‖ ^ 2) :=
      ((hu_smooth.continuous_fderiv (by simp)).norm).pow 2
    refine Integrable.mono' (integrableOn_const (C := (K / (2 * rad k)) ^ 2) hB_fin)
      hcf.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu_grad_le y) 2
  have hineq := hpi _ (subset_closure ⟨zMid k, zMid_mem k, rfl⟩) (16 * rad k) (by positivity)
    u hu_smooth.contDiffOn hint_u2 hint_du2
  -- Lower bound on the left-hand side uniformly over `ξ ∈ ℝ`.
  have hlhs : (1 / 4 : ℝ) * ((4 / 1000 : ℝ) * rad k) ^ 2 ≤
      ⨅ ξ : ℝ, ∫ y in B, (u y - ξ) ^ 2 := by
    refine le_ciInf fun ξ => ?_
    have hint_ξ : IntegrableOn (fun y => (u y - ξ) ^ 2) B := by
      refine Integrable.mono' (integrableOn_const (C := (1 + |ξ|) ^ 2) hB_fin)
        (((hu_smooth.continuous.sub continuous_const).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h0 : 0 ≤ u y := Real.smoothTransition.nonneg _
      have h1 : u y ≤ 1 := Real.smoothTransition.le_one _
      have habs : |u y - ξ| ≤ 1 + |ξ| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)
      rw [← sq_abs (u y - ξ)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    by_cases hξ : ξ ≤ (1 / 2 : ℝ)
    · -- Use the mushroom cap ball where `u = 1`.
      set Bc := ball (riemannF (zCap k)) ((4 / 1000 : ℝ) * rad k)
      have hsub : Bc ⊆ B := capBall_subset_innerBall k
      have hval : ∀ y ∈ Bc, (1 / 4 : ℝ) ≤ (u y - ξ) ^ 2 := fun y hy => by
        have hcs := (capBall_subset k).2 y hy
        have hu1 : u y = 1 := Real.smoothTransition.one_of_one_le (by
          dsimp only [g]; rw [one_le_div (by positivity)]; linarith [rad_pos k])
        rw [hu1]; nlinarith
      have h1 : ∫ y in Bc, (1 / 4 : ℝ) ≤ ∫ y in Bc, (u y - ξ) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
          (hint_ξ.mono_set hsub) isOpen_ball.measurableSet hval
      have h2 : ∫ y in Bc, (u y - ξ) ^ 2 ≤ ∫ y in B, (u y - ξ) ^ 2 :=
        setIntegral_mono_set hint_ξ (Eventually.of_forall fun _ => sq_nonneg _)
          hsub.eventuallyLE
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have hvol : ((4 / 1000 : ℝ) * rad k) ^ 2 ≤ (volume Bc).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne]
        exact volume_ball_ge_sq _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hvol (by norm_num)).trans (h1.trans h2)
    · -- Use the interior body ball where `u = 0`.
      push Not at hξ
      set Bb := ball (riemannF (zBody k)) ((1 / 10 : ℝ) * rad k)
      have hsub : Bb ⊆ B := bodyBall_subset_innerBall k
      have hval : ∀ y ∈ Bb, (1 / 4 : ℝ) ≤ (u y - ξ) ^ 2 := fun y hy => by
        have hcs := (bodyBall_subset k).2 y hy
        have hu0 : u y = 0 := Real.smoothTransition.zero_of_nonpos (by
          dsimp only [g]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [rad_pos k]) (by positivity))
        rw [hu0]; nlinarith
      have h1 : ∫ y in Bb, (1 / 4 : ℝ) ≤ ∫ y in Bb, (u y - ξ) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
          (hint_ξ.mono_set hsub) isOpen_ball.measurableSet hval
      have h2 : ∫ y in Bb, (u y - ξ) ^ 2 ≤ ∫ y in B, (u y - ξ) ^ 2 :=
        setIntegral_mono_set hint_ξ (Eventually.of_forall fun _ => sq_nonneg _)
          hsub.eventuallyLE
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have hvol : ((4 / 1000 : ℝ) * rad k) ^ 2 ≤ (volume Bb).toReal := by
        have hvb : ((1 / 10 : ℝ) * rad k) ^ 2 ≤ (volume Bb).toReal := by
          rw [← ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne]
          exact volume_ball_ge_sq _ (by positivity)
        have hcmp : ((4 / 1000 : ℝ) * rad k) ^ 2 ≤ ((1 / 10 : ℝ) * rad k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [rad_pos k]) 2
        exact hcmp.trans hvb
      exact (mul_le_mul_of_nonneg_left hvol (by norm_num)).trans (h1.trans h2)
  -- Upper bound on the Dirichlet energy via neck localization.
  set R : Set ℂ := {y : ℂ | 5 * rad k ≤ coordS k y ∧ coordS k y ≤ 7 * rad k ∧
    |coordT k y| ≤ 2 * wid k}
  have hR_meas : MeasurableSet R := by
    have hcS : Continuous (coordS k) := by unfold coordS; fun_prop
    have hcT : Continuous (fun y => |coordT k y|) := by unfold coordT; fun_prop
    exact (isClosed_le continuous_const hcS).measurableSet.inter
      ((isClosed_le hcS continuous_const).measurableSet.inter
        (isClosed_le hcT continuous_const).measurableSet)
  have hR_vol : volume R ≤ ENNReal.ofReal (8 * rad k ^ 2 / (idx k : ℝ)) := by
    refine (volume_rotRect_le k (by linarith [rad_pos k]) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold wid; ring
  have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR_vol
  have hpt : ∀ y ∈ B, ‖fderiv ℝ u y‖ ^ 2 ≤
      R.indicator (fun _ => (K / (2 * rad k)) ^ 2) y := fun y hy => by
    by_cases hmem : 5 * rad k ≤ coordS k y ∧ coordS k y ≤ 7 * rad k
    · have hyR : y ∈ R := by
        obtain ⟨⟨z, hz, rfl⟩, hball⟩ := innerBall_subset_euclidBall _ _ _ hy
        have hd : ‖riemannF z - riemannF (zMid k)‖ < 16 * rad k := by
          simpa [mem_ball, dist_eq_norm] using hball
        exact ⟨hmem.1, hmem.2, neck_localize k (ball_subset_closedBall hz) hd
          (by linarith [hmem.1, rad_pos k]) (by linarith [hmem.2, rad_pos k])⟩
      rw [indicator_of_mem hyR]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu_grad_le y) 2
    · have hzero : deriv Real.smoothTransition (g y) = 0 := by
        apply hst_supp; dsimp only [g]
        by_cases h1 : 5 * rad k ≤ coordS k y
        · have h2 : 7 * rad k < coordS k y := not_le.mp fun h => hmem ⟨h1, h⟩
          exact Or.inr ((one_lt_div (by positivity)).mpr (by linarith))
        · exact Or.inl (div_neg_of_neg_of_pos (by linarith) (by positivity))
      rw [hu_fderiv, hzero, zero_mul, zero_smul, norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) y
  have hdir : ∫ y in B, ‖fderiv ℝ u y‖ ^ 2 ≤
      (K / (2 * rad k)) ^ 2 * (8 * rad k ^ 2 / (idx k : ℝ)) := by
    have hind_int : IntegrableOn (R.indicator fun _ => (K / (2 * rad k)) ^ 2) B :=
      ((integrableOn_const (μ := volume) hR_fin).integrable_indicator hR_meas).integrableOn
    calc ∫ y in B, ‖fderiv ℝ u y‖ ^ 2
        ≤ ∫ y in B, R.indicator (fun _ => (K / (2 * rad k)) ^ 2) y :=
          setIntegral_mono_on hint_du2 hind_int hB_open.measurableSet hpt
      _ ≤ ∫ y in R, (K / (2 * rad k)) ^ 2 := by
          rw [setIntegral_indicator hR_meas]
          exact setIntegral_mono_set (integrableOn_const hR_fin)
            (Eventually.of_forall fun _ => sq_nonneg _) inter_subset_right.eventuallyLE
      _ = (K / (2 * rad k)) ^ 2 * (volume R).toReal := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ (K / (2 * rad k)) ^ 2 * (8 * rad k ^ 2 / (idx k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR_vol).trans
            (ENNReal.toReal_ofReal (by positivity)).le
  have hrhs : P₀ * (16 * rad k) ^ 2 * ∫ y in B, ‖fderiv ℝ u y‖ ^ 2 ≤
      (512 * P₀ * K ^ 2 / (idx k : ℝ)) * rad k ^ 2 := by
    calc P₀ * (16 * rad k) ^ 2 * ∫ y in B, ‖fderiv ℝ u y‖ ^ 2
        ≤ P₀ * (16 * rad k) ^ 2 *
            ((K / (2 * rad k)) ^ 2 * (8 * rad k ^ 2 / (idx k : ℝ))) :=
          mul_le_mul_of_nonneg_left hdir (by positivity)
      _ = (512 * P₀ * K ^ 2 / (idx k : ℝ)) * rad k ^ 2 := by
          have hr0 : rad k ≠ 0 := (rad_pos k).ne'
          field_simp [hr0]; ring
  have hcomb : (1 / 4 : ℝ) * (4 / 1000 : ℝ) ^ 2 * rad k ^ 2 ≤
      (512 * P₀ * K ^ 2 / (idx k : ℝ)) * rad k ^ 2 := by
    have := hlhs.trans (hineq.trans hrhs)
    rwa [mul_pow, ← mul_assoc] at this
  have hcanc : (1 / 4 : ℝ) * (4 / 1000 : ℝ) ^ 2 ≤ 512 * P₀ * K ^ 2 / (idx k : ℝ) :=
    le_of_mul_le_mul_right hcomb (sq_pos_of_pos (rad_pos k))
  rw [le_div_iff₀ (idx_pos k)] at hcanc
  have hkm : (k : ℝ) ≤ (idx k : ℝ) := by unfold idx; push_cast; linarith
  linarith

end MO337084Proof

theorem OMA.solution : type_of% @OMA.S_mo_337084.main :=
  ⟨MO337084Proof.mushroomDomain,
    MO337084Proof.isJordanDomain_mushroomDomain,
    MO337084Proof.isHolderDomain_mushroomDomain,
    MO337084Proof.not_hasVolumeDoubling_mushroomDomain,
    MO337084Proof.not_hasUniformPoincare_mushroomDomain⟩
