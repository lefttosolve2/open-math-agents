-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# The zeros near the center of the even Mellin completion

After removal of the known factor `z²`, an even series becomes
`a + c*w + ∑ bₙ*w^(n+2)` with `w = z²`. The small Taylor remainder makes the
root equation a contraction. The criterion below applies to the bounds for
234446.a1 in the complex second-derivative certificate.
-/

open Set Function Metric
open scoped NNReal ComplexConjugate

namespace LeftToSolve.BSD

noncomputable section

/-- The reduced series after removal of the central factor and the substitution `w = z²`. -/
def reducedCentralSeries (a c : ℂ) (b : ℕ → ℂ) (w : ℂ) : ℂ :=
  a + c * w + ∑' n : ℕ, b n * w ^ (n + 2)

private theorem norm_pow_succ_sub_le (u v : ℂ) {r : ℝ}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (n : ℕ) :
    ‖u ^ (n + 1) - v ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖u - v‖ := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu
  induction n with
  | zero => simp
  | succ n ih =>
    have expand : u ^ (n + 1 + 1) - v ^ (n + 1 + 1) =
        (u ^ (n + 1) - v ^ (n + 1)) * u + v ^ (n + 1) * (u - v) := by
      rw [pow_succ u (n + 1), pow_succ v (n + 1)]
      ring
    have hvpow : ‖v ^ (n + 1)‖ ≤ r ^ (n + 1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hv _
    change ‖u ^ (n + 1 + 1) - v ^ (n + 1 + 1)‖ ≤
      (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * ‖u - v‖
    rw [expand]
    calc
      _ ≤ ‖u ^ (n + 1) - v ^ (n + 1)‖ * ‖u‖ + ‖v ^ (n + 1)‖ * ‖u - v‖ := by
        simpa only [norm_mul] using norm_add_le
          ((u ^ (n + 1) - v ^ (n + 1)) * u) (v ^ (n + 1) * (u - v))
      _ ≤ (((n : ℝ) + 1) * r ^ n * ‖u - v‖) * r + r ^ (n + 1) * ‖u - v‖ :=
        add_le_add (mul_le_mul ih hu (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hvpow (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ r n]; ring

private theorem half_geometric : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
  simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
    hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)

private theorem half_geometric_weights :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n) 6 := by
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hw : (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ n) =
      (fun n : ℕ ↦ ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n) := by
    funext n
    ring
  simpa only [hw, show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 + 2 * 2 = 6 by norm_num] using
    hn.add (half_geometric.mul_left (2 : ℝ))

private def centralTail (b : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, b n * w ^ (n + 2)

private theorem centralTail_zero (b : ℕ → ℂ) : centralTail b 0 = 0 := by
  simp [centralTail, pow_add]

private theorem summable_centralTail {b : ℕ → ℂ} {B : ℝ} (hb : ∀ n, ‖b n‖ ≤ B)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : Summable (fun n : ℕ ↦ b n * w ^ (n + 2)) := by
  have hB : 0 ≤ B := (norm_nonneg (b 0)).trans (hb 0)
  apply (half_geometric.summable.mul_left B).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  have hp : ‖w‖ ^ (n + 2) ≤ (1 / 2 : ℝ) ^ n := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (n + 2) := pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ _ := by
        rw [pow_add]
        apply mul_le_of_le_one_right (by positivity)
        norm_num
  exact mul_le_mul (hb n) hp (by positivity) hB

private theorem centralTail_lipschitz {b : ℕ → ℂ} {B r : ℝ} (hb : ∀ n, ‖b n‖ ≤ B)
    (hr : r ≤ 1 / 2) {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖centralTail b u - centralTail b v‖ ≤ 6 * B * r * ‖u - v‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg u).trans hu
  have hB : 0 ≤ B := (norm_nonneg (b 0)).trans (hb 0)
  simp only [centralTail]
  rw [← (summable_centralTail hb (hu.trans hr)).tsum_sub (summable_centralTail hb (hv.trans hr))]
  have majorant := half_geometric_weights.mul_left (B * r * ‖u - v‖)
  refine (tsum_of_norm_bounded majorant fun n ↦ ?_).trans_eq (by ring)
  rw [← mul_sub, norm_mul]
  have hp : r ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n * r := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr n) hr0
  calc
    _ ≤ B * ((((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * ‖u - v‖) :=
      mul_le_mul (hb n) (norm_pow_succ_sub_le u v hu hv (n + 1)) (norm_nonneg _) hB
    _ ≤ B * ((((n + 1 : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) ^ n * r) * ‖u - v‖) := by
      gcongr
    _ = _ := by push_cast; ring

/-- A small constant term and a bounded tail leave exactly one root of the
reduced series in the closed disk. The root is in its interior. -/
theorem reducedCentralSeries_unique_zero {a c : ℂ} {b : ℕ → ℂ} {B r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 2) (hc : c ≠ 0)
    (hb : ∀ n, ‖b n‖ ≤ B) (hTail : 12 * B * r ≤ ‖c‖)
    (ha : 4 * ‖a‖ ≤ ‖c‖ * r) :
    ∃ w : ℂ, ‖w‖ < r ∧ reducedCentralSeries a c b w = 0 ∧
      ∀ v : ℂ, ‖v‖ ≤ r → reducedCentralSeries a c b v = 0 → v = w := by
  let T : ℂ → ℂ := fun w ↦ -(a + centralTail b w) / c
  let D : Set ℂ := closedBall 0 r
  have hcNorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hLip (u v : ℂ) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖centralTail b u - centralTail b v‖ ≤ (‖c‖ / 2) * ‖u - v‖ :=
    (centralTail_lipschitz hb hr' hu hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hInside (w : ℂ) (hw : ‖w‖ ≤ r) : ‖T w‖ < r := by
    have ht := hLip w 0 hw (by simpa using hr.le)
    rw [centralTail_zero, sub_zero, sub_zero] at ht
    have htr := ht.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    dsimp [T]
    rw [norm_div, norm_neg, div_lt_iff₀ hcNorm]
    have hrPos : 0 < ‖c‖ * r := mul_pos hcNorm hr
    linarith [norm_add_le a (centralTail b w)]
  have hMaps : MapsTo T D D := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    exact (hInside w hw).le
  have hContract : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict T D D) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    have hu := u.property
    have hv := v.property
    change u.val ∈ closedBall (0 : ℂ) r at hu
    change v.val ∈ closedBall (0 : ℂ) r at hv
    rw [mem_closedBall, dist_zero_right] at hu hv
    change dist (T u.val) (T v.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u.val v.val
    have hdiff : T u.val - T v.val = -(centralTail b u.val - centralTail b v.val) / c := by
      unfold T
      ring
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_div, norm_neg, div_le_iff₀ hcNorm]
    refine (hLip u.val v.val hu hv).trans_eq ?_
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hFixed (w : ℂ) : T w = w ↔ reducedCentralSeries a c b w = 0 := by
    rw [show T w = -(a + centralTail b w) / c from rfl, div_eq_iff hc]
    unfold reducedCentralSeries centralTail
    constructor <;> intro h <;> linear_combination -h
  have hZero : (0 : ℂ) ∈ D := mem_closedBall_self hr.le
  obtain ⟨w, hw, hwFixed, -, -⟩ := hContract.exists_fixedPoint'
    isClosed_closedBall.isComplete hMaps hZero (edist_ne_top _ _)
  have hwNorm : ‖w‖ ≤ r := by simpa [D, mem_closedBall, dist_zero_right] using hw
  refine ⟨w, hwFixed.eq ▸ hInside w hwNorm, (hFixed w).mp hwFixed.eq, ?_⟩
  intro v hv hRoot
  have hvD : v ∈ D := by simpa [D, mem_closedBall, dist_zero_right] using hv
  have hvFixed : IsFixedPt (hMaps.restrict T D D) ⟨v, hvD⟩ :=
    Subtype.ext ((hFixed v).mpr hRoot)
  have hwFixed' : IsFixedPt (hMaps.restrict T D D) ⟨w, hw⟩ := Subtype.ext hwFixed.eq
  exact congrArg Subtype.val (hContract.fixedPoint_unique' hvFixed hwFixed')

/-- The completion after the exact central zero and the odd coefficients have been removed. -/
def evenCentralSeries (a c : ℂ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * reducedCentralSeries a c b (z ^ 2)

private theorem reducedCentralSeries_zero (a c : ℂ) (b : ℕ → ℂ) :
    reducedCentralSeries a c b 0 = a := by
  simp [reducedCentralSeries, pow_add]

private theorem reducedCentralSeries_conj (a c : ℝ) (b : ℕ → ℝ) (w : ℂ) :
    reducedCentralSeries a c (fun n ↦ (b n : ℂ)) (conj w) =
      conj (reducedCentralSeries a c (fun n ↦ (b n : ℂ)) w) := by
  simp [reducedCentralSeries, Complex.conj_tsum]

/-- For real coefficients the unique squared displacement is real. Its sign
is opposite to that of the quadratic coefficient. -/
theorem evenCentralSeries_classify_real {a c B r : ℝ} {b : ℕ → ℝ}
    (hr : 0 < r) (hrHalf : r ^ 2 ≤ 1 / 2) (hc : 0 < c)
    (hb : ∀ n, |b n| ≤ B) (hTail : 12 * B * r ^ 2 ≤ c) (ha : 4 * |a| ≤ c * r ^ 2) :
    ∃ u : ℝ, |u| < r ^ 2 ∧ |u| ≤ 2 * |a| / c ∧ (u = 0 ↔ a = 0) ∧
      (0 < u ↔ a < 0) ∧ (u < 0 ↔ 0 < a) ∧
      ∀ z : ℂ, ‖z‖ ≤ r →
        (evenCentralSeries a c (fun n ↦ (b n : ℂ)) z = 0 ↔ z = 0 ∨ z ^ 2 = (u : ℂ)) := by
  let β : ℕ → ℂ := fun n ↦ (b n : ℂ)
  have hbNorm (n : ℕ) : ‖β n‖ ≤ B := by simpa [β, Real.norm_eq_abs] using hb n
  have hcNorm : ‖(c : ℂ)‖ = c := by simp [Real.norm_eq_abs, abs_of_pos hc]
  obtain ⟨w, hw, hwRoot, hUnique⟩ :=
    reducedCentralSeries_unique_zero (a := (a : ℂ)) (c := (c : ℂ)) (b := β)
      (sq_pos_of_pos hr) hrHalf (Complex.ofReal_ne_zero.mpr hc.ne') hbNorm
      (by rwa [hcNorm])
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] using ha)
  have hConjRoot : reducedCentralSeries a c β (conj w) = 0 := by
    rw [reducedCentralSeries_conj a c b w, hwRoot, map_zero]
  have hwReal : (w.re : ℂ) = w :=
    Complex.conj_eq_iff_re.mp <|
      hUnique (conj w) (by simpa only [Complex.norm_conj] using hw.le) hConjRoot
  have hwNorm : ‖w‖ = |w.re| := by
    conv_lhs => rw [← hwReal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h0 : ‖(0 : ℂ)‖ ≤ r ^ 2 := by simpa only [norm_zero] using sq_nonneg r
  have hDiff := centralTail_lipschitz hbNorm hrHalf hw.le h0
  rw [centralTail_zero, sub_zero, sub_zero, hwNorm] at hDiff
  have hAbsTail : |(centralTail β w).re| ≤ c / 2 * |w.re| :=
    (Complex.abs_re_le_norm _).trans (hDiff.trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  have hEquation : a + c * w.re + (centralTail β w).re = 0 := by
    have he := congrArg Complex.re hwRoot
    change ((a : ℂ) + (c : ℂ) * w + centralTail β w).re = (0 : ℂ).re at he
    simpa [Complex.add_re, Complex.mul_re] using he
  have hSize : |w.re| ≤ 2 * |a| / c := by
    have hcw : c * w.re = -a - (centralTail β w).re := by linarith
    have hi : |c * w.re| ≤ |a| + |(centralTail β w).re| := by
      rw [hcw]
      calc
        _ ≤ |-a - 0| + |0 - (centralTail β w).re| := abs_sub_le _ _ _
        _ = _ := by simp
    rw [abs_mul, abs_of_pos hc] at hi
    apply (le_div_iff₀ hc).mpr
    linarith
  have hVanishing : w.re = 0 ↔ a = 0 := by
    constructor
    · intro h
      have hw0 : w = 0 := by rw [← hwReal, h, Complex.ofReal_zero]
      rw [hw0, reducedCentralSeries_zero] at hwRoot
      exact_mod_cast hwRoot
    · intro h
      have hw0 : 0 = w := hUnique 0 h0 (by simp [reducedCentralSeries_zero, h])
      rw [← hw0, Complex.zero_re]
  have hPositive : 0 < w.re ↔ a < 0 := by
    constructor
    · intro h
      have hlow := (abs_le.mp hAbsTail).1
      rw [abs_of_pos h] at hlow
      linarith [mul_pos hc h]
    · intro h
      by_contra! hnonpos
      have hupp := (abs_le.mp hAbsTail).2
      rw [abs_of_nonpos hnonpos] at hupp
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hnonpos]
  have hNegative : w.re < 0 ↔ 0 < a := by
    constructor
    · intro h
      have hupp := (abs_le.mp hAbsTail).2
      rw [abs_of_neg h] at hupp
      linarith [mul_neg_of_pos_of_neg hc h]
    · intro h
      by_contra! hnonneg
      have hlow := (abs_le.mp hAbsTail).1
      rw [abs_of_nonneg hnonneg] at hlow
      linarith [mul_nonneg hc.le hnonneg]
  refine ⟨w.re, hwNorm ▸ hw, hSize, hVanishing, hPositive, hNegative, ?_⟩
  intro z hz
  unfold evenCentralSeries
  rw [mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), hwReal]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ hwRoot⟩
  apply hUnique _ _ h
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz 2

/-- The explicit Taylor bounds for 234446.a1 fit the real root criterion
on the disk of radius `10⁻¹⁰³`. -/
theorem evenCentralSeries234446_classify {a c : ℝ} {b : ℕ → ℝ}
    (ha : |a| ≤ 39 * 5 / 10 ^ 208) (hc : 1300 / 24 ≤ c)
    (hb : ∀ n, |b n| ≤ 4 * 79 ^ 2 * 78 ^ 2) :
    ∃ u : ℝ, |u| < (1 / 10 ^ 103) ^ 2 ∧ |u| ≤ 2 * |a| / c ∧ (u = 0 ↔ a = 0) ∧
      (0 < u ↔ a < 0) ∧ (u < 0 ↔ 0 < a) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 10 ^ 103 →
        (evenCentralSeries a c (fun n ↦ (b n : ℂ)) z = 0 ↔ z = 0 ∨ z ^ 2 = (u : ℂ)) := by
  set r : ℝ := 1 / 10 ^ 103
  have hr : 0 < r := by unfold r; positivity
  have hrHalf : r ^ 2 ≤ 1 / 2 := by norm_num [r]
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 1300 / 24).trans_le hc
  have hTail : 12 * (4 * 79 ^ 2 * 78 ^ 2) * r ^ 2 ≤ c :=
    (by norm_num [r] : (12 * (4 * 79 ^ 2 * 78 ^ 2) * r ^ 2 : ℝ) ≤ 1300 / 24).trans hc
  have hSmall : 4 * |a| ≤ c * r ^ 2 := calc
    _ ≤ 4 * (39 * 5 / 10 ^ 208) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ ≤ (1300 / 24) * r ^ 2 := by norm_num [r]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  exact evenCentralSeries_classify_real hr hrHalf hcPos hb hTail hSmall

/-- Positive squared displacement gives real roots. Negative squared
displacement gives purely imaginary roots. -/
theorem square_displacement_axes {z : ℂ} {u : ℝ} (h : z ^ 2 = (u : ℂ)) :
    (0 < u → z.im = 0) ∧ (u < 0 → z.re = 0) := by
  have hre : z.re ^ 2 - z.im ^ 2 = u := by
    simpa only [pow_two, Complex.mul_re, Complex.ofReal_re] using congrArg Complex.re h
  have him : z.re * z.im = 0 := by
    have hh := congrArg Complex.im h
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at hh
    linear_combination hh / 2
  obtain hRe | hIm := mul_eq_zero.mp him
  · exact ⟨fun hpos ↦ False.elim (by nlinarith [sq_nonneg z.im]), fun _ ↦ hRe⟩
  · exact ⟨fun _ ↦ hIm, fun hneg ↦ False.elim (by nlinarith [sq_nonneg z.re])⟩

/-- Any noncentral root in the original disk has the tighter displacement
bound `3 × 10⁻¹⁰⁴`. -/
theorem evenCentralSeries234446_noncentral_radius {a c : ℝ} {b : ℕ → ℝ}
    (ha : |a| ≤ 39 * 5 / 10 ^ 208) (hc : 1300 / 24 ≤ c)
    (hb : ∀ n, |b n| ≤ 4 * 79 ^ 2 * 78 ^ 2)
    {z : ℂ} (hDisk : ‖z‖ ≤ 1 / 10 ^ 103) (hnonzero : z ≠ 0)
    (hroot : (evenCentralSeries a c (fun n ↦ (b n : ℂ)) z) = 0) :
    ‖z‖ < 3 / 10 ^ 104 := by
  obtain ⟨u, -, hSize, -, -, -, classify⟩ := evenCentralSeries234446_classify ha hc hb
  have hsq := ((classify z hDisk).mp hroot).resolve_left hnonzero
  have hnorm : ‖z‖ ^ 2 = |u| := by
    simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hsq
  have hBound : ‖z‖ ^ 2 < (3 / 10 ^ 104 : ℝ) ^ 2 := calc
    _ = |u| := hnorm
    _ ≤ 2 * |a| / c := hSize
    _ ≤ 2 * (39 * 5 / 10 ^ 208) / (1300 / 24) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha (by norm_num))
        (by norm_num) hc
    _ < _ := by norm_num
  by_contra! h
  exact (not_le_of_gt hBound) (pow_le_pow_left₀ (by positivity) h 2)

end

end LeftToSolve.BSD
