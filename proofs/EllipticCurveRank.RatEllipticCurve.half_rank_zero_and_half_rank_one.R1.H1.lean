import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1
import Mathlib

/-!
Step `EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R1.H1`: the integer count
family `(k+1) |2 #(rank = r) - #(all)| < 2 #(all)` gives the proportion `1/2` as the height grows.

Argument (an explicit epsilon argument; the constant is manufactured by an Archimedean choice).

Write `x(H) = # {E : heightLE H | E.rank = r}` and `y(H) = # (heightLE H)`, both natural numbers, for
a fixed `r ∈ {0,1}`. Fix `ε > 0` and set `k = floor(2/ε) + 1`, so `2/(k+1) < ε`: by
`Nat.lt_floor_add_one`, `2/ε < floor(2/ε) + 1 < k + 1`, and `ε(k+1) > 2` follows by multiplying by
`ε > 0`.

The core at this `k` gives `N` with `(k+1) |2x - y| < 2y` for all `H >= N`. Two consequences:

* `y > 0` for `H >= N`: the left side is `>= 0`, so `0 < 2y`; in particular the proportion is a
  genuine ratio and no division by zero occurs;
* casting to the reals and dividing by `k + 1 > 0`, then by `y > 0`:

      |2 x/y - 1| < 2/(k+1);

  the left side is `|2 (x/y - 1/2)| = 2 |x/y - 1/2|`, so

      |x(H)/y(H) - 1/2| < 1/(k+1) <= 2/(k+1) < ε.

Since `ε > 0` was arbitrary, the proportions converge to `1/2`. The core `H2` is left completely
untouched: the arithmetic input stays in the hypothesis and what is proved here is only the
conversion of a fixed-constant integer family into a limit of ratios.
-/

namespace OMA.EllipticRankProportion

open Filter

theorem bridge :
    OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1 := by
  intro hcore r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεpos : (0 : ℝ) < ε := hε
  -- the Archimedean choice of the index: 2 / (k+1) < ε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 / ((k : ℝ) + 1) < ε := by
    refine ⟨⌊2 / ε⌋₊ + 1, ?_⟩
    push_cast
    have h1 : 2 / ε < ((⌊2 / ε⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one _
    have hpos : (0 : ℝ) < ((⌊2 / ε⌋₊ : ℝ) + 1) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [mul_lt_mul_of_pos_left h1 hεpos, mul_div_cancel₀ (2 : ℝ) hεpos.ne']
  obtain ⟨N, hN⟩ := hcore r hr k
  refine ⟨max N 1, fun H hH => ?_⟩
  have hHN : N ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hZ := hN H hHN
  -- the core, cast to the reals
  have hR : ((k : ℝ) + 1) *
      |2 * (({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℝ) -
        ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ)| <
      2 * ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) := by
    have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) *
        ((|2 * (((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℕ) : ℤ)) -
          1 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)| : ℤ) : ℝ) <
        ((2 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    rw [Int.cast_abs] at hcast
    push_cast at hcast
    simpa using hcast
  -- the denominator is positive
  have hypos : (0 : ℝ) < ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) := by
    nlinarith [abs_nonneg (2 * (({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℝ) -
      ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ)), hR, hkpos]
  -- divide by (k+1), then by y
  have hA : |2 * (({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℝ) -
      ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ)| <
      2 * ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos]
    nlinarith [hR]
  have hB : |2 * (({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℝ) -
      ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ)| /
      ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) <
      (2 * ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) / ((k : ℝ) + 1)) /
        ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) :=
    (div_lt_div_iff_of_pos_right hypos).2 hA
  have hC : (2 * ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) / ((k : ℝ) + 1)) /
      ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) = 2 / ((k : ℝ) + 1) := by
    field_simp
  rw [hC] at hB
  -- write the proportion as x/y and identify the two sides
  set x : ℝ := ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℕ) : ℝ) with hxdef
  set y : ℝ := (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℝ) with hydef
  have hsplit : 2 * (x / y) - 1 = (2 * x - y) / y := by
    field_simp
  have htwo : |2 * (x / y) - 1| = 2 * |x / y - 1/2| := by
    rw [show (2 : ℝ) * (x / y) - 1 = 2 * (x / y - 1/2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs : |x / y - 1/2| < ε := by
    have hlt : 2 * |x / y - 1/2| < 2 / ((k : ℝ) + 1) := by
      rw [← htwo, hsplit, abs_div, abs_of_pos hypos]
      exact hB
    have hhalf : |x / y - 1/2| < 1 / ((k : ℝ) + 1) := by
      have hrew : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      rw [hrew] at hlt
      exact lt_of_mul_lt_mul_left hlt (by norm_num : (0 : ℝ) ≤ 2)
    have hle : 1 / ((k : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) :=
      (div_le_div_iff_of_pos_right hkpos).2 (by norm_num)
    linarith [hk]
  rw [Real.dist_eq, hxdef, hydef]
  exact habs

end OMA.EllipticRankProportion

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1 :=
  OMA.EllipticRankProportion.bridge
