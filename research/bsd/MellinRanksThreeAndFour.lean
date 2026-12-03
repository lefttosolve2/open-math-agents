-- SPDX-License-Identifier: Apache-2.0
import SignChangeCertificates

/-!
# Exact Mellin certificates in ranks three and four

The 11197.a1 normalized Fourier kernel has one sign cut. Integer Horner
evaluation with directed rounding bounds the finite portion of the
series on closed intervals. The coefficients through index 385 and a
geometric bound for the infinite remainder certify the three sign
regions. With odd symmetry, the logarithmic sign certificate bounds the
central order by three.

The resulting order-one-or-three dichotomy closes weak BSD for 11197.a1
from its modular data, rank three, and Gross–Zagier–Kolyvagin in order
one. The order-one theorem is an explicit input, as are the rank and
the modular identification. PARI/GP 2.19.1 reproduces the exact conductor,
rank bounds, root number and Fourier data with

```gp
E = ellinit([1,-1,1,-6,0]);
ellglobalred(E)[1]
ellrank(E)
ellrootno(E)
ellan(E,385)
```

For all arithmetic ranks up to three, parity and the analytic-rank-zero-
and-one theorem suffice for the corrected lower moment condition. For
rank four with positive sign, the analytic-rank-zero theorem removes the
constant term, leaving an exact equivalence with a zero quadratic
moment and a nonzero quartic moment.

The Mellin reduction is the repaired R2 from PR #121256. Collective use
of the absolute-convergence and coefficient-bound proofs is checked by
specializing the final theorem to the previously verified arithmetic
lemmas.

[11197.a1](https://www.lmfdb.org/EllipticCurve/Q/11197a1/)
[Gross, Lectures on BSD, Theorem 3.3](https://abel.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=27)
-/

open Complex Filter Finset MeasureTheory Set
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Topology

namespace LeftToSolve.BSD

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

noncomputable def hornerValue (q : ℝ) (c : ℕ → ℤ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | j, n + 1 => (c j : ℝ) + q * hornerValue q c (j + 1) n

/-- Evaluate an integer polynomial on a closed interval using directed rounding. -/
def roundedHorner (scale lo hi : ℤ) (c : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ
  | _, 0 => (0, 0)
  | j, n + 1 =>
    let prev := roundedHorner scale lo hi c (j + 1) n
    let lower := min (lo * prev.1) (hi * prev.1)
    let upper := max (lo * prev.2) (hi * prev.2)
    (scale * c j + lower / scale, scale * c j - (-upper) / scale)

private theorem int_rounding_down {s : ℤ} (hs : 0 < s) (n : ℤ) :
    ((n / s : ℤ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  exact (le_div_iff₀ hs').mpr (by exact_mod_cast Int.ediv_mul_le n hs.ne')

private theorem int_rounding_up {s : ℤ} (hs : 0 < s) (n : ℤ) :
    (n : ℝ) / (s : ℝ) ≤ ((-((-n) / s) : ℤ) : ℝ) := by
  have h := int_rounding_down hs (-n)
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private theorem min_mul_le_middle {a b x z : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * z) (b * z) ≤ x * z := by
  by_cases hz : 0 ≤ z
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hz)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge hz))

private theorem middle_le_max_mul {a b x z : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x * z ≤ max (a * z) (b * z) := by
  by_cases hz : 0 ≤ z
  · exact (mul_le_mul_of_nonneg_right hb hz).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge hz)).trans (le_max_left _ _)

/-- The integer outputs safely bound the scaled polynomial value for
every nonnegative input in the specified interval. -/
theorem roundedHorner_sound {s lo hi : ℤ} (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q)
    (hLo : (lo : ℝ) ≤ (s : ℝ) * q) (hHi : (s : ℝ) * q ≤ (hi : ℝ))
    (c : ℕ → ℤ) (j n : ℕ) :
    ((roundedHorner s lo hi c j n).1 : ℝ) ≤ (s : ℝ) * hornerValue q c j n ∧
    (s : ℝ) * hornerValue q c j n ≤ ((roundedHorner s lo hi c j n).2 : ℝ) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  induction n generalizing j with
  | zero => simp [roundedHorner, hornerValue]
  | succ n ih =>
    let prev := roundedHorner s lo hi c (j + 1) n
    let low := min (lo * prev.1) (hi * prev.1)
    let high := max (lo * prev.2) (hi * prev.2)
    have hPrev := ih (j + 1)
    have hLow₀ : (low : ℝ) ≤ (s : ℝ) * q * (prev.1 : ℝ) := by
      simpa only [low, Int.cast_min, Int.cast_mul] using
        (min_mul_le_middle (z := (prev.1 : ℝ)) hLo hHi)
    have hHigh₀ : (s : ℝ) * q * (prev.2 : ℝ) ≤ (high : ℝ) := by
      simpa only [high, Int.cast_max, Int.cast_mul] using
        (middle_le_max_mul (z := (prev.2 : ℝ)) hLo hHi)
    have hLow : ((low / s : ℤ) : ℝ) ≤ q * (prev.1 : ℝ) :=
      (int_rounding_down hs low).trans <|
        (div_le_iff₀ hs').mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hLow₀)
    have hHigh : q * (prev.2 : ℝ) ≤ ((-((-high) / s) : ℤ) : ℝ) :=
      ((le_div_iff₀ hs').mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hHigh₀)).trans
        (int_rounding_up hs high)
    change ((s * c j + low / s : ℤ) : ℝ) ≤
        (s : ℝ) * ((c j : ℝ) + q * hornerValue q c (j + 1) n) ∧
      (s : ℝ) * ((c j : ℝ) + q * hornerValue q c (j + 1) n) ≤
        ((s * c j - (-high) / s : ℤ) : ℝ)
    constructor
    · push_cast
      calc
        _ ≤ (s : ℝ) * c j + q * (prev.1 : ℝ) := add_le_add_right hLow _
        _ ≤ (s : ℝ) * c j + q * ((s : ℝ) * hornerValue q c (j + 1) n) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hPrev.1 hq) _
        _ = _ := by ring
    · push_cast
      calc
        _ = (s : ℝ) * c j + q * ((s : ℝ) * hornerValue q c (j + 1) n) := by ring
        _ ≤ (s : ℝ) * c j + q * (prev.2 : ℝ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hPrev.2 hq) _
        _ ≤ _ := by exact add_le_add_right (by simpa only [Int.cast_neg] using hHigh) _

theorem hornerValue_eq_sum (q : ℝ) (c : ℕ → ℤ) (j n : ℕ) :
    hornerValue q c j n = ∑ i ∈ range n, (c (j + i) : ℝ) * q ^ i := by
  induction n generalizing j with
  | zero => simp [hornerValue]
  | succ n ih =>
    rw [hornerValue, ih, sum_range_succ', mul_sum, add_comm]
    simp only [Nat.add_zero, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j + 1 + i = j + (i + 1) by omega, pow_succ]
    ring

private noncomputable def slopeMajorant (b : ℝ) (j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * b ^ j

private theorem slopeMajorant_summable {b : ℝ} (hb : ‖b‖ < 1) :
    Summable (slopeMajorant b) := by
  have h :=
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hb).mul_left (2 : ℝ)).add
      (((summable_pow_mul_geometric_of_norm_lt_one 1 hb).mul_left (6 : ℝ)).add
        ((summable_geometric_of_norm_lt_one hb).mul_left (4 : ℝ)))
  refine h.congr ?_
  intro j
  dsimp [slopeMajorant]
  ring

private theorem norm_slopeTerm_le_majorant {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {b q : ℝ} (hq : |q| ≤ b) (j : ℕ) :
    ‖fourierSlopeTerm a q j‖ ≤ slopeMajorant b j := by
  simp only [fourierSlopeTerm, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
  have hj : |(a (j + 2) : ℝ)| ≤ 2 * ((j : ℝ) + 2) := by exact_mod_cast ha (j + 2)
  calc
    _ ≤ (((j : ℝ) + 1) * (2 * ((j : ℝ) + 2))) * b ^ j := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity) (by positivity)
    _ = slopeMajorant b j := by dsimp [slopeMajorant]; ring

/-- The derivative of the normalized Fourier series on any real interval inside the unit disk. -/
theorem normalizedFourier_hasDerivAt_on_disk {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {b q : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hq : q ∈ Ioo (-b) b) :
    HasDerivAt (normalizedFourier a) (∑' j : ℕ, fourierSlopeTerm a q j) q := by
  let g (n : ℕ) (x : ℝ) := (a (n + 1) : ℝ) * x ^ n
  let g' (n : ℕ) (x : ℝ) := (a (n + 1) : ℝ) * n * x ^ (n - 1)
  let u (n : ℕ) := if n = 0 then 0 else slopeMajorant b (n - 1)
  have hMaj := slopeMajorant_summable (b := b) (by simpa only [Real.norm_eq_abs, abs_of_pos hb₀] using hb₁)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using hMaj
  have hg (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (-b) b) :
      HasDerivAt (g n) (g' n x) x := by
    simpa only [g, g', mul_assoc] using (hasDerivAt_pow n x).const_mul (a (n + 1) : ℝ)
  have hBound (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-b) b) : ‖g' n x‖ ≤ u n := by
    have hx' : |x| ≤ b := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    cases n with
    | zero => simp [g', u]
    | succ n =>
      have he : g' (n + 1) x = fourierSlopeTerm a x n := by
        simp only [g', fourierSlopeTerm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      simpa only [u, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, he] using
        norm_slopeTerm_le_majorant ha hx' n
  have hg0 : Summable (fun n ↦ g n 0) := by
    rw [← summable_nat_add_iff 1]
    simp [g, pow_succ]
  have hDeriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected hg hBound
    (show (0 : ℝ) ∈ Ioo (-b) b from ⟨neg_neg_of_pos hb₀, hb₀⟩) hg0 hq
  have hs : Summable (fun n ↦ g' n q) := hu.of_norm_bounded (fun n ↦ hBound n q hq)
  have he : (∑' n, g' n q) = ∑' j : ℕ, fourierSlopeTerm a q j := by
    rw [hs.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, mul_zero, zero_mul, zero_add,
      Nat.cast_succ, Nat.succ_sub_one, fourierSlopeTerm]
    congr 1
    funext j
    ring
  rw [← he]
  exact hDeriv

/-- Coefficients through index 385 of the newform of 11197.a1. -/
def a11197Prefix (j : ℕ) : ℤ :=
    #[0, 1, -1, -3, -1, -2, 3, -5, 3, 6, 2, -4,
    3, -7, 5, 6, -1, -2, -6, -5, 2, 15, 4, -2,
    -9, -1, 7, -9, 5, 0, -6, -4, -5, 12, 2, 10,
    -6, -12, 5, 21, -6, -2, -15, -8, 4, -12, 2, -10,
    3, 18, 1, 6, 7, -2, 9, 8, -15, 15, 0, -4,
    -6, -1, 4, -30, 7, 14, -12, -12, 2, 6, -10, 8,
    18, -10, 12, 3, 5, 20, -21, -12, 2, 9, 2, -9,
    -15, 4, 8, 0, -12, 9, 12, 35, 2, 12, 10, 10,
    15, -10, -18, -24, 1, -10, -6, -6, -21, -30, 2, 0,
    9, 4, -8, 36, 5, 4, -15, 4, 0, -42, 4, 10,
    18, 5, 1, 6, 4, 12, 30, -11, 3, 24, -14, 1,
    -12, 25, 12, 18, -6, 9, -6, -21, -10, 30, -8, 28,
    -6, 0, 10, -54, 12, 17, -3, 2, -15, -12, -20, 8,
    -21, -4, 12, 6, 10, 10, -9, -1, 2, -24, 9, 19,
    45, 36, -4, -30, 8, 0, 0, 5, 4, 12, -9, -26,
    12, -15, -35, 3, -6, 24, -12, 8, 10, 45, -10, 10,
    -21, 14, 10, -42, -18, 0, 24, -7, -3, 36, 10, 0,
    -6, 4, 6, -12, 7, 20, 30, -5, 2, -24, 0, 16,
    -27, 20, -4, 30, -8, 14, -36, 4, 25, -6, -4, -13,
    -15, -2, -4, -60, 0, -11, 42, 20, 4, 36, -10, 30,
    -6, -18, -5, 0, 1, -36, -6, 35, -12, 27, -12, 21,
    30, 8, 11, -12, -17, -21, -24, 60, -14, 0, -1, 0,
    36, 4, -25, -27, 12, -28, -18, -18, 2, -105, -9, 4,
    -6, 17, 21, -24, 30, 6, -30, 7, -8, -30, -28, 10,
    -30, -13, 0, 30, 10, 6, 54, 8, -36, 36, -17, 14,
    -3, 40, -2, 30, 5, 2, 12, 15, -20, 18, -8, -7,
    63, 18, 4, 60, 12, 18, -6, 0, -14, 0, -10, 10,
    -9, 7, 1, -12, -6, 50, 24, 3, 9, -72, -19, 24,
    -15, -32, -36, -12, -4, 16, 30, -55, -24, -12, 0, 27,
    0, -14, -5, 63, 20, 21, -12, -16, -9, -30, 26, 15,
    -36, 6, 15, -15, -35, 20, -3, 4, 2, -12, -24, 10,
    -12, 6, -8, -36, -30, 0, -45, -10, -10, 33, -10, -4,
    -9, -40][j]?.getD 0

private def valueCoefficients (a : ℕ → ℤ) (j : ℕ) : ℤ := a (j + 1)
private def slopeCoefficients (a : ℕ → ℤ) (j : ℕ) : ℤ := ((j : ℤ) + 1) * a (j + 2)

/- A bound for the derivative prefix on the first interval. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem first_slope_certificate :
    (roundedHorner 1000 0 500 (slopeCoefficients a11197Prefix) 0 384).2 ≤ -1000 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem middle_value_certificate (i : Fin 4) :
    (roundedHorner 1000 (500 + (i.val : ℤ) * 100) (500 + ((i.val : ℤ) + 1) * 100)
      (valueCoefficients a11197Prefix) 0 384).2 ≤ -350 := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem last_slope_certificate (i : Fin 4) :
    4000 ≤ (roundedHorner 1000 (850 + (i.val : ℤ) * 25) (850 + ((i.val : ℤ) + 1) * 25)
      (slopeCoefficients a11197Prefix) 0 384).1 := by
  revert i
  decide +kernel

private noncomputable def majorant (j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * (19 / 20 : ℝ) ^ j

private theorem majorant_step (j : ℕ) (hj : 384 ≤ j) :
    majorant (j + 1) ≤ (24 / 25 : ℝ) * majorant j := by
  have hj' : (384 : ℝ) ≤ j := by exact_mod_cast hj
  have h : (19 / 20 : ℝ) * ((j : ℝ) + 3) ≤ (24 / 25 : ℝ) * ((j : ℝ) + 1) := by linarith
  calc
    _ = (2 * ((j : ℝ) + 2) * (19 / 20 : ℝ) ^ j) * ((19 / 20) * ((j : ℝ) + 3)) := by
      simp only [majorant, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ ≤ (2 * ((j : ℝ) + 2) * (19 / 20 : ℝ) ^ j) * ((24 / 25) * ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp [majorant]; ring

private theorem majorant_tail (n : ℕ) :
    majorant (n + 384) ≤ majorant 384 * (24 / 25 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = majorant ((n + 384) + 1) := rfl
      _ ≤ (24 / 25) * majorant (n + 384) := majorant_step _ (by omega)
      _ ≤ (24 / 25) * (majorant 384 * (24 / 25) ^ n) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private theorem truncation_error {u : ℕ → ℝ} (hU : ∀ j, ‖u j‖ ≤ majorant j) :
    |(∑' j, u j) - ∑ j ∈ range 384, u j| ≤ (1 / 32 : ℝ) := by
  have hGeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25)
    (by norm_num : (24 / 25 : ℝ) < 1)).mul_left (majorant 384)
  have hBound (j : ℕ) : ‖u (j + 384)‖ ≤ majorant 384 * (24 / 25) ^ j :=
    (hU _).trans (majorant_tail j)
  have hNorm := hGeom.of_nonneg_of_le (fun j ↦ norm_nonneg _) hBound
  have hTail := hGeom.of_norm_bounded hBound
  have hSum := (summable_nat_add_iff 384).mp hTail
  have hSize := hNorm.tsum_le_tsum hBound hGeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hSize
  have hSmall : majorant 384 * (1 - (24 / 25 : ℝ))⁻¹ ≤ 1 / 32 := by
    have hBase : (19 / 20 : ℝ) ^ 24 ≤ 59 / 200 := by norm_num
    have hPower : (19 / 20 : ℝ) ^ 384 ≤ (59 / 200 : ℝ) ^ 16 := by
      rw [show 384 = 24 * 16 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hBase _
    have hEq : majorant 384 * (1 - (24 / 25 : ℝ))⁻¹ = 7430500 * (19 / 20 : ℝ) ^ 384 := by
      dsimp [majorant]
      rw [show 2 * ((384 : ℝ) + 1) * (384 + 2) = 297220 by norm_num,
        show (1 - (24 / 25 : ℝ))⁻¹ = 25 by norm_num,
        mul_right_comm (297220 : ℝ) _ (25 : ℝ),
        show (297220 : ℝ) * 25 = 7430500 by norm_num]
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hPower (by norm_num)).trans (by norm_num)
  rw [← hSum.sum_add_tsum_nat_add 384, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hNorm).trans (hSize.trans hSmall)

private theorem norm_value_le_majorant {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {q : ℝ} (hq : |q| ≤ 19 / 20) (j : ℕ) :
    ‖(a (j + 1) : ℝ) * q ^ j‖ ≤ majorant j := by
  simp only [norm_mul, Real.norm_eq_abs, abs_pow]
  have hA : |(a (j + 1) : ℝ)| ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast ha (j + 1)
  have hMon : 2 * ((j : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  exact mul_le_mul (hA.trans hMon) (pow_le_pow_left₀ (abs_nonneg q) hq _)
    (pow_nonneg (abs_nonneg q) _) (by positivity)

private theorem norm_slope_le_majorant {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {q : ℝ} (hq : |q| ≤ 19 / 20) (j : ℕ) :
    ‖fourierSlopeTerm a q j‖ ≤ majorant j := by
  simp only [fourierSlopeTerm, norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
  have hA : |(a (j + 2) : ℝ)| ≤ 2 * ((j : ℝ) + 2) := by exact_mod_cast ha (j + 2)
  calc
    _ ≤ (((j : ℝ) + 1) * (2 * ((j : ℝ) + 2))) * (19 / 20 : ℝ) ^ j :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity))
        (pow_le_pow_left₀ (abs_nonneg q) hq _) (by positivity) (by positivity)
    _ = _ := by dsimp [majorant]; ring

private theorem value_error {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hc : ∀ n < 386, a n = a11197Prefix n) {q : ℝ} (hq : |q| ≤ 19 / 20) :
    |normalizedFourier a q - hornerValue q (valueCoefficients a11197Prefix) 0 384| ≤ 1 / 32 := by
  have h := truncation_error (norm_value_le_majorant ha hq)
  rw [hornerValue_eq_sum]
  have hPoly : (∑ j ∈ range 384, (valueCoefficients a11197Prefix (0 + j) : ℝ) * q ^ j) =
      ∑ j ∈ range 384, (a (j + 1) : ℝ) * q ^ j := by
    apply sum_congr rfl
    intro j hj
    have hj' : j + 1 < 386 := by have := mem_range.mp hj; omega
    simp only [zero_add, valueCoefficients, hc _ hj']
  rw [hPoly]
  exact h

private theorem slope_error {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hc : ∀ n < 386, a n = a11197Prefix n) {q : ℝ} (hq : |q| ≤ 19 / 20) :
    |(∑' j, fourierSlopeTerm a q j) - hornerValue q (slopeCoefficients a11197Prefix) 0 384| ≤ 1 / 32 := by
  have h := truncation_error (norm_slope_le_majorant ha hq)
  rw [hornerValue_eq_sum]
  have hPoly : (∑ j ∈ range 384, (slopeCoefficients a11197Prefix (0 + j) : ℝ) * q ^ j) =
      ∑ j ∈ range 384, fourierSlopeTerm a q j := by
    apply sum_congr rfl
    intro j hj
    have hj' : j + 2 < 386 := by have := mem_range.mp hj; omega
    simp only [zero_add, slopeCoefficients, fourierSlopeTerm, hc _ hj', Int.cast_mul, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
  rw [hPoly]
  exact h

private theorem exists_interval_cell (ends : ℕ → ℝ) {x : ℝ} (n : ℕ)
    (hLo : ends 0 ≤ x) (hHi : x ≤ ends (n + 1)) :
    ∃ i : ℕ, i < n + 1 ∧ ends i ≤ x ∧ x ≤ ends (i + 1) := by
  induction n with
  | zero => exact ⟨0, by decide, hLo, hHi⟩
  | succ n ih =>
    by_cases h : x ≤ ends (n + 1)
    · obtain ⟨i, hi, hl, hu⟩ := ih h
      exact ⟨i, by omega, hl, hu⟩
    · exact ⟨n + 1, by omega, le_of_not_ge h, hHi⟩

private theorem middle_value_bound {q : ℝ} (hq : q ∈ Icc (1 / 2 : ℝ) (17 / 20)) :
    hornerValue q (valueCoefficients a11197Prefix) 0 384 ≤ -(7 / 20 : ℝ) := by
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq.1
  obtain ⟨i, hi, hlo, hup⟩ := exists_interval_cell (fun i ↦ 500 + (i : ℝ) * 100)
    (x := 1000 * q) 3 (by norm_num; linarith [hq.1]) (by norm_num; linarith [hq.2])
  let I : Fin 4 := ⟨i, hi⟩
  have hl : ((500 + (I.val : ℤ) * 100 : ℤ) : ℝ) ≤ (1000 : ℝ) * q := by
    simpa [I] using hlo
  have hh : (1000 : ℝ) * q ≤ ((500 + ((I.val : ℤ) + 1) * 100 : ℤ) : ℝ) := by
    simpa [I, Nat.cast_add] using hup
  have hS := (roundedHorner_sound (by norm_num) hq0 hl hh (valueCoefficients a11197Prefix) 0 384).2
  have hC : ((roundedHorner 1000 (500 + (I.val : ℤ) * 100) (500 + ((I.val : ℤ) + 1) * 100)
      (valueCoefficients a11197Prefix) 0 384).2 : ℝ) ≤ -350 := by exact_mod_cast middle_value_certificate I
  have hR : (1000 : ℝ) * hornerValue q (valueCoefficients a11197Prefix) 0 384 ≤ -350 :=
    hS.trans hC
  linarith only [hR]

private theorem last_slope_bound {q : ℝ} (hq : q ∈ Icc (17 / 20 : ℝ) (19 / 20)) :
    4 ≤ hornerValue q (slopeCoefficients a11197Prefix) 0 384 := by
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq.1
  obtain ⟨i, hi, hlo, hup⟩ := exists_interval_cell (fun i ↦ 850 + (i : ℝ) * 25)
    (x := 1000 * q) 3 (by norm_num; linarith [hq.1]) (by norm_num; linarith [hq.2])
  let I : Fin 4 := ⟨i, hi⟩
  have hl : ((850 + (I.val : ℤ) * 25 : ℤ) : ℝ) ≤ (1000 : ℝ) * q := by
    simpa [I] using hlo
  have hh : (1000 : ℝ) * q ≤ ((850 + ((I.val : ℤ) + 1) * 25 : ℤ) : ℝ) := by
    simpa [I, Nat.cast_add] using hup
  have hS := (roundedHorner_sound (by norm_num) hq0 hl hh (slopeCoefficients a11197Prefix) 0 384).1
  have hC : (4000 : ℝ) ≤ ((roundedHorner 1000 (850 + (I.val : ℤ) * 25)
      (850 + ((I.val : ℤ) + 1) * 25) (slopeCoefficients a11197Prefix) 0 384).1 : ℝ) := by
    exact_mod_cast last_slope_certificate I
  have hR : (4000 : ℝ) ≤ (1000 : ℝ) * hornerValue q (slopeCoefficients a11197Prefix) 0 384 :=
    hC.trans hS
  linarith only [hR]

private theorem first_slope_bound {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
    hornerValue q (slopeCoefficients a11197Prefix) 0 384 ≤ -1 := by
  have hl : ((0 : ℤ) : ℝ) ≤ (1000 : ℝ) * q := by norm_num; linarith [hq.1]
  have hh : (1000 : ℝ) * q ≤ ((500 : ℤ) : ℝ) := by norm_num; linarith [hq.2]
  have hS := (roundedHorner_sound (by norm_num) hq.1 hl hh (slopeCoefficients a11197Prefix) 0 384).2
  have hC : ((roundedHorner 1000 0 500 (slopeCoefficients a11197Prefix) 0 384).2 : ℝ) ≤ -1000 := by
    exact_mod_cast first_slope_certificate
  have hR : (1000 : ℝ) * hornerValue q (slopeCoefficients a11197Prefix) 0 384 ≤ -1000 :=
    hS.trans hC
  linarith only [hR]

/-- The full Fourier series is negative over the middle interval,
including both end points. -/
theorem normalizedFourier11197_neg_middle {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hc : ∀ n < 386, a n = a11197Prefix n)
    {q : ℝ} (hq : q ∈ Icc (1 / 2 : ℝ) (17 / 20)) : normalizedFourier a q < 0 := by
  have hErr := (abs_sub_le_iff.mp (value_error ha hc
    (by rw [abs_of_nonneg (le_trans (by norm_num) hq.1)]; linarith [hq.2]))).1
  linarith [middle_value_bound hq]

private theorem derivative_normalized11197 {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (19 / 20)) :
    HasDerivAt (normalizedFourier a) (∑' j, fourierSlopeTerm a q j) q := by
  exact normalizedFourier_hasDerivAt_on_disk ha (b := 24 / 25) (by norm_num) (by norm_num)
    ⟨lt_of_lt_of_le (by norm_num) hq.1, lt_of_le_of_lt hq.2 (by norm_num)⟩


/-- The series is strictly decreasing before its interior zero. -/
theorem normalizedFourier11197_strictAnti_first {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hc : ∀ n < 386, a n = a11197Prefix n) :
    StrictAntiOn (normalizedFourier a) (Icc (0 : ℝ) (1 / 2)) := by
  have hD (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :=
    derivative_normalized11197 ha (Icc_subset_Icc le_rfl (by norm_num) hq)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun q hq ↦ (hD q hq).continuousAt.continuousWithinAt) ?_
  intro q hq
  have hq' := interior_subset hq
  rw [(hD q hq').deriv]
  have hErr := (abs_sub_le_iff.mp (slope_error ha hc
    (by rw [abs_of_nonneg hq'.1]; linarith [hq'.2]))).1
  linarith [first_slope_bound hq']

/-- The series is strictly increasing just before the Fricke endpoint. -/
theorem normalizedFourier11197_strictMono_last {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hc : ∀ n < 386, a n = a11197Prefix n) :
    StrictMonoOn (normalizedFourier a) (Icc (17 / 20 : ℝ) (19 / 20)) := by
  have hD (q : ℝ) (hq : q ∈ Icc (17 / 20 : ℝ) (19 / 20)) :=
    derivative_normalized11197 ha (Icc_subset_Icc (by norm_num) le_rfl hq)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun q hq ↦ (hD q hq).continuousAt.continuousWithinAt) ?_
  intro q hq
  have hq' := interior_subset hq
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 17 / 20).trans hq'.1
  rw [(hD q hq').deriv]
  have hErr := (abs_sub_le_iff.mp (slope_error ha hc
    (by rw [abs_of_nonneg hq0]; exact hq'.2))).2
  linarith [last_slope_bound hq']

set_option maxRecDepth 100000 in
/-- The first interval contains a unique zero, since the constant
coefficient is one and the series is negative at 1/2. -/
theorem normalizedFourier11197_exists_inner_zero {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hc : ∀ n < 386, a n = a11197Prefix n) :
    ∃ q₀ ∈ Ioo (0 : ℝ) (1 / 2), normalizedFourier a q₀ = 0 := by
  have hPos : normalizedFourier a 0 = 1 := by
    rw [normalizedFourier_zero, hc 1 (by decide), show a11197Prefix 1 = 1 by decide +kernel, Int.cast_one]
  have hNeg := normalizedFourier11197_neg_middle ha hc
    (show (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) (17 / 20) by norm_num)
  have hC : ContinuousOn (normalizedFourier a) (Icc 0 (1 / 2)) := by
    intro q hq
    exact (derivative_normalized11197 ha (Icc_subset_Icc le_rfl (by norm_num) hq)).continuousAt.continuousWithinAt
  have hV : (0 : ℝ) ∈ Icc (normalizedFourier a (1 / 2)) (normalizedFourier a 0) := by
    rw [hPos]
    exact ⟨hNeg.le, zero_le_one⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hC hV
  refine ⟨z, ⟨hz.1.lt_of_ne' ?_, hz.2.lt_of_ne ?_⟩, he⟩
  · intro h
    rw [h, hPos] at he
    norm_num at he
  · intro h
    rw [h] at he
    rw [he] at hNeg
    exact lt_irrefl _ hNeg

/-- The continuation obtained from matching the completed series on its
convergence half-plane has the same central order as the completion. -/
theorem has_continuation_of_same_central_order
    (E : WeierstrassCurve.Affine ℚ) (N : ℕ) {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hAgree : ∀ s : ℂ, 3 / 2 < s.re →
      P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)) * E.LSeries s) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = (analyticOrderAt P.Λ 1).map (Nat.cast : ℕ → ℤ) := by
  let U (s : ℂ) := (Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2))⁻¹
  have hU : AnalyticAt ℂ U 1 := (reciprocalCompletionFactor_differentiable N).analyticAt 1
  have hU1 : U 1 ≠ 0 := inv_ne_zero (completionFactor_ne_zero_of_re_pos N (by norm_num))
  have hL : HasseWeil.HasAnalyticContinuation E (U * P.Λ) :=
    analyticContinuation_of_completed_agreement E N hP hAgree
  refine ⟨U * P.Λ, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, analyticOrderAt_mul hU (hP.differentiable_Λ.analyticAt 1),
    hU.analyticOrderAt_eq_zero.mpr hU1, zero_add]

/-- For Mordell–Weil ranks up to three, the corrected Mellin lower-moment
condition follows from the analytic-rank-zero-and-one theorem and the
rank's functional-equation parity. -/
theorem lower_moments_zero_in_rank_le_three
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hAgree : ∀ s : ℂ, 3 / 2 < s.re →
      P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)) * E.LSeries s)
    (hParity : P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point)
    (hSmall : Module.finrank ℤ E.Point ≤ 3)
    (hLowRank : ∀ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
      ∀ k : ℕ, k ≤ 1 → meromorphicOrderAt L 1 = ((k : ℤ) : WithTop ℤ) →
        Module.finrank ℤ E.Point = k) :
    ∀ n < Module.finrank ℤ E.Point,
      (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
      (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) = 0 := by
  intro n hn hEven
  let r := Module.finrank ℤ E.Point
  change n < r at hn
  change (-1 : ℂ) ^ n = (-1 : ℂ) ^ r at hEven
  change r ≤ 3 at hSmall
  have hnSmall : n ≤ 1 := by
    by_contra! h
    have hn2 : n = 2 := by omega
    have hr3 : r = 3 := by omega
    norm_num [hn2, hr3] at hEven
  by_contra! hMoment
  have hSign : P.ε * (-1 : ℂ) ^ n = 1 := by
    rw [hParity, hEven, ← mul_pow]
    norm_num
  have hDeriv : iteratedDeriv n P.Λ 1 ≠ 0 := by
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSign]
    exact mul_ne_zero (by norm_num) hMoment
  have hAnalytic := hP.differentiable_Λ.analyticAt 1
  obtain ⟨k, hk', hOrder⟩ : ∃ k ≤ n, analyticOrderAt P.Λ 1 = k := by
    by_cases h0 : P.Λ 1 = 0
    · have hn0 : n ≠ 0 := by
        intro he
        exact hDeriv (by simpa [he, iteratedDeriv_zero] using h0)
      have hn1 : n = 1 := by omega
      refine ⟨1, by omega,
        (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAnalytic).mpr ⟨?_, hn1 ▸ hDeriv⟩⟩
      intro j hj
      obtain rfl := Nat.lt_one_iff.mp hj
      simpa only [iteratedDeriv_zero] using h0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simpa only [Nat.cast_zero] using hAnalytic.analyticOrderAt_eq_zero.mpr h0
  obtain ⟨L, hL, hTransfer⟩ := has_continuation_of_same_central_order E N hP hAgree
  rw [hOrder, ENat.map_natCast] at hTransfer
  have hRank := hLowRank L hL k (hk'.trans hnSmall) hTransfer
  change r = k at hRank
  omega


/-- Under even symmetry and the analytic-rank-zero theorem, weak BSD in
arithmetic rank four is exactly the vanishing of the quadratic Fourier
tail moment and the nonvanishing of the quartic moment. -/
theorem rank_four_weakBSD_iff_quadratic_and_quartic_moments
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hAgree : ∀ s : ℂ, 3 / 2 < s.re →
      P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)) * E.LSeries s)
    (hRank : Module.finrank ℤ E.Point = 4) (hSign : P.ε = 1)
    (hRankZero : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = 0 → Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 : ℕ) • P.f t) = 0 ∧
      (∫ t in Ioi (1 : ℝ), Real.log t ^ (4 : ℕ) • P.f t) ≠ 0 := by
  obtain ⟨L, hL, hTransfer⟩ := has_continuation_of_same_central_order E N hP hAgree
  have hAnalytic := hP.differentiable_Λ.analyticAt 1
  have hCentral : P.Λ 1 = 0 := by
    by_contra! h
    have hOrder := hAnalytic.analyticOrderAt_eq_zero.mpr h
    have hLzero : meromorphicOrderAt L 1 = 0 := by
      rw [hTransfer, hOrder]
      norm_num
    have he := hRankZero L hL hLzero
    omega
  have hRef (s : ℂ) : P.Λ (2 - s) = P.ε * P.Λ s := by
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
  have hEquiv : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      analyticOrderAt P.Λ 1 = ((4 : ℕ) : ℕ∞) := by
    constructor
    · rintro ⟨L', hL', ho⟩
      have he := (meromorphicOrderAt_congr (hL.unique hL' 1)).trans ho
      rw [hTransfer, hRank] at he
      refine (ENat.map_natCast_inj (α := ℤ)).mp ?_
      rw [ENat.map_natCast]
      exact he
    · intro ho
      refine ⟨L, hL, ?_⟩
      rw [hTransfer, ho, hRank, ENat.map_natCast]
      norm_num
  have hOdd1 : iteratedDeriv (1 : ℕ) P.Λ 1 = 0 :=
    central_derivative_zero_of_root_number_mismatch hRef (by norm_num [hSign])
  have hOdd3 : iteratedDeriv (3 : ℕ) P.Λ 1 = 0 :=
    central_derivative_zero_of_root_number_mismatch hRef (by norm_num [hSign])
  have hD2 : iteratedDeriv 2 P.Λ 1 =
      (2 : ℂ) * ∫ t in Ioi (1 : ℝ), Real.log t ^ (2 : ℕ) • P.f t := by
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSign]
    norm_num
  have hD4 : iteratedDeriv 4 P.Λ 1 =
      (2 : ℂ) * ∫ t in Ioi (1 : ℝ), Real.log t ^ (4 : ℕ) • P.f t := by
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSign]
    norm_num
  rw [hEquiv, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAnalytic]
  constructor
  · rintro ⟨hLow, hNonzero⟩
    have h := hLow 2 (by decide)
    rw [hD2] at h
    refine ⟨(mul_eq_zero.mp h).resolve_left (by norm_num), fun he ↦ hNonzero ?_⟩
    rw [hD4, he, mul_zero]
  · rintro ⟨hM2, hM4⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · simpa only [iteratedDeriv_zero] using hCentral
      · exact hOdd1
      · rw [hD2, hM2, mul_zero]
      · exact hOdd3
    · rw [hD4]
      exact mul_ne_zero (by norm_num) hM4

private theorem q11197_boundary :
    qConductor 11197 1 ∈ Ioo (17 / 20 : ℝ) (19 / 20) := by
  let α := 2 * Real.pi / Real.sqrt (11197 : ℝ)
  have hSqrt : 0 < Real.sqrt (11197 : ℝ) := by positivity
  have hSqrtLow : 100 < Real.sqrt (11197 : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hSqrtHigh : Real.sqrt (11197 : ℝ) < 106 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hLow : (1 / 19 : ℝ) < α := by
    apply (lt_div_iff₀ hSqrt).mpr
    linarith [Real.pi_gt_three]
  have hHigh : α < (2 / 25 : ℝ) := by
    apply (div_lt_iff₀ hSqrt).mpr
    linarith [Real.pi_lt_four]
  change Real.exp (-α * 1) ∈ Ioo (17 / 20 : ℝ) (19 / 20)
  rw [mul_one]
  constructor
  · exact (by linarith : (17 / 20 : ℝ) < -α + 1).trans_le (Real.add_one_le_exp (-α))
  · rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp α]

/-- A completed weight-two odd Fourier kernel for 11197.a1 has central
order at most three. The certificate uses one sign cut and exact tail
bounds for the entire Fourier series. -/
theorem completed_order_le_three_of_11197_fourier_data {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hc : ∀ n < 386, a n = a11197Prefix n)
    (hFourier : ∀ t ≥ 1,
      (P.f t).re = qConductor 11197 t * normalizedFourier a (qConductor 11197 t)) :
    analyticOrderAt P.Λ 1 ≤ 3 := by
  let q := qConductor 11197
  let F := normalizedFourier a
  let α := 2 * Real.pi / Real.sqrt (11197 : ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hQpos (t : ℝ) : 0 < q t := Real.exp_pos _
  have hQanti : StrictAnti q := fun _ _ hxy ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hα))
  have hBoundary : P.f 1 = -P.f 1 := by
    simpa [one_div, hSelf, hSign, smul_eq_mul] using
      P.h_feq 1 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
  have hPzero : P.f 1 = 0 := by linear_combination (1 / 2 : ℂ) * hBoundary
  have hProd : q 1 * F (q 1) = 0 := by
    rw [← hFourier 1 le_rfl, hPzero, Complex.zero_re]
  have hFzero : F (q 1) = 0 := (mul_eq_zero.mp hProd).resolve_left (hQpos 1).ne'
  obtain ⟨z, hz, hzF⟩ := normalizedFourier11197_exists_inner_zero ha hc
  change F z = 0 at hzF
  have hqOne : q 1 ∈ Ioo (17 / 20 : ℝ) (19 / 20) := q11197_boundary
  have hFirst := normalizedFourier11197_strictAnti_first ha hc
  have hLast := normalizedFourier11197_strictMono_last ha hc
  have hFpos {x : ℝ} (hx₀ : 0 ≤ x) (hxz : x < z) : 0 < F x := by
    have he := hFirst ⟨hx₀, hxz.le.trans hz.2.le⟩ ⟨hz.1.le, hz.2.le⟩ hxz
    change F z < F x at he
    rwa [hzF] at he
  have hFneg {x : ℝ} (hxz : z < x) (hx₁ : x < q 1) : F x < 0 := by
    by_cases hLow : x ≤ 1 / 2
    · have he := hFirst ⟨hz.1.le, hz.2.le⟩ ⟨hz.1.le.trans hxz.le, hLow⟩ hxz
      change F x < F z at he
      rwa [hzF] at he
    · by_cases hMid : x ≤ 17 / 20
      · exact normalizedFourier11197_neg_middle ha hc ⟨le_of_not_ge hLow, hMid⟩
      · have he := hLast
          ⟨le_of_not_ge hMid, hx₁.le.trans hqOne.2.le⟩ ⟨hqOne.1.le, hqOne.2.le⟩ hx₁
        change F x < F (q 1) at he
        rwa [hFzero] at he
  let cut : ℝ := -(Real.log z) / α
  have hCutQ : q cut = z := by
    change Real.exp (-α * (-(Real.log z) / α)) = z
    rw [show -α * (-(Real.log z) / α) = Real.log z by field_simp [hα.ne'], Real.exp_log hz.1]
  have hCut : 1 < cut := by
    by_contra! h
    have hh := hQanti.antitone h
    rw [hCutQ] at hh
    linarith [hz.2, hqOne.1]
  have hNeg (t : ℝ) (ht : 1 < t) (htc : t < cut) : (P.f t).re < 0 := by
    have hqz := hQanti htc
    rw [hCutQ] at hqz
    rw [hFourier t ht.le]
    exact mul_neg_of_pos_of_neg (hQpos t) (hFneg hqz (hQanti ht))
  have hPos (t : ℝ) (hct : cut < t) : 0 < (P.f t).re := by
    have hqz := hQanti hct
    rw [hCutQ] at hqz
    rw [hFourier t (hCut.trans hct).le]
    exact mul_pos (hQpos t) (hFpos (hQpos t).le hqz)
  refine completed_order_le_of_sign_pattern hP hk hSelf hCont 3 1 (by decide)
    (by norm_num [hSign]) 1 (fun _ ↦ cut) ?_ ?_
  · intro t ht
    simp only [Fin.prod_univ_one, one_mul]
    rcases lt_trichotomy t cut with htc | htc | hct
    · have hl := Real.log_le_log (zero_lt_one.trans ht) htc.le
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (Real.log_pos ht).le hl _)) (hNeg t ht htc).le
    · simp [htc]
    · have hl := Real.log_le_log (zero_lt_one.trans hCut) hct.le
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Real.log_pos hCut).le hl _)) (hPos t hct).le
  · have hp : cut < cut + 1 := lt_add_of_pos_right cut zero_lt_one
    refine ⟨cut + 1, hCut.trans hp, ?_⟩
    simp only [Fin.prod_univ_one, one_mul]
    have hl := Real.log_lt_log (zero_lt_one.trans hCut) hp
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hl (Real.log_pos hCut).le (by decide))) (hPos _ hp)

/-- Odd symmetry and an upper order bound of three leave only orders one
and three. The order-one branch can be eliminated using a rank theorem. -/
theorem completed_order_one_or_three {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hUpper : analyticOrderAt P.Λ 1 ≤ 3) :
    analyticOrderAt P.Λ 1 = 1 ∨ analyticOrderAt P.Λ 1 = 3 := by
  have hAnalytic := hP.differentiable_Λ.analyticAt 1
  have hRef (s : ℂ) : P.Λ (2 - s) = P.ε * P.Λ s := by
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
  have h0 : iteratedDeriv 0 P.Λ 1 = 0 :=
    central_derivative_zero_of_root_number_mismatch hRef (by norm_num [hSign])
  have h2 : iteratedDeriv 2 P.Λ 1 = 0 :=
    central_derivative_zero_of_root_number_mismatch hRef (by norm_num [hSign])
  by_cases h1 : iteratedDeriv 1 P.Λ 1 = 0
  · right
    refine le_antisymm hUpper ?_
    change ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt P.Λ 1
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hAnalytic]
    intro j hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · left
    change analyticOrderAt P.Λ 1 = ((1 : ℕ) : ℕ∞)
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAnalytic).mpr ⟨?_, h1⟩
    intro j hj
    obtain rfl := Nat.lt_one_iff.mp hj
    exact h0

/-- The integral model with Cremona label 11197a1. -/
def curve11197 : WeierstrassCurve.Affine ℚ := ⟨1, -1, 1, -6, 0⟩

instance : curve11197.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [curve11197, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

/-- The 11197.a1 modular data, the Mordell–Weil rank, and the order-one
conclusion of Gross–Zagier–Kolyvagin give exact weak BSD for the curve. -/
theorem weakBSD_of_11197_modular_certificate
    (f : CuspForm ((CongruenceSubgroup.Gamma0 11197).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hRank : Module.finrank ℤ curve11197.Point = 3)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (curve11197.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (curve11197.LFunction n : ℂ))
    (hEigen : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix 11197 (by decide) = (1 : ℂ) • (f : ℍ → ℂ))
    (hBound : ∀ n : ℕ, |(curve11197.LFunction n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 386, curve11197.LFunction n = a11197Prefix n)
    (hRankOne : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation curve11197 L →
      meromorphicOrderAt L 1 = 1 → Module.finrank ℤ curve11197.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD curve11197 := by
  have hFricke (t : ℝ) (ht : 0 < t) :
      f (ofComplex (I * ↑((Real.sqrt (11197 : ℝ))⁻¹ * (1 / t)))) =
        ((-1 : ℂ) * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (11197 : ℝ))⁻¹ * t))) := by
    exact fricke_imaginary_axis 11197 (by decide) f 1 hEigen ht
  obtain ⟨P, hP, hk, hSelf, hAgree, _, hSign, hKernel⟩ :=
    real_selfDual_mellin_of_cuspForm curve11197 11197 (by decide) f (-1) (by norm_num)
      hSum hCoeff hFricke
  have hFourier (t : ℝ) (ht : 1 ≤ t) :
      (P.f t).re = qConductor 11197 t *
        normalizedFourier (fun n ↦ curve11197.LFunction n) (qConductor 11197 t) := by
    rw [hKernel]
    exact normalizedFourier_of_cuspForm_coefficients 11197 f (fun n ↦ curve11197.LFunction n)
      hCoeff t (zero_lt_one.trans_le ht)
  have hCont : ContinuousOn P.f (Ioi 1) := by
    rw [hKernel]
    let c : ℝ := (Real.sqrt (11197 : ℝ))⁻¹
    have hc : 0 < c := by positivity
    have hg : ContinuousOn (fun t : ℝ ↦ f (ofComplex (I * (t : ℂ)))) (Ioi 0) := by fun_prop
    exact hg.comp (by fun_prop) (fun t ht ↦ mul_pos hc (zero_lt_one.trans ht))
  have hUpper := completed_order_le_three_of_11197_fourier_data hP hk hSelf hSign hCont
    (fun n ↦ curve11197.LFunction n) hBound hPrefix hFourier
  have hOrd := completed_order_one_or_three hP hk hSelf hSign hUpper
  let U (s : ℂ) := (Complex.exp (Complex.log (11197 : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2))⁻¹
  have hU : AnalyticAt ℂ U 1 := (reciprocalCompletionFactor_differentiable 11197).analyticAt 1
  have hU1 : U 1 ≠ 0 := inv_ne_zero (completionFactor_ne_zero_of_re_pos 11197 (by norm_num))
  have hL : HasseWeil.HasAnalyticContinuation curve11197 (U * P.Λ) :=
    analyticContinuation_of_completed_agreement curve11197 11197 hP hAgree
  have hTransfer : meromorphicOrderAt (U * P.Λ) 1 =
      (analyticOrderAt P.Λ 1).map (Nat.cast : ℕ → ℤ) := by
    rw [(hL.1 1).meromorphicOrderAt_eq, analyticOrderAt_mul hU (hP.differentiable_Λ.analyticAt 1),
      hU.analyticOrderAt_eq_zero.mpr hU1, zero_add]
  rcases hOrd with hOne | hThree
  · have hOne' : meromorphicOrderAt (U * P.Λ) 1 = 1 := by rw [hTransfer, hOne]; norm_num
    have h := hRankOne _ hL.hasMeromorphicContinuation hOne'
    rw [hRank] at h
    omega
  · refine ⟨U * P.Λ, hL.hasMeromorphicContinuation, ?_⟩
    rw [hTransfer, hThree, hRank]
    norm_num

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.roundedHorner_sound
#print axioms LeftToSolve.BSD.normalizedFourier_hasDerivAt_on_disk
#print axioms LeftToSolve.BSD.normalizedFourier11197_neg_middle
#print axioms LeftToSolve.BSD.normalizedFourier11197_strictAnti_first
#print axioms LeftToSolve.BSD.normalizedFourier11197_strictMono_last
#print axioms LeftToSolve.BSD.normalizedFourier11197_exists_inner_zero
#print axioms LeftToSolve.BSD.has_continuation_of_same_central_order
#print axioms LeftToSolve.BSD.lower_moments_zero_in_rank_le_three
#print axioms LeftToSolve.BSD.rank_four_weakBSD_iff_quadratic_and_quartic_moments
#print axioms LeftToSolve.BSD.completed_order_le_three_of_11197_fourier_data
#print axioms LeftToSolve.BSD.completed_order_one_or_three
#print axioms LeftToSolve.BSD.weakBSD_of_11197_modular_certificate
