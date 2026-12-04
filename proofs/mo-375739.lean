import OMAStatements.S_mo_375739

namespace OMA.S_mo_375739

open scoped BigOperators
open Finset

theorem divisorSummatory_cancels (n : ℕ) :
    errorSum correctionOne n - errorSum correctionTwo n =
      ∑ j ∈ range n, (correctionTwo (j + 1) - correctionOne (j + 1)) := by
  unfold errorSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

-- Coefficients in the increment at n = k²+j, with v = j/(2k).
noncomputable def coefficientZero (v : ℝ) : ℝ := -2 * v ^ 2 + 2 * v - 1 / 3
noncomputable def coefficientOne (v : ℝ) : ℝ := 4 * v ^ 3 / 3 - 4 * v / 3 + 1 / 2
noncomputable def coefficientTwo (v : ℝ) : ℝ := -4 * v ^ 4 / 3 + v ^ 2 - 1 / 96

noncomputable def polynomialIncrement (k v : ℝ) : ℝ :=
  coefficientZero v + coefficientOne v / k + coefficientTwo v / k ^ 2

private theorem sum_first (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_second (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ) ^ 2) =
      n * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_third (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ) ^ 3) = (n * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_fourth (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ) ^ 4) =
      n * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) *
        (3 * (n : ℝ) ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

-- This proves the exact sum of the polynomial approximation, before estimating
-- the difference from the original logarithm-and-square-root increment.
theorem sum_polynomialIncrement (k count : ℕ) (hk : k ≠ 0) :
    (∑ j ∈ range count, polynomialIncrement k ((j : ℝ) / (2 * k))) =
      (-2 / (2 * (k : ℝ)) ^ 2 + 1 / ((2 * (k : ℝ)) ^ 2 * (k : ℝ) ^ 2)) *
        (count * ((count : ℝ) - 1) * (2 * (count : ℝ) - 1) / 6) +
      (2 / (2 * (k : ℝ)) - 4 / (3 * (2 * (k : ℝ)) * k)) *
        (count * ((count : ℝ) - 1) / 2) +
      4 / (3 * (2 * (k : ℝ)) ^ 3 * k) *
        (count * ((count : ℝ) - 1) / 2) ^ 2 -
      4 / (3 * (2 * (k : ℝ)) ^ 4 * (k : ℝ) ^ 2) *
        (count * ((count : ℝ) - 1) * (2 * (count : ℝ) - 1) *
          (3 * (count : ℝ) ^ 2 - 3 * count - 1) / 30) +
      count * (-1 / 3 + 1 / (2 * (k : ℝ)) - 1 / (96 * (k : ℝ) ^ 2)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  calc
    _ = ∑ j ∈ range count,
        (((-2 / (2 * (k : ℝ)) ^ 2 + 1 / ((2 * (k : ℝ)) ^ 2 * (k : ℝ) ^ 2)) *
            (j : ℝ) ^ 2 +
          (2 / (2 * (k : ℝ)) - 4 / (3 * (2 * (k : ℝ)) * k)) * (j : ℝ) +
          4 / (3 * (2 * (k : ℝ)) ^ 3 * k) * (j : ℝ) ^ 3) -
          4 / (3 * (2 * (k : ℝ)) ^ 4 * (k : ℝ) ^ 2) * (j : ℝ) ^ 4 +
          (-1 / 3 + 1 / (2 * (k : ℝ)) - 1 / (96 * (k : ℝ) ^ 2))) := by
      apply sum_congr rfl
      intro j _
      unfold polynomialIncrement coefficientZero coefficientOne coefficientTwo
      field_simp
      <;> ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul]
      rw [sum_first, sum_second, sum_third, sum_fourth]
      ring

theorem fullBlock_coefficient (k : ℕ) (hk : k ≠ 0) :
    (∑ j ∈ range (2 * k + 1), polynomialIncrement k ((j : ℝ) / (2 * k))) =
      107 / (240 * (k : ℝ)) - 1 / (96 * (k : ℝ) ^ 2) -
        5 / (36 * (k : ℝ) ^ 3) + 1 / (180 * (k : ℝ) ^ 5) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [sum_polynomialIncrement k (2 * k + 1) hk]
  push_cast
  field_simp
  <;> ring

theorem sum_before_square (g : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ range (k ^ 2), g n) =
      ∑ m ∈ range k, ∑ j ∈ range (2 * m + 1), g (m ^ 2 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, sum_range_add, ih]
    rw [sum_range_succ (fun m => ∑ j ∈ range (2 * m + 1), g (m ^ 2 + j)) k]

-- The grid sum over a partial block includes the endpoint correction exactly.
theorem partialBlock_phase (k count : ℕ) (hk : k ≠ 0) :
    (∑ j ∈ range count, coefficientZero ((j : ℝ) / (2 * k))) =
      -(4 / 3 : ℝ) * k * phase ((count : ℝ) / (2 * k)) +
        ((count : ℝ) / (2 * k)) ^ 2 - (count : ℝ) / (2 * k) -
        (count : ℝ) / (3 * (2 * (k : ℝ)) ^ 2) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  calc
    _ = ∑ j ∈ range count,
        (-2 / (2 * (k : ℝ)) ^ 2 * (j : ℝ) ^ 2 +
          2 / (2 * (k : ℝ)) * j - 1 / 3) := by
      apply sum_congr rfl
      intro j _
      unfold coefficientZero
      field_simp
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul]
      rw [sum_first, sum_second]
      unfold phase
      field_simp
      ring

private theorem log_four_error {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4)| ≤
      2 * |z| ^ 5 := by
  have hz' : |-z| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hz' 4
  norm_num [Finset.sum_range_succ, abs_neg] at h
  have h' : |Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4)| ≤
      |z| ^ 5 / (1 - |z|) := by
    convert h using 2 <;> ring
  have hden : 0 < 1 - |z| := by linarith
  calc
    _ ≤ |z| ^ 5 / (1 - |z|) := h'
    _ ≤ 2 * |z| ^ 5 := by
      apply (div_le_iff₀ hden).2
      have hh := mul_nonneg (show 0 ≤ 1 - 2 * |z| by linarith)
        (pow_nonneg (abs_nonneg z) 5)
      linarith

-- Expansion of the four terms in the original harmonic approximation after
-- extracting log t + γ, where u = 1/t and z is the scaled height displacement.
theorem shiftedHarmonic_error {u z : ℝ} (hu : 0 ≤ u) (hhalf : u ≤ 1 / 2)
    (hz : |z| ≤ u) :
    |(Real.log (1 + z) + u / (2 * (1 + z)) -
        u ^ 2 / (12 * (1 + z) ^ 2) + u ^ 4 / (120 * (1 + z) ^ 4)) -
      ((z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4) +
        u / 2 * (1 - z + z ^ 2 - z ^ 3) -
        u ^ 2 / 12 * (1 - 2 * z + 3 * z ^ 2) + u ^ 4 / 120)| ≤ 8 * u ^ 5 := by
  have hzhalf : |z| ≤ 1 / 2 := hz.trans hhalf
  have habs := abs_le.mp hzhalf
  have hden : 0 < 1 + z := by linarith [habs.1]
  have hden_ne : 1 + z ≠ 0 := ne_of_gt hden
  have hl : |Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4)| ≤
      2 * u ^ 5 := by
    refine (log_four_error hzhalf).trans ?_
    gcongr
  have h1 : |u * z ^ 4 / (2 * (1 + z))| ≤ u ^ 5 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hu, abs_of_pos (by positivity : 0 < 2 * (1 + z))]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + z))).2
    calc
      u * |z| ^ 4 ≤ u * u ^ 4 := by gcongr
      _ = u ^ 5 := by ring
      _ ≤ u ^ 5 * (2 * (1 + z)) := by
        have hh := mul_nonneg (pow_nonneg hu 5) (show 0 ≤ 2 * (1 + z) - 1 by
          linarith [habs.1])
        linarith
  have h2 : |u ^ 2 * z ^ 3 * (4 + 3 * z) / (12 * (1 + z) ^ 2)| ≤ 2 * u ^ 5 := by
    have hsmall : 0 < 4 + 3 * z := by linarith [habs.1]
    have hlarge : 4 + 3 * z ≤ 6 := by linarith [habs.2]
    have hden2 : 3 ≤ 12 * (1 + z) ^ 2 := by nlinarith [habs.1, sq_nonneg (z + 1 / 2)]
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hu, abs_of_pos hsmall,
      abs_of_pos (by positivity : 0 < 12 * (1 + z) ^ 2)]
    apply (div_le_iff₀ (by positivity : 0 < 12 * (1 + z) ^ 2)).2
    calc
      u ^ 2 * |z| ^ 3 * (4 + 3 * z) ≤ u ^ 2 * u ^ 3 * 6 := by gcongr
      _ = (2 * u ^ 5) * 3 := by ring
      _ ≤ (2 * u ^ 5) * (12 * (1 + z) ^ 2) := by gcongr
  have h3 : |-(u ^ 4 * z * (4 + 6 * z + 4 * z ^ 2 + z ^ 3) /
      (120 * (1 + z) ^ 4))| ≤ 3 * u ^ 5 := by
    have hpol : |4 + 6 * z + 4 * z ^ 2 + z ^ 3| ≤ 9 := by
      calc
        _ ≤ |4 + 6 * z + 4 * z ^ 2| + |z ^ 3| := abs_add_le _ _
        _ ≤ (|4 + 6 * z| + |4 * z ^ 2|) + |z ^ 3| := by
          linarith [abs_add_le (4 + 6 * z) (4 * z ^ 2)]
        _ ≤ ((|4| + |6 * z|) + |4 * z ^ 2|) + |z ^ 3| := by
          linarith [abs_add_le 4 (6 * z)]
        _ ≤ 9 := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
          have hpow2 : |z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
          have hpow3 : |z| ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by gcongr
          norm_num at hpow2 hpow3 ⊢
          linarith
    have hden4 : 7 ≤ 120 * (1 + z) ^ 4 := by
      have h : (1 / 2 : ℝ) ^ 4 ≤ (1 + z) ^ 4 := by gcongr; linarith [habs.1]
      norm_num at h
      linarith
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg hu,
      abs_of_pos (by positivity : 0 < 120 * (1 + z) ^ 4)]
    apply (div_le_iff₀ (by positivity : 0 < 120 * (1 + z) ^ 4)).2
    calc
      u ^ 4 * |z| * |4 + 6 * z + 4 * z ^ 2 + z ^ 3| ≤ u ^ 4 * u * 9 := by gcongr
      _ ≤ (3 * u ^ 5) * 7 := by
        have hh := pow_nonneg hu 5
        ring_nf at *
        linarith
      _ ≤ (3 * u ^ 5) * (120 * (1 + z) ^ 4) := by gcongr
  have hsplit :
      (Real.log (1 + z) + u / (2 * (1 + z)) -
        u ^ 2 / (12 * (1 + z) ^ 2) + u ^ 4 / (120 * (1 + z) ^ 4)) -
      ((z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4) +
        u / 2 * (1 - z + z ^ 2 - z ^ 3) -
        u ^ 2 / 12 * (1 - 2 * z + 3 * z ^ 2) + u ^ 4 / 120) =
      (Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4)) +
      u * z ^ 4 / (2 * (1 + z)) +
      u ^ 2 * z ^ 3 * (4 + 3 * z) / (12 * (1 + z) ^ 2) +
      (-(u ^ 4 * z * (4 + 6 * z + 4 * z ^ 2 + z ^ 3) / (120 * (1 + z) ^ 4))) := by
    field_simp
    <;> ring
  rw [hsplit]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) h3)
  linarith [abs_add_le
    (Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4))
    (u * z ^ 4 / (2 * (1 + z)))]

noncomputable def constantTerm (a : ℝ) : ℝ := -2 * a ^ 2 - 2 * a - 1 / 6

noncomputable def linearTerm (a : ℝ) : ℝ := 2 * a ^ 3 / 3 + a ^ 2 + 4 * a / 3 + 1 / 2

noncomputable def quadraticTerm (a : ℝ) : ℝ :=
  -a ^ 4 / 2 - a ^ 3 - a ^ 2 - a / 2 - 1 / 15

-- A uniform estimate for the original truncated f(n,t+a), with t = sqrt n.
theorem approximation_error {n : ℕ} {t a : ℝ} (ht : 2 ≤ t) (ha : |a| ≤ 1)
    (hn : (n : ℝ) = t ^ 2) :
    |approximation n (t + a) -
      ((2 * t ^ 2 + 1) * (Real.log t + Real.eulerMascheroniConstant) - t ^ 2 +
        constantTerm a + linearTerm a / t + quadraticTerm a / t ^ 2)| ≤ 24 / t ^ 3 := by
  let u := (1 : ℝ) / t
  let z := a * u
  let H := Real.log (1 + z) + u / (2 * (1 + z)) -
    u ^ 2 / (12 * (1 + z) ^ 2) + u ^ 4 / (120 * (1 + z) ^ 4)
  let Q := (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4) +
    u / 2 * (1 - z + z ^ 2 - z ^ 3) -
    u ^ 2 / 12 * (1 - 2 * z + 3 * z ^ 2) + u ^ 4 / 120
  let c := a ^ 3 / 3 + a ^ 2 / 2 + a / 6
  let d := -a ^ 4 / 4 - a ^ 3 / 2 - a ^ 2 / 4 + 1 / 120
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hhalf : u ≤ 1 / 2 := by
    dsimp [u]
    apply (div_le_iff₀ htpos).2
    linarith
  have hz : |z| ≤ u := by
    dsimp [z]
    rw [abs_mul, abs_of_nonneg hu]
    simpa using mul_le_mul_of_nonneg_right ha hu
  have hzpos : 0 < 1 + z := by
    have h := (abs_le.mp (hz.trans hhalf)).1
    linarith
  have hz_ne : 1 + z ≠ 0 := ne_of_gt hzpos
  have hTaylor : |H - Q| ≤ 8 * u ^ 5 := shiftedHarmonic_error hu hhalf hz
  have hshift : t + a = t * (1 + z) := by dsimp [z, u]; field_simp
  have hH : truncatedHarmonic (t + a) = Real.log t + Real.eulerMascheroniConstant + H := by
    unfold truncatedHarmonic
    rw [hshift, Real.log_mul htne hz_ne]
    dsimp only [H, u]
    field_simp
    ring
  have hsplit :
      approximation n (t + a) -
        ((2 * t ^ 2 + 1) * (Real.log t + Real.eulerMascheroniConstant) - t ^ 2 +
          constantTerm a + linearTerm a / t + quadraticTerm a / t ^ 2) =
      (2 * t ^ 2 + 1) * (H - Q) + c * u ^ 3 + d * u ^ 4 := by
    rw [approximation, hn, hH]
    unfold constantTerm linearTerm quadraticTerm
    dsimp only [Q, z, u, c, d]
    field_simp
    ring
  have hp2 : |a| ^ 2 ≤ 1 := by
    simpa using (show |a| ^ 2 ≤ (1 : ℝ) ^ 2 by gcongr)
  have hp3 : |a| ^ 3 ≤ 1 := by
    simpa using (show |a| ^ 3 ≤ (1 : ℝ) ^ 3 by gcongr)
  have hp4 : |a| ^ 4 ≤ 1 := by
    simpa using (show |a| ^ 4 ≤ (1 : ℝ) ^ 4 by gcongr)
  rw [← abs_pow] at hp2 hp3 hp4
  have hc : |c| ≤ 2 := by
    dsimp [c]
    rcases abs_le.mp ha with ⟨ha0, ha1⟩
    rcases abs_le.mp hp2 with ⟨h20, h21⟩
    rcases abs_le.mp hp3 with ⟨h30, h31⟩
    apply abs_le.mpr
    constructor <;> linarith
  have hd : |d| ≤ 2 := by
    dsimp [d]
    rcases abs_le.mp hp2 with ⟨h20, h21⟩
    rcases abs_le.mp hp3 with ⟨h30, h31⟩
    rcases abs_le.mp hp4 with ⟨h40, h41⟩
    apply abs_le.mpr
    constructor <;> linarith
  have hab0 : |(2 * t ^ 2 + 1) * (H - Q)| ≤ 18 * u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2 + 1)]
    calc
      _ ≤ (2 * t ^ 2 + 1) * (8 * u ^ 5) := by gcongr
      _ = (8 * (2 + u ^ 2)) * u ^ 3 := by dsimp [u]; field_simp
      _ ≤ 18 * u ^ 3 := by
        have h : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
        norm_num at h
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu 3)
        linarith
  have hab1 : |c * u ^ 3| ≤ 2 * u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu 3)]
    gcongr
  have hab2 : |d * u ^ 4| ≤ u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu 4)]
    calc
      _ ≤ 2 * u ^ 4 := by gcongr
      _ = (2 * u) * u ^ 3 := by ring
      _ ≤ u ^ 3 := by
        simpa using mul_le_mul_of_nonneg_right
          (show 2 * u ≤ 1 by linarith) (pow_nonneg hu 3)
  rw [hsplit]
  have hb : |(2 * t ^ 2 + 1) * (H - Q) + c * u ^ 3| ≤ 20 * u ^ 3 := by
    linarith [abs_add_le ((2 * t ^ 2 + 1) * (H - Q)) (c * u ^ 3)]
  have heq : 24 / t ^ 3 = 24 * u ^ 3 := by dsimp [u]; field_simp
  rw [heq]
  linarith [abs_add_le ((2 * t ^ 2 + 1) * (H - Q) + c * u ^ 3) (d * u ^ 4),
    pow_nonneg hu 3]

noncomputable def increment (n : ℕ) : ℝ := correctionTwo n - correctionOne n

theorem squareBlock_increment_model (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ 2 * k) :
    let n := k ^ 2 + j
    let t := Real.sqrt n
    let w := t - k
    |increment n - (coefficientZero w + linearTerm (-w) / t +
      (quadraticTerm (-w) + 9 / 160) / t ^ 2)| ≤ 49 / t ^ 3 := by
  dsimp only
  let n := k ^ 2 + j
  let t := Real.sqrt n
  let w := t - k
  change |increment n - (coefficientZero w + linearTerm (-w) / t +
    (quadraticTerm (-w) + 9 / 160) / t ^ 2)| ≤ 49 / t ^ 3
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr0 : (0 : ℝ) ≤ k := by positivity
  have hn : (n : ℝ) = t ^ 2 := by dsimp [t]; rw [Real.sq_sqrt (by positivity)]
  have htlo : (k : ℝ) ≤ t := by
    have h := Real.sqrt_le_sqrt (show (k : ℝ) ^ 2 ≤ n by
      dsimp [n]
      push_cast
      linarith [show (0 : ℝ) ≤ j by positivity])
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg hkr0] at h
  have hthi : t ≤ (k : ℝ) + 1 := by
    have h := Real.sqrt_le_sqrt (show (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by
      dsimp [n]
      push_cast
      have hjr : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
      nlinarith)
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at h
  have ht : 2 ≤ t := hkr.trans htlo
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hw : 0 ≤ w := sub_nonneg.mpr htlo
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hNat : Nat.sqrt n = k := Nat.sqrt_add_eq' k (by omega)
  let a := -(1 / 2 : ℝ) + 1 / (2 * t)
  have hsmall : 1 / (2 * t) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    linarith
  have ha : |a| ≤ 1 := by
    dsimp [a]
    exact abs_le.mpr ⟨by linarith [show 0 ≤ 1 / (2 * t) by positivity], by linarith⟩
  have hwabs : |-w| ≤ 1 := by rw [abs_neg, abs_of_nonneg hw]; exact hw1
  have hf1 := approximation_error ht ha hn
  have hf2 := approximation_error ht hwabs hn
  have hS : shiftedRoot n = t + a := by
    change t - (t - 1) / (2 * t) = _
    dsimp [a]
    field_simp
    <;> ring
  have hF : t + -w = (k : ℝ) := by dsimp [w]; ring
  rw [← hS] at hf1
  rw [hF] at hf2
  let model := coefficientZero w + linearTerm (-w) / t + (quadraticTerm (-w) + 9 / 160) / t ^ 2
  have he :
      increment n - model =
        (approximation n k -
            ((2 * t ^ 2 + 1) * (Real.log t + Real.eulerMascheroniConstant) - t ^ 2 +
              constantTerm (-w) + linearTerm (-w) / t + quadraticTerm (-w) / t ^ 2)) -
          (approximation n (shiftedRoot n) -
            ((2 * t ^ 2 + 1) * (Real.log t + Real.eulerMascheroniConstant) - t ^ 2 +
              constantTerm a + linearTerm a / t + quadraticTerm a / t ^ 2)) -
          (1 / (48 * t ^ 4) - 1 / (32 * t ^ 6)) := by
    unfold increment correctionOne correctionTwo
    rw [hNat]
    dsimp only [model, a]
    unfold coefficientZero constantTerm linearTerm quadraticTerm
    field_simp
    ring
  have h48 : 1 / (48 * t ^ 4) ≤ 1 / (2 * t ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hh := mul_nonneg (pow_nonneg htpos.le 3) (show 0 ≤ 48 * t - 2 by linarith)
    linarith
  have h32 : 1 / (32 * t ^ 6) ≤ 1 / (2 * t ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hh : 1 ≤ t ^ 3 := by
      have ht1 : 1 ≤ t := by linarith
      have h : (1 : ℝ) ^ 3 ≤ t ^ 3 := by gcongr
      simpa using h
    have hh' := mul_nonneg (pow_nonneg htpos.le 3) (show 0 ≤ 32 * t ^ 3 - 2 by linarith)
    linarith
  have hsmallerr : |1 / (48 * t ^ 4) - 1 / (32 * t ^ 6)| ≤ 1 / t ^ 3 := by
    apply abs_le.mpr
    have hp48 : 0 ≤ 1 / (48 * t ^ 4) := by positivity
    have hp32 : 0 ≤ 1 / (32 * t ^ 6) := by positivity
    have hh : 1 / (2 * t ^ 3) ≤ 1 / t ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [pow_pos htpos 3]
    constructor <;> linarith
  change |increment n - model| ≤ _
  rw [he]
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  refine (htri _ _).trans ?_
  apply le_trans (add_le_add ((htri _ _).trans (add_le_add hf2 hf1)) hsmallerr)
  field_simp
  norm_num

private theorem polynomialSubstitution_error {u w : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    let v := w + u * w ^ 2 / 2
    |(coefficientZero v + coefficientOne v * u + coefficientTwo v * u ^ 2) -
      (coefficientZero w + linearTerm (-w) * u +
        (quadraticTerm (-w) + 9 / 160 - w * linearTerm (-w)) * u ^ 2)| ≤ 6 * u ^ 3 := by
  dsimp only
  let v := w + u * w ^ 2 / 2
  let rem := w ^ 3 - 5 * w ^ 5 / 3 + u * w ^ 4 / 4 - 11 * (u * w ^ 6) / 6 -
    2 * (u ^ 2 * w ^ 7) / 3 - (u ^ 3 * w ^ 8) / 12
  change |(coefficientZero v + coefficientOne v * u + coefficientTwo v * u ^ 2) -
      (coefficientZero w + linearTerm (-w) * u +
        (quadraticTerm (-w) + 9 / 160 - w * linearTerm (-w)) * u ^ 2)| ≤ _
  have he :
      (coefficientZero v + coefficientOne v * u + coefficientTwo v * u ^ 2) -
        (coefficientZero w + linearTerm (-w) * u +
          (quadraticTerm (-w) + 9 / 160 - w * linearTerm (-w)) * u ^ 2) = u ^ 3 * rem := by
    dsimp [v, rem, coefficientZero, coefficientOne, coefficientTwo, linearTerm, quadraticTerm]
    ring
  have hwp (p : ℕ) : w ^ p ≤ 1 := by
    have h : w ^ p ≤ (1 : ℝ) ^ p := by gcongr
    simpa using h
  have hup (p : ℕ) : u ^ p ≤ 1 := by
    have h : u ^ p ≤ (1 : ℝ) ^ p := by gcongr
    simpa using h
  have hpart (p q : ℕ) : u ^ p * w ^ q ≤ 1 := by
    simpa using mul_le_mul (hup p) (hwp q) (pow_nonneg hw q) (by norm_num : (0 : ℝ) ≤ 1)
  have hbound : |rem| ≤ 6 := by
    apply abs_le.mpr
    dsimp [rem]
    have h0 : 0 ≤ w ^ 3 := by positivity
    have h1 : 0 ≤ w ^ 5 := by positivity
    have h2 : 0 ≤ u * w ^ 4 := by positivity
    have h3 : 0 ≤ u * w ^ 6 := by positivity
    have h4 : 0 ≤ u ^ 2 * w ^ 7 := by positivity
    have h5 : 0 ≤ u ^ 3 * w ^ 8 := by positivity
    constructor <;> linarith [hwp 3, hwp 5, hpart 1 4, hpart 1 6, hpart 2 7, hpart 3 8]
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg hu 3)]
  calc
    _ ≤ u ^ 3 * 6 := by gcongr
    _ = _ := by ring

private theorem reciprocalSubstitution_error {u w : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    let r := u / (1 + u * w)
    |(linearTerm (-w) * r + (quadraticTerm (-w) + 9 / 160) * r ^ 2) -
      (linearTerm (-w) * u + (quadraticTerm (-w) + 9 / 160 -
        w * linearTerm (-w)) * u ^ 2)| ≤ 24 * u ^ 3 := by
  dsimp only
  let r := u / (1 + u * w)
  let A := linearTerm (-w)
  let B := quadraticTerm (-w) + 9 / 160
  change |(A * r + B * r ^ 2) - (A * u + (B - w * A) * u ^ 2)| ≤ _
  have huw : 0 ≤ u * w := mul_nonneg hu hw
  have huw1 : u * w ≤ 1 := by simpa using mul_le_mul hu1 hw1 hw (by norm_num : (0 : ℝ) ≤ 1)
  have hden : 0 < 1 + u * w := by linarith
  have hden_ne : 1 + u * w ≠ 0 := ne_of_gt hden
  have hr : r - u + w * u ^ 2 = u ^ 3 * w ^ 2 / (1 + u * w) := by
    dsimp [r]
    field_simp
    ring
  have hr2 : r ^ 2 - u ^ 2 = -(u ^ 3 * w * (2 + u * w) / (1 + u * w) ^ 2) := by
    dsimp [r]
    field_simp
    ring
  have hwp (p : ℕ) : w ^ p ≤ 1 := by
    have h : w ^ p ≤ (1 : ℝ) ^ p := by gcongr
    simpa using h
  have hA : |A| ≤ 6 := by
    dsimp [A, linearTerm]
    have h0 : 0 ≤ w ^ 2 := by positivity
    have h1 : 0 ≤ w ^ 3 := by positivity
    apply abs_le.mpr
    constructor <;> nlinarith only [hw, hw1, h0, h1, hwp 2, hwp 3]
  have hB : |B| ≤ 6 := by
    dsimp [B, quadraticTerm]
    have h0 : 0 ≤ w ^ 2 := by positivity
    have h1 : 0 ≤ w ^ 3 := by positivity
    have h2 : 0 ≤ w ^ 4 := by positivity
    apply abs_le.mpr
    constructor <;> nlinarith only [hw, hw1, h0, h1, h2, hwp 2, hwp 3, hwp 4]
  have habr : |r - u + w * u ^ 2| ≤ u ^ 3 := by
    rw [hr, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ u ^ 3 * 1 := by gcongr; exact hwp 2
      _ ≤ _ := by gcongr; linarith
  have habr2 : |r ^ 2 - u ^ 2| ≤ 3 * u ^ 3 := by
    rw [hr2, abs_neg, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (pow_pos hden 2)).2
    calc
      _ ≤ u ^ 3 * 1 * 3 := by gcongr; linarith
      _ = (3 * u ^ 3) * 1 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (u * w)]
  have he :
      (A * r + B * r ^ 2) - (A * u + (B - w * A) * u ^ 2) =
        A * (r - u + w * u ^ 2) + B * (r ^ 2 - u ^ 2) := by ring
  rw [he]
  calc
    _ ≤ |A * (r - u + w * u ^ 2)| + |B * (r ^ 2 - u ^ 2)| := abs_add_le _ _
    _ ≤ 6 * u ^ 3 + 6 * (3 * u ^ 3) := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

theorem squareBlock_increment_error (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ 2 * k) :
    |increment (k ^ 2 + j) - polynomialIncrement k ((j : ℝ) / (2 * k))| ≤
      79 / (k : ℝ) ^ 3 := by
  let t := Real.sqrt (k ^ 2 + j : ℕ)
  let w := t - k
  let u := (1 : ℝ) / k
  let v := (j : ℝ) / (2 * k)
  let p := coefficientZero w + linearTerm (-w) / t +
    (quadraticTerm (-w) + 9 / 160) / t ^ 2
  let q := coefficientZero w + linearTerm (-w) * u +
    (quadraticTerm (-w) + 9 / 160 - w * linearTerm (-w)) * u ^ 2
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkrpos : (0 : ℝ) < k := by linarith
  have hkrne : (k : ℝ) ≠ 0 := ne_of_gt hkrpos
  have htsq : t ^ 2 = (k : ℝ) ^ 2 + j := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have htlo : (k : ℝ) ≤ t := by
    have hx := Real.sqrt_le_sqrt (show (k : ℝ) ^ 2 ≤ (k ^ 2 + j : ℕ) by
      push_cast
      linarith [show (0 : ℝ) ≤ j by positivity])
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hkrpos] at hx
  have hthi : t ≤ (k : ℝ) + 1 := by
    have hx := Real.sqrt_le_sqrt (show ((k ^ 2 + j : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by
      push_cast
      have hjr : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
      nlinarith)
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at hx
  have hw : 0 ≤ w := sub_nonneg.mpr htlo
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_iff₀ hkrpos).2
    linarith
  have hvt : v = w + u * w ^ 2 / 2 := by
    dsimp [v, w, u]
    field_simp
    <;> nlinarith
  have hrt : u / (1 + u * w) = 1 / t := by
    have htpos : t ≠ 0 := ne_of_gt (hkrpos.trans_le htlo)
    have hden : 1 + u * w ≠ 0 := by positivity
    calc
      _ = 1 / ((k : ℝ) + w) := by dsimp only [u]; field_simp
      _ = _ := by dsimp [w]; congr 1 <;> ring
  have hp : |increment (k ^ 2 + j) - p| ≤ 49 / t ^ 3 := squareBlock_increment_model k j hk hj
  have hq : |p - q| ≤ 24 * u ^ 3 := by
    have h := reciprocalSubstitution_error hu hu1 hw hw1
    dsimp only at h
    rw [hrt] at h
    unfold p q
    convert h using 2 <;> ring
  have hpq : |q - polynomialIncrement k v| ≤ 6 * u ^ 3 := by
    rw [abs_sub_comm]
    have h := polynomialSubstitution_error hu hu1 hw hw1
    dsimp only at h
    rw [← hvt] at h
    unfold q polynomialIncrement
    convert h using 2 <;> dsimp [u] <;> ring
  have htbound : 49 / t ^ 3 ≤ 49 * u ^ 3 := by
    have ht3 : (k : ℝ) ^ 3 ≤ t ^ 3 := by gcongr
    have hi := one_div_le_one_div_of_le (pow_pos hkrpos 3) ht3
    have he : 49 * u ^ 3 = 49 * (1 / (k : ℝ) ^ 3) := by dsimp [u]; ring
    rw [he]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 49)
  change |increment (k ^ 2 + j) - polynomialIncrement k v| ≤ _
  have hsplit : increment (k ^ 2 + j) - polynomialIncrement k v =
      (increment (k ^ 2 + j) - p) + (p - q) + (q - polynomialIncrement k v) := by ring
  rw [hsplit]
  have htarg : 79 / (k : ℝ) ^ 3 = 79 * u ^ 3 := by dsimp [u]; ring
  rw [htarg]
  apply (abs_add_le _ _).trans
  linarith [abs_add_le (increment (k ^ 2 + j) - p) (p - q)]

private theorem difference_of_sums_le {count : ℕ} {f g : ℕ → ℝ} {bound : ℝ}
    (h : ∀ j < count, |f j - g j| ≤ bound) :
    |(∑ j ∈ range count, f j) - ∑ j ∈ range count, g j| ≤ count * bound := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range count, |f j - g j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range count, bound := sum_le_sum (fun j hj => h j (mem_range.mp hj))
    _ = _ := by simp

noncomputable def blockSum (k count : ℕ) : ℝ :=
  ∑ j ∈ range count, increment (k ^ 2 + j)

theorem full_block_error (k : ℕ) (hk : 2 ≤ k) :
    |blockSum k (2 * k + 1) - 107 / (240 * (k : ℝ))| ≤
      300 / (k : ℝ) ^ 2 := by
  let middle := ∑ j ∈ range (2 * k + 1), polynomialIncrement k ((j : ℝ) / (2 * k))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : |blockSum k (2 * k + 1) - middle| ≤ (2 * (k : ℝ) + 1) * (79 / (k : ℝ) ^ 3) := by
    unfold blockSum middle
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (difference_of_sums_le (count := 2 * k + 1) fun j hj =>
        squareBlock_increment_error k j hk (by omega))
  have hs' : |blockSum k (2 * k + 1) - middle| ≤ 237 / (k : ℝ) ^ 2 := by
    refine hs.trans ?_
    field_simp
    nlinarith
  have he : middle = 107 / (240 * (k : ℝ)) - 1 / (96 * (k : ℝ) ^ 2) -
      5 / (36 * (k : ℝ) ^ 3) + 1 / (180 * (k : ℝ) ^ 5) := by
    exact fullBlock_coefficient k (by omega)
  have hd : |middle - 107 / (240 * (k : ℝ))| ≤ 3 / (k : ℝ) ^ 2 := by
    rw [he]
    have h1 : 0 ≤ 1 / (96 * (k : ℝ) ^ 2) := by positivity
    have h2 : 0 ≤ 5 / (36 * (k : ℝ) ^ 3) := by positivity
    have h3 : 0 ≤ 1 / (180 * (k : ℝ) ^ 5) := by positivity
    have h1' : 1 / (96 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (k : ℝ)]
    have h2' : 5 / (36 * (k : ℝ) ^ 3) ≤ 1 / (k : ℝ) ^ 2 := by
      field_simp
      nlinarith
    have h3' : 1 / (180 * (k : ℝ) ^ 5) ≤ 1 / (k : ℝ) ^ 2 := by
      field_simp
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
        simpa using (show (1 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 by gcongr)
      linarith
    apply abs_le.mpr
    simp only [div_eq_mul_inv] at h1 h2 h3 h1' h2' h3' ⊢
    constructor <;> linarith
  refine (abs_sub_le _ middle _).trans ?_
  simp only [div_eq_mul_inv] at hs' hd ⊢
  linarith [show 0 ≤ ((k : ℝ) ^ 2)⁻¹ by positivity]

private theorem coefficient_bounds {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |coefficientZero v| ≤ 5 ∧ |coefficientOne v| ≤ 4 ∧ |coefficientTwo v| ≤ 3 := by
  have hpow (i : ℕ) : 0 ≤ v ^ i ∧ v ^ i ≤ 1 := by
    refine ⟨pow_nonneg hv _, ?_⟩
    simpa using (show v ^ i ≤ (1 : ℝ) ^ i by gcongr)
  have h2 := hpow 2
  have h3 := hpow 3
  have h4 := hpow 4
  unfold coefficientZero coefficientOne coefficientTwo
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem partial_block_grid_error (k count : ℕ) (hk : 2 ≤ k) (hc : count ≤ 2 * k) :
    |blockSum k count + (4 / 3 : ℝ) * k * phase ((count : ℝ) / (2 * k))| ≤ 60 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hcr : (count : ℝ) ≤ 2 * k := by exact_mod_cast hc
  have hgrid (j : ℕ) (hj : j ≤ count) : (j : ℝ) / (2 * k) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).2
    have hjr : (j : ℝ) ≤ count := by exact_mod_cast hj
    linarith
  let middle := ∑ j ∈ range count, coefficientZero ((j : ℝ) / (2 * k))
  have hdiff : |blockSum k count - middle| ≤ count *
      (79 / (k : ℝ) ^ 3 + 4 / (k : ℝ) + 3 / (k : ℝ) ^ 2) := by
    unfold blockSum middle
    apply difference_of_sums_le
    intro j hj
    let v := (j : ℝ) / (2 * k)
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hv1 : v ≤ 1 := hgrid j hj.le
    have hi := squareBlock_increment_error k j hk (hj.le.trans hc)
    have hp := coefficient_bounds hv hv1
    have h : polynomialIncrement k v - coefficientZero v =
        coefficientOne v / k + coefficientTwo v / (k : ℝ) ^ 2 := by unfold polynomialIncrement; ring
    have hd : |polynomialIncrement k v - coefficientZero v| ≤
        4 / (k : ℝ) + 3 / (k : ℝ) ^ 2 := by
      rw [h]
      apply (abs_add_le _ _).trans
      rw [abs_div, abs_div, abs_of_pos hkpos, abs_of_pos (pow_pos hkpos 2)]
      gcongr
      · exact hp.2.1
      · exact hp.2.2
    simpa only [add_assoc] using
      (abs_sub_le _ (polynomialIncrement k v) _).trans (add_le_add hi hd)
  have hdiff' : |blockSum k count - middle| ≤ 51 := by
    refine hdiff.trans ?_
    calc
      _ ≤ 2 * (k : ℝ) * (79 / (k : ℝ) ^ 3 + 4 / (k : ℝ) + 3 / (k : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right hcr
        positivity
      _ = 158 / (k : ℝ) ^ 2 + 8 + 6 / (k : ℝ) := by field_simp; ring
      _ ≤ 51 := by
        have h0 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
        have h1 : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        simp only [div_eq_mul_inv] at h0 h1 ⊢
        linarith
  let x := (count : ℝ) / (2 * k)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := hgrid count le_rfl
  have he : middle + (4 / 3 : ℝ) * k * phase x = x ^ 2 - x - x / (6 * k) := by
    unfold middle x
    rw [partialBlock_phase k count (by omega)]
    field_simp
    ring
  have hsmall : |middle + (4 / 3 : ℝ) * k * phase x| ≤ 3 := by
    rw [he]
    have hx82 : x / (6 * k) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 6 * (k : ℝ))).2
      linarith
    have hx90 : 0 ≤ x / (6 * k) := by positivity
    have hx2 : x ^ 2 ≤ 1 := by
      simpa using (show x ^ 2 ≤ (1 : ℝ) ^ 2 by gcongr)
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg x]
  change |blockSum k count + (4 / 3 : ℝ) * k * phase x| ≤ _
  rw [show blockSum k count + (4 / 3 : ℝ) * k * phase x =
    (blockSum k count - middle) + (middle + (4 / 3 : ℝ) * k * phase x) by ring]
  apply (abs_add_le _ _).trans
  linarith

private theorem phase_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : |phase x| ≤ 3 := by
  have hp (n : ℕ) : 0 ≤ x ^ n ∧ x ^ n ≤ 1 := by
    exact ⟨pow_nonneg hx n, by simpa using (show x ^ n ≤ (1 : ℝ) ^ n by gcongr)⟩
  unfold phase
  exact abs_le.mpr ⟨by linarith [(hp 2).2, (hp 3).1], by linarith [(hp 2).1, (hp 3).2]⟩

private theorem phase_lipschitz {v w : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) : |phase v - phase w| ≤ 4 * |v - w| := by
  have he : phase v - phase w =
      (v - w) * (v ^ 2 + v * w + w ^ 2 - 3 * (v + w) / 2 + 1 / 2) := by
    unfold phase
    ring
  have hv2 : v ^ 2 ≤ 1 := by simpa using (show v ^ 2 ≤ (1 : ℝ) ^ 2 by gcongr)
  have hw2 : w ^ 2 ≤ 1 := by simpa using (show w ^ 2 ≤ (1 : ℝ) ^ 2 by gcongr)
  have hprod0 : 0 ≤ v * w := mul_nonneg hv hw
  have hprod1 : v * w ≤ 1 := by
    simpa using mul_le_mul hv1 hw1 hw (by norm_num : (0 : ℝ) ≤ 1)
  have hab : |v ^ 2 + v * w + w ^ 2 - 3 * (v + w) / 2 + 1 / 2| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg v, sq_nonneg w]
  rw [he, abs_mul, mul_comm 4]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

theorem partial_block_error (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ 2 * k) :
    let t := Real.sqrt (k ^ 2 + j : ℕ)
    |blockSum k j + (4 / 3 : ℝ) * t * phase (t - k)| ≤ 70 := by
  dsimp only
  let t := Real.sqrt (k ^ 2 + j : ℕ)
  let w := t - k
  let v := (j : ℝ) / (2 * k)
  change |blockSum k j + (4 / 3 : ℝ) * t * phase w| ≤ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have htlo : (k : ℝ) ≤ t := by
    have h := Real.sqrt_le_sqrt (show (k : ℝ) ^ 2 ≤ (k ^ 2 + j : ℕ) by
      push_cast
      linarith [show (0 : ℝ) ≤ j by positivity])
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hkpos] at h
  have hthi : t ≤ (k : ℝ) + 1 := by
    have h := Real.sqrt_le_sqrt (show ((k ^ 2 + j : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by
      push_cast
      have hjr : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
      nlinarith)
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at h
  have htsq : t ^ 2 = (k : ℝ) ^ 2 + j := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hw : 0 ≤ w := sub_nonneg.mpr htlo
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 := by
    dsimp [v]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).2
    have hjr : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
    linarith
  have hstep : v - w = w ^ 2 / (2 * k) := by dsimp [v,w]; field_simp <;> nlinarith
  have hw2 : w ^ 2 ≤ 1 := by simpa using (show w ^ 2 ≤ (1 : ℝ) ^ 2 by gcongr)
  have habstep : |v - w| ≤ 1 / (2 * (k : ℝ)) := by
    rw [hstep, abs_of_nonneg (by positivity)]
    gcongr
  have hphase := phase_lipschitz hv hv1 hw hw1
  have hd : |phase w - phase v| ≤ 4 * (1 / (2 * (k : ℝ))) := by
    rw [abs_sub_comm]
    exact hphase.trans (mul_le_mul_of_nonneg_left habstep (by norm_num))
  have hpd : |(4 / 3 : ℝ) * k * (phase w - phase v)| ≤ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (4 / 3 : ℝ) * k)]
    calc
      _ ≤ (4 / 3 : ℝ) * k * (4 * (1 / (2 * (k : ℝ)))) := by gcongr
      _ ≤ _ := by field_simp <;> norm_num
  have hfd : |(4 / 3 : ℝ) * w * phase w| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 / 3 : ℝ) * w)]
    calc
      _ ≤ (4 / 3 : ℝ) * 1 * 3 := by gcongr; exact phase_bound hw hw1
      _ = _ := by norm_num
  have hg := partial_block_grid_error k j hk hj
  have ht_eq : t = k + w := by dsimp [w]; ring
  rw [ht_eq]
  rw [show blockSum k j + (4 / 3 : ℝ) * (k + w) * phase w =
    (blockSum k j + (4 / 3 : ℝ) * k * phase v) +
      (4 / 3 : ℝ) * k * (phase w - phase v) + (4 / 3 : ℝ) * w * phase w by ring]
  apply (abs_add_le _ _).trans
  linarith [abs_add_le (blockSum k j + (4 / 3 : ℝ) * k * phase v)
    ((4 / 3 : ℝ) * k * (phase w - phase v))]

private theorem square_tail_bound (count : ℕ) :
    (∑ i ∈ range count, (1 : ℝ) / ((i : ℝ) + 2) ^ 2) ≤ 1 := by
  let f : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  calc
    _ ≤ ∑ i ∈ range count, (f i - f (i + 1)) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      have h0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h1 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      field_simp
      nlinarith
    _ = f 0 - f count := sum_range_sub' _ _
    _ ≤ _ := by
      simp only [f, Nat.cast_zero, zero_add, div_one]
      linarith [show 0 ≤ (1 : ℝ) / ((count : ℝ) + 1) by positivity]

private theorem log_step (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hp : 0 < x + 1 := by linarith
  have upper := Real.log_le_sub_one_of_pos (div_pos hp hx)
  have lower := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hp.ne' hx.ne'] at upper
  rw [Real.log_div hx.ne' hp.ne'] at lower
  have h1 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp <;> ring
  rw [h1] at upper
  rw [h2] at lower
  exact ⟨by linarith, upper⟩

private theorem harmonic_tail_log (count : ℕ) :
    |(∑ i ∈ range count, (1 : ℝ) / ((i : ℝ) + 2)) - Real.log ((count : ℝ) + 2)| ≤ 1 := by
  let E : ℕ → ℝ := fun n => (∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 2)) -
    Real.log ((n : ℝ) + 2) + Real.log 2
  have hE (n : ℕ) : 0 ≤ E n ∧ E n ≤ 1 / 2 - 1 / ((n : ℝ) + 2) := by
    induction n with
    | zero => norm_num [E]
    | succ n ih =>
      have h := log_step ((n : ℝ) + 2) (by positivity)
      simp only [E, sum_range_succ, Nat.cast_succ]
      rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 2 + 1 by ring]
      unfold E at ih
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have h := hE count
  have hinv : 0 ≤ 1 / ((count : ℝ) + 2) := by positivity
  unfold E at h
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem full_blocks_tail (k : ℕ) (hk : 2 ≤ k) :
    |(∑ n ∈ range (k ^ 2), increment n) - 107 / 240 * Real.log k| ≤
      301 + |∑ n ∈ range 4, increment n| := by
  let tail := k - 2
  have hk_eq : 2 + tail = k := by dsimp [tail]; omega
  let P : ℝ := ∑ i ∈ range 4, increment i
  let S := ∑ i ∈ range tail, (1 : ℝ) / ((i : ℝ) + 2)
  let B := ∑ i ∈ range tail, blockSum (i + 2) (2 * (i + 2) + 1)
  have hcut : (∑ n ∈ range (k ^ 2), increment n) = P + B := by
    rw [← hk_eq, sum_before_square, sum_range_add]
    rw [← sum_before_square increment 2]
    simp only [P, B, blockSum, Nat.add_comm]
    norm_num
  have hB : |B - (107 / 240 : ℝ) * S| ≤ 300 := by
    unfold B S
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range tail, (300 : ℝ) * (1 / ((i : ℝ) + 2) ^ 2) := by
        apply sum_le_sum
        intro i _
        have h := full_block_error (i + 2) (by omega)
        push_cast at h
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        rw [show (107 : ℝ) / (240 * ((i : ℝ) + 2)) =
          (107 / 240) * (1 / ((i : ℝ) + 2)) by field_simp] at h
        simpa only [div_eq_mul_inv, one_mul] using h
      _ ≤ 300 := by
        rw [← mul_sum]
        simpa using mul_le_mul_of_nonneg_left (square_tail_bound tail) (by norm_num : (0 : ℝ) ≤ 300)
  have hklog : Real.log ((tail : ℝ) + 2) = Real.log k := by
    congr 1
    rw [← Nat.cast_two, ← Nat.cast_add, Nat.add_comm]
    exact_mod_cast hk_eq
  have hS : |S - Real.log k| ≤ 1 := by
    unfold S
    rw [← hklog]
    exact harmonic_tail_log tail
  have hS' : |(107 / 240 : ℝ) * (S - Real.log k)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (107 / 240 : ℝ))]
    linarith
  rw [hcut, show P + B - 107 / 240 * Real.log k =
    P + (B - (107 / 240 : ℝ) * S) + (107 / 240 : ℝ) * (S - Real.log k) by ring]
  apply (abs_add_le _ _).trans
  change _ ≤ 301 + |P|
  linarith [abs_add_le P (B - (107 / 240 : ℝ) * S)]

private theorem floor_sqrt_eq (n : ℕ) : ⌊Real.sqrt n⌋₊ = Nat.sqrt n := by
  have h0 : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := by positivity
  have h1 : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by positivity
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  constructor
  · have h : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have hh := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg h0] at hh
  · have h : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' n
    have hh := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ n) h
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg h1] at hh

private theorem fitError_large (n : ℕ) (hn : 4 ≤ n) :
    |fitError n| ≤ 472 + |∑ j ∈ range 4, increment j| + |increment 0| := by
  let k := Nat.sqrt n
  let j := n - k ^ 2
  let t := Real.sqrt n
  let w := t - k
  have hk : 2 ≤ k := Nat.le_sqrt'.2 hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hksq : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_eq : n = k ^ 2 + j := by dsimp [j]; omega
  have hj : j ≤ 2 * k := by
    have hlt := Nat.lt_succ_sqrt' n
    change n < (k + 1) ^ 2 at hlt
    rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring] at hlt
    omega
  have htlo : (k : ℝ) ≤ t := by
    have hkr : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hksq
    have hh := Real.sqrt_le_sqrt hkr
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hkpos] at hh
  have hthi : t ≤ (k : ℝ) + 1 := by
    have hle : n ≤ (k + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
    have hr : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hle
    have hh := Real.sqrt_le_sqrt hr
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at hh
  have htn : 0 < t := hkpos.trans_le htlo
  have hlog_pos : 0 ≤ Real.log t - Real.log k := by
    exact sub_nonneg.mpr (Real.log_le_log hkpos htlo)
  have hlog_le : Real.log t - Real.log k ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos htn hkpos)
    rw [Real.log_div htn.ne' hkpos.ne'] at hh
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hr : t / (k : ℝ) ≤ 2 := (div_le_iff₀ hkpos).2 (by linarith)
    linarith
  have hlogn : Real.log (n : ℝ) = 2 * Real.log t := by
    have h : t ^ 2 = n := Real.sq_sqrt (by positivity)
    rw [← h, Real.log_pow]
    norm_num
  have hlogfix : |(107 / 240 : ℝ) * Real.log k - 107 / 480 * Real.log n| ≤ 1 := by
    rw [hlogn]
    apply abs_le.mpr
    constructor <;> linarith
  have hpartial : |blockSum k j + (4 / 3 : ℝ) * t * phase w| ≤ 70 := by
    have h := partial_block_error k j hk hj
    dsimp only at h
    simpa only [← hn_eq, t, w] using h
  have hcut : (∑ i ∈ range n, increment i) =
      (∑ i ∈ range (k ^ 2), increment i) + blockSum k j := by
    calc
      _ = ∑ i ∈ range (k ^ 2 + j), increment i := by rw [← hn_eq]
      _ = _ := by rw [sum_range_add]; rfl
  have hn_bound : |increment n| ≤ 100 := by
    let v := (j : ℝ) / (2 * k)
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hv1 : v ≤ 1 := by
      dsimp [v]
      apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).2
      have hjr : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
      linarith
    have hp := coefficient_bounds hv hv1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk2 : 1 ≤ (k : ℝ) ^ 2 := by
      simpa using (show (1 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 by gcongr)
    have hk3 : 1 ≤ (k : ℝ) ^ 3 := by
      simpa using (show (1 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 by gcongr)
    have hinc : |increment n - polynomialIncrement k v| ≤ 79 := by
      refine (by simpa only [← hn_eq, v] using squareBlock_increment_error k j hk hj :
        |increment n - polynomialIncrement k v| ≤ 79 / (k : ℝ) ^ 3).trans ?_
      exact (div_le_iff₀ (pow_pos hkpos 3)).2 (by linarith)
    have h1 : |coefficientOne v / k| ≤ 4 := by
      rw [abs_div, abs_of_pos hkpos]
      exact (div_le_iff₀ hkpos).2 (by linarith [hp.2.1])
    have h2 : |coefficientTwo v / (k : ℝ) ^ 2| ≤ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hkpos 2)]
      exact (div_le_iff₀ (pow_pos hkpos 2)).2 (by linarith [hp.2.2])
    have hpol : |polynomialIncrement k v| ≤ 12 := by
      unfold polynomialIncrement
      apply (abs_add_le _ _).trans
      linarith [abs_add_le (coefficientZero v) (coefficientOne v / k), hp.1]
    have htri := abs_sub_le (increment n) (polynomialIncrement k v) (0 : ℝ)
    simp only [sub_zero] at htri
    linarith
  have hstart :
      (∑ i ∈ range n, increment (i + 1)) =
        (∑ i ∈ range n, increment i) + increment n - increment 0 := by
    linarith [sum_range_succ increment n, sum_range_succ' increment n]
  unfold fitError
  rw [floor_sqrt_eq, divisorSummatory_cancels]
  change |(∑ i ∈ range n, increment (i + 1)) + (4 / 3 : ℝ) * t * phase w -
    107 / 480 * Real.log n| ≤ _
  rw [hstart, hcut]
  let A := (∑ i ∈ range (k ^ 2), increment i) - 107 / 240 * Real.log k
  let B := blockSum k j + (4 / 3 : ℝ) * t * phase w
  let C := (107 / 240 : ℝ) * Real.log k - 107 / 480 * Real.log n
  have he : (∑ i ∈ range (k ^ 2), increment i) + blockSum k j + increment n - increment 0 +
      (4 / 3 : ℝ) * t * phase w - 107 / 480 * Real.log n =
    A + B + C + increment n + -increment 0 := by dsimp [A, B, C]; ring
  rw [he]
  have hfull : |A| ≤ 301 + |∑ i ∈ range 4, increment i| := full_blocks_tail k hk
  have hb : |B| ≤ 70 := hpartial
  have hc : |C| ≤ 1 := hlogfix
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith [abs_add_le A B, abs_add_le (A + B) C, abs_add_le (A + B + C) (increment n)]

theorem fitError_bounded : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |fitError n| ≤ C := by
  let C := (472 : ℝ) + |∑ j ∈ range 4, increment j| + |increment 0|
  let small := ∑ j ∈ range 4, |fitError j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsmall : 0 ≤ small := by dsimp [small]; positivity
  refine ⟨C + small, ?_⟩
  intro n _
  by_cases hn : 4 ≤ n
  · have h := fitError_large n hn
    change |fitError n| ≤ C at h
    linarith
  · have hmem : n ∈ range 4 := mem_range.mpr (by omega)
    have h : |fitError n| ≤ small :=
      single_le_sum (f := fun j => |fitError j|) (fun _ _ => abs_nonneg _) hmem
    linarith

theorem first_sine_coefficient :
    2 * (∫ x : ℝ in (0 : ℝ)..1, (-(4 / 3 : ℝ) * phase x) * Real.sin (2 * Real.pi * x)) =
      -2 / Real.pi ^ 3 := by
  let a := 2 * Real.pi
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let primitive : ℝ → ℝ := fun x =>
    -(phase x * Real.cos (a * x)) / a +
      (3 * x ^ 2 - 3 * x + 1 / 2) * Real.sin (a * x) / a ^ 2 +
      (6 * x - 3) * Real.cos (a * x) / a ^ 3 -
      6 * Real.sin (a * x) / a ^ 4
  have hderiv (x : ℝ) : HasDerivAt primitive (phase x * Real.sin (a * x)) x := by
    have hid := hasDerivAt_id x
    have hlin : HasDerivAt (fun y : ℝ => a * y) a x := by simpa using hid.const_mul a
    have hs := (Real.hasDerivAt_sin (a * x)).comp x hlin
    have hc := (Real.hasDerivAt_cos (a * x)).comp x hlin
    have hq : HasDerivAt phase (3 * x ^ 2 - 3 * x + 1 / 2) x := by
      unfold phase
      apply (((hid.pow 3).sub (((hid.pow 2).const_mul 3).div_const 2)).add
        (hid.div_const 2)).congr_deriv
      simp only [id_eq] <;> ring
    have hq1 : HasDerivAt (fun y : ℝ => 3 * y ^ 2 - 3 * y + 1 / 2) (6 * x - 3) x := by
      apply ((((hid.pow 2).const_mul 3).sub (hid.const_mul 3)).add_const (1 / 2)).congr_deriv
      simp only [id_eq] <;> ring
    have hq2 : HasDerivAt (fun y : ℝ => 6 * y - 3) 6 x := by
      simpa using (hid.const_mul 6).sub_const 3
    convert (((((hq.mul hc).neg.div_const a).add ((hq1.mul hs).div_const (a ^ 2))).add
      ((hq2.mul hc).div_const (a ^ 3))).sub ((hs.const_mul 6).div_const (a ^ 4))) using 1
    all_goals
      first
      | rfl
      | (funext y; rfl)
      | (simp only [Function.comp_apply]; field_simp; ring)
  have hcont : Continuous (fun x : ℝ => phase x * Real.sin (a * x)) := by
    unfold phase
    fun_prop
  have hi : (∫ x : ℝ in (0 : ℝ)..1, phase x * Real.sin (a * x)) =
      primitive 1 - primitive 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable _ _)
  have he : primitive 1 - primitive 0 = 6 / a ^ 3 := by
    dsimp [primitive, phase]
    simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
    have hs : Real.sin a = 0 := Real.sin_two_pi
    have hc : Real.cos a = 1 := Real.cos_two_pi
    rw [hs, hc]
    ring
  change 2 * (∫ x : ℝ in (0 : ℝ)..1, (-(4 / 3 : ℝ) * phase x) * Real.sin (a * x)) = _
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hi, he]
  dsimp only [a]
  field_simp
  <;> ring

end OMA.S_mo_375739

theorem OMA.solution : type_of% @OMA.S_mo_375739.main := by
  exact ⟨OMA.S_mo_375739.fitError_bounded, OMA.S_mo_375739.first_sine_coefficient⟩
