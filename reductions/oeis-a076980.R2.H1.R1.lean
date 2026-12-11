import OMAReductions.R_oeis_a076980_R2

/-!
A putative value in the forbidden window would give an exceptionally small
linear form in `log 10` and `log x`. For bases 3 and 7, certified rational
approximations make the corresponding integer linear form strictly smaller
than one in absolute value through decimal exponent 10^24. Base 9 uses
the base 3 calculation with twice the exponent.
-/

namespace OMA.R_oeis_a076980_R2_H1_R1

open Finset

private def logSum (x : ℚ) : ℚ := ∑ i ∈ range 72, x ^ (2 * i + 1) / (2 * i + 1)

private theorem logInterval (x z l u : ℚ) (hx : 0 ≤ x) (hx' : x < 1)
    (hz : (1 + x) / (1 - x) = z) (hl : l ≤ 2 * logSum x)
    (hu : 2 * (logSum x + x ^ 145 / (1 - x ^ 2)) ≤ u) :
    (l : ℝ) ≤ Real.log (z : ℝ) ∧ Real.log (z : ℝ) ≤ (u : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x : ℝ) < 1 := by exact_mod_cast hx'
  have hzR : (1 + (x : ℝ)) / (1 - (x : ℝ)) = (z : ℝ) := by exact_mod_cast hz
  have lo := Real.sum_range_le_log_div hxR hxR' 72
  have hi := Real.log_div_le_sum_range_add hxR hxR' 72
  rw [hzR] at lo hi
  have hlR : (l : ℝ) ≤ ((2 * logSum x : ℚ) : ℝ) := by exact_mod_cast hl
  have huR : ((2 * (logSum x + x ^ 145 / (1 - x ^ 2)) : ℚ) : ℝ) ≤ u := by
    exact_mod_cast hu
  unfold logSum at hlR huR
  push_cast at hlR huR
  norm_num only at hi
  constructor <;> linarith only [lo, hi, hlR, huR]

private theorem logTwo :
    (6931471805599453094172321214581765680755001343602552541206 : ℝ) / 10 ^ 58 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599453094172321214581765680755001343602552541207 : ℝ) / 10 ^ 58 := by
  have h := logInterval (1 / 3) 2
    (6931471805599453094172321214581765680755001343602552541206 / 10 ^ 58)
    (6931471805599453094172321214581765680755001343602552541207 / 10 ^ 58)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem logThreeHalves :
    (4054651081081643819780131154643491365719904234624941976140 : ℝ) / 10 ^ 58 ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (4054651081081643819780131154643491365719904234624941976141 : ℝ) / 10 ^ 58 := by
  have h := logInterval (1 / 5) (3 / 2)
    (4054651081081643819780131154643491365719904234624941976140 / 10 ^ 58)
    (4054651081081643819780131154643491365719904234624941976141 / 10 ^ 58)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem logFiveFourths :
    (2231435513142097557662950903098345033746010855480072136712 : ℝ) / 10 ^ 58 ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (2231435513142097557662950903098345033746010855480072136713 : ℝ) / 10 ^ 58 := by
  have h := logInterval (1 / 9) (5 / 4)
    (2231435513142097557662950903098345033746010855480072136712 / 10 ^ 58)
    (2231435513142097557662950903098345033746010855480072136713 / 10 ^ 58)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem logEightSevenths :
    (1335313926245226231463436209313499745894156734989045739026 : ℝ) / 10 ^ 58 ≤ Real.log (8/7) ∧
    Real.log (8/7) ≤ (1335313926245226231463436209313499745894156734989045739027 : ℝ) / 10 ^ 58 := by
  have h := logInterval (1 / 15) (8 / 7)
    (1335313926245226231463436209313499745894156734989045739026 / 10 ^ 58)
    (1335313926245226231463436209313499745894156734989045739027 / 10 ^ 58)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem logThree : Real.log 3 = Real.log 2 + Real.log (3/2) := by
  rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3/2 : ℝ) ≠ 0)]
  norm_num

private theorem logSeven : Real.log 7 = 3 * Real.log 2 - Real.log (8/7) := by
  rw [show (7 : ℝ) = 2 ^ 3 / (8 / 7) by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num

private theorem logTen : Real.log 10 = 3 * Real.log 2 + Real.log (5/4) := by
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num

private theorem approximateThree :
    |(2698474001564141482781253 : ℝ) * Real.log 10 - 5655740495463062085907657 * Real.log 3| ≤
      4 / 10 ^ 25 := by
  rw [logTen, logThree, abs_le]
  have ⟨ha, hb⟩ := logTwo
  have ⟨hc, hd⟩ := logThreeHalves
  have ⟨he, hf⟩ := logFiveFourths
  constructor <;> linarith only [ha, hb, hc, hd, he, hf]

private theorem approximateSeven :
    |(3149582661904311914814621 : ℝ) * Real.log 10 - 3726884352791988909964645 * Real.log 7| ≤
      4 / 10 ^ 25 := by
  rw [logTen, logSeven, abs_le]
  have ⟨ha, hb⟩ := logTwo
  have ⟨hc, hd⟩ := logEightSevenths
  have ⟨he, hf⟩ := logFiveFourths
  constructor <;> linarith only [ha, hb, hc, hd, he, hf]

private theorem scaled_power_bound {k : ℕ} (hk : 100 ≤ k) : 10 ^ 80 * k ^ 10 ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
      have hscaled := Nat.pow_le_pow_left (show 100 * (k + 1) ≤ 101 * k by omega) 10
      rw [mul_pow, mul_pow] at hscaled
      norm_num only [Nat.reducePow] at hscaled
      have hnext : (k + 1) ^ 10 ≤ 10 * k ^ 10 := by omega
      calc
        10 ^ 80 * (k + 1) ^ 10 ≤ 10 ^ 80 * (10 * k ^ 10) := Nat.mul_le_mul_left _ hnext
        _ = 10 * (10 ^ 80 * k ^ 10) := by ring
        _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_left _ ih
        _ = 10 ^ (k + 1) := (pow_succ' _ _).symm

private theorem window_log_bound {k x y : ℕ} (hk : 100 ≤ k) (hx : 3 ≤ x) (hx' : x ≤ 9)
    (hl : 10 ^ k ≤ x ^ y + y ^ x) (hu : x ^ y + y ^ x < 10 ^ k + k ^ 10) :
    |(y : ℝ) * Real.log x - (k : ℝ) * Real.log 10| ≤ 2 / 10 ^ 74 := by
  have hscaled := scaled_power_bound hk
  have hy : y ≤ 4 * k := by
    have h1 : 2 ^ y ≤ x ^ y := Nat.pow_le_pow_left (by omega) y
    have h2 : 2 * 10 ^ k ≤ 16 ^ k := by
      have h16 := Nat.pow_le_pow_right (by decide : 0 < (16 : ℕ)) (show 2 ≤ k by omega)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
      rw [pow_add, pow_add]
      have ht := Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 16) t
      norm_num at *
      omega
    have h3 : x ^ y < 16 ^ k := by omega
    have h4 : (2 : ℕ) ^ y < 2 ^ (4 * k) := by rw [pow_mul]; norm_num; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h4 |>.le
  have hb : y ^ x ≤ 262144 * k ^ 10 := calc
    y ^ x ≤ (4 * k) ^ x := Nat.pow_le_pow_left hy x
    _ ≤ (4 * k) ^ 9 := Nat.pow_le_pow_right (by omega) hx'
    _ = 262144 * k ^ 9 := by rw [mul_pow]; norm_num
    _ ≤ 262144 * k ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hsmall : (10 : ℕ) ^ 74 * (262144 * k ^ 10) ≤ 10 ^ k := by omega
  let a : ℝ := (10 : ℝ) ^ k
  let b : ℝ := (x : ℝ) ^ y
  have ha : 0 < a := by positivity
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hb0 : 0 < b := pow_pos hxR _
  have hlow : a ≤ b + (262144 * (k : ℝ) ^ 10) := by
    dsimp only [a, b]
    exact_mod_cast (hl.trans (Nat.add_le_add_left hb _))
  have hhigh : b ≤ a + (k : ℝ) ^ 10 := by
    dsimp only [a, b]
    exact_mod_cast (show x ^ y ≤ 10 ^ k + k ^ 10 by omega)
  have hsmallR : (10 : ℝ) ^ 74 * (262144 * (k : ℝ) ^ 10) ≤ a := by
    dsimp only [a]
    exact_mod_cast hsmall
  have hε : (262144 * (k : ℝ) ^ 10) ≤ a / 10 ^ 74 := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [mul_comm] using hsmallR
  have hk0 : 0 ≤ (k : ℝ) ^ 10 := by positivity
  have hnear : |1 - b / a| ≤ (1 : ℝ) / 10 ^ 74 := by
    rw [abs_le]
    constructor
    · have hd : b / a ≤ 1 + 1 / 10 ^ 74 := by
        apply (div_le_iff₀ ha).2
        nlinarith only [hhigh, hε, hk0]
      linarith only [hd]
    · have hd : 1 - 1 / 10 ^ 74 ≤ b / a := by
        apply (le_div_iff₀ ha).2
        nlinarith only [hlow, hε]
      linarith only [hd]
  have hn1 : |1 - b / a| < 1 := hnear.trans_lt (by norm_num)
  have hlog := Real.abs_log_sub_add_sum_range_le hn1 0
  simp only [range_zero, sum_empty, zero_add, pow_one, sub_sub_cancel] at hlog
  have hden' : (1 / 2 : ℝ) ≤ 1 - |1 - b / a| := by linarith only [hnear]
  have hr := hlog.trans (div_le_div₀ (by positivity) hnear (by norm_num) hden' :
    |1 - b / a| / (1 - |1 - b / a|) ≤ ((1 : ℝ) / 10 ^ 74) / (1 / 2))
  rw [Real.log_div hb0.ne' ha.ne'] at hr
  dsimp [a, b] at hr
  rw [Real.log_pow, Real.log_pow] at hr
  linarith only [hr]

private theorem separation {p q k y : ℕ} {b : ℝ} (hq : 10 ^ 24 < q) (hqu : q ≤ 10 ^ 25)
    (hc : q.Coprime p) (hk : 0 < k) (hku : k ≤ 10 ^ 24) (hb : 1 ≤ Real.log b)
    (happrox : |(q : ℝ) * Real.log 10 - (p : ℝ) * Real.log b| ≤ 4 / 10 ^ 25)
    (hclose : |(y : ℝ) * Real.log b - (k : ℝ) * Real.log 10| ≤ 2 / 10 ^ 74) : False := by
  have hqR : (q : ℝ) ≤ 10 ^ 25 := by exact_mod_cast hqu
  have hkR : (k : ℝ) ≤ 10 ^ 24 := by exact_mod_cast hku
  have hterm₁ : (q : ℝ) * (2 / 10 ^ 74) ≤ 2 / 10 ^ 49 := by linarith only [hqR]
  have hterm₂ : (k : ℝ) * (4 / 10 ^ 25) ≤ 4 / 10 := by linarith only [hkR]
  let d : ℝ := (q : ℝ) * y - (p : ℝ) * k
  have hsplit : Real.log b * d =
      (q : ℝ) * ((y : ℝ) * Real.log b - (k : ℝ) * Real.log 10) +
      (k : ℝ) * ((q : ℝ) * Real.log 10 - (p : ℝ) * Real.log b) := by dsimp [d]; ring
  have hprod : |Real.log b * d| < 1 := calc
    _ ≤ |(q : ℝ) * ((y : ℝ) * Real.log b - (k : ℝ) * Real.log 10)| +
        |(k : ℝ) * ((q : ℝ) * Real.log 10 - (p : ℝ) * Real.log b)| := by
      rw [hsplit]
      exact abs_add_le ..
    _ ≤ 2 / 10 ^ 49 + 4 / 10 := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity)]
      exact add_le_add ((mul_le_mul_of_nonneg_left hclose (by positivity)).trans hterm₁)
        ((mul_le_mul_of_nonneg_left happrox (by positivity)).trans hterm₂)
    _ < 1 := by norm_num
  have hd : |d| < 1 := calc
    _ ≤ |Real.log b * d| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hb] : 0 ≤ Real.log b)]
      exact le_mul_of_one_le_left (abs_nonneg _) hb
    _ < 1 := hprod
  have hdi : |(q : ℤ) * (y : ℤ) - (p : ℤ) * (k : ℤ)| < 1 := by
    exact_mod_cast (show |(q : ℝ) * (y : ℝ) - (p : ℝ) * (k : ℝ)| < 1 from hd)
  have hei : (q : ℤ) * (y : ℤ) = (p : ℤ) * (k : ℤ) := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hdi
    omega
  have he : q * y = p * k := by exact_mod_cast hei
  have hdiv : q ∣ k := hc.dvd_of_dvd_mul_left ⟨y, he.symm⟩
  have := Nat.le_of_dvd hk hdiv
  omega

private theorem exclude_finite {k x y : ℕ} (hk : 100 ≤ k) (hku : k ≤ 10 ^ 24)
    (hx : x = 3 ∨ x = 7 ∨ x = 9) (hl : 10 ^ k ≤ x ^ y + y ^ x) :
    10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  by_contra! hu
  have hclose := window_log_bound hk (by omega : 3 ≤ x) (by omega : x ≤ 9) hl hu
  have h3 : 1 ≤ Real.log 3 := by rw [logThree]; linarith only [logTwo.1, logThreeHalves.1]
  have h7 : 1 ≤ Real.log 7 := by rw [logSeven]; linarith only [logTwo.1, logEightSevenths.2]
  have threeCase {t : ℕ} (ht : |(t : ℝ) * Real.log 3 - (k : ℝ) * Real.log 10| ≤ 2 / 10 ^ 74) : False :=
    separation (p := 5655740495463062085907657) (q := 2698474001564141482781253)
      (by decide) (by decide) (by decide +kernel) (by omega) hku h3 approximateThree ht
  rcases hx with rfl | rfl | rfl
  · exact threeCase hclose
  · exact separation (p := 3726884352791988909964645) (q := 3149582661904311914814621)
      (by decide) (by decide) (by decide +kernel) (by omega) hku h7 approximateSeven hclose
  · have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    apply threeCase (t := 2 * y)
    push_cast
    change |(y : ℝ) * Real.log 9 - (k : ℝ) * Real.log 10| ≤ 2 / 10 ^ 74 at hclose
    rw [h9] at hclose
    rw [← mul_assoc, mul_comm (y : ℝ) 2] at hclose
    exact hclose

/-- The base-three case past the rational-approximation cutoff. -/
def H1 : Prop := ∀ k y : ℕ, 10 ^ 24 < k → 3 ≤ y → Nat.Coprime y k →
  10 ^ k ≤ 3 ^ y + y ^ 3 → 10 ^ k + k ^ 10 ≤ 3 ^ y + y ^ 3

/-- The base-seven case past the rational-approximation cutoff. -/
def H2 : Prop := ∀ k y : ℕ, 10 ^ 24 < k → 7 ≤ y → Nat.Coprime y k →
  10 ^ k ≤ 7 ^ y + y ^ 7 → 10 ^ k + k ^ 10 ≤ 7 ^ y + y ^ 7

/-- The base-nine case past the rational-approximation cutoff. -/
def H3 : Prop := ∀ k y : ℕ, 10 ^ 24 < k → 9 ≤ y → Nat.Coprime y k →
  10 ^ k ≤ 9 ^ y + y ^ 9 → 10 ^ k + k ^ 10 ≤ 9 ^ y + y ^ 9

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076980_R2.H1 := by
  intro h₁ h₂ h₃ k x y hk hx hxy hc hl
  by_cases hku : k ≤ 10 ^ 24
  · exact exclude_finite hk hku hx hl
  · rcases hx with rfl | rfl | rfl
    · exact h₁ k y (by omega) hxy hc hl
    · exact h₂ k y (by omega) hxy hc hl
    · exact h₃ k y (by omega) hxy hc hl

end OMA.R_oeis_a076980_R2_H1_R1
