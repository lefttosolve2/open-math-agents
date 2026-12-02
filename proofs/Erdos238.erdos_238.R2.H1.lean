import OMAReductions.R_Erdos238_erdos_238_R2

/-!
# Erdős Problem 238, reduction R2, hypothesis H1

H1 is the bridge from the integer core (H2) to the real-analytic target: from
`k > a * Nat.log 2 X` consecutive primes up to `X` with all gaps `> b`, deduce that
for every real `c₁ > 0`, every natural `c₂ > 0` and all sufficiently large real `x`
there are `k > c₁ * log x` consecutive primes up to `x` with all gaps `> c₂`.
The only content is the comparison between `Real.log x` and `Nat.log 2 ⌊x⌋₊`;
the number-theoretic core itself is *not* used here and stays the open hypothesis H2.
-/

open Filter Real

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2.H1 := by
  intro hcore
  intro c₁ hc₁ c₂ hc₂
  set a : ℕ := ⌈4 * c₁⌉₊ with ha_def
  obtain ⟨N, hN⟩ := hcore a c₂
  filter_upwards [eventually_ge_atTop (max (N : ℝ) 2)] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxN : (N : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : (0 : ℝ) < x := by linarith
  set X : ℕ := ⌊x⌋₊ with hX_def
  have hX2 : 2 ≤ X := Nat.le_floor (by simpa using hx2)
  have hXN : N ≤ X := Nat.le_floor (by simpa using hxN)
  have hXle : (X : ℝ) ≤ x := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
  have hxlt : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hxlt2X : x < 2 * (X : ℝ) := by nlinarith
  have hX0 : (X : ℝ) ≠ 0 := by
    have : X ≠ 0 := by omega
    exact_mod_cast this
  have hlogx : Real.log x < Real.log 2 + Real.log (X : ℝ) := by
    have h1 : Real.log x < Real.log (2 * (X : ℝ)) := Real.log_lt_log hxpos hxlt2X
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0] at h1
  have hpow : X < 2 ^ (Nat.log 2 X + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  have hcast : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by exact_mod_cast hpow
  have hlogn : Real.log (X : ℝ) < ((Nat.log 2 X : ℝ) + 1) * Real.log 2 := by
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < X)) hcast
    rw [Real.log_pow] at h1
    push_cast at h1
    simpa using h1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    norm_num at this
    exact this
  have hn1 : 1 ≤ Nat.log 2 X := Nat.log_pos (by norm_num : 1 < 2) hX2
  have hn1r : (1 : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (Nat.log 2 X : ℝ) := by linarith
  have hnbound : Real.log (X : ℝ) < 2 * (Nat.log 2 X : ℝ) * Real.log 2 := by
    have hcastn : ((Nat.log 2 X : ℝ) + 1) ≤ 2 * (Nat.log 2 X : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hcastn (le_of_lt hlog2pos)
    linarith
  have hlogxlt : Real.log x < 4 * (Nat.log 2 X : ℝ) := by
    have h2n : 2 * (Nat.log 2 X : ℝ) * Real.log 2 < 2 * (Nat.log 2 X : ℝ) := by
      nlinarith [hlog2lt1, hnpos]
    have hlogXlt2n : Real.log (X : ℝ) < 2 * (Nat.log 2 X : ℝ) := lt_trans hnbound h2n
    nlinarith [hlogx, hlogXlt2n, hn1r, hlog2lt1]
  have ha : 4 * c₁ ≤ (a : ℝ) := by
    have := Nat.le_ceil (4 * c₁)
    simpa [a] using this
  have hclogk : c₁ * Real.log x < (a : ℝ) * (Nat.log 2 X : ℝ) := by
    have hmul : c₁ * Real.log x < c₁ * (4 * (Nat.log 2 X : ℝ)) :=
      mul_lt_mul_of_pos_left hlogxlt hc₁
    have h4ca : c₁ * (4 * (Nat.log 2 X : ℝ)) = (4 * c₁) * (Nat.log 2 X : ℝ) := by ring
    rw [h4ca] at hmul
    have h4le : (4 * c₁) * (Nat.log 2 X : ℝ) ≤ (a : ℝ) * (Nat.log 2 X : ℝ) :=
      mul_le_mul_of_nonneg_right ha (le_of_lt hnpos)
    linarith
  obtain ⟨k, hk, f, m, hf, hg⟩ := hN X hXN
  have hkR : (a : ℝ) * (Nat.log 2 X : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hclogk' : c₁ * Real.log x < (k : ℝ) := lt_trans hclogk hkR
  refine ⟨k, hclogk', f, m, ?_, hg⟩
  intro i
  exact ⟨le_trans (by exact_mod_cast (hf i).1) hXle, (hf i).2⟩
