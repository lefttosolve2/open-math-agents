import OMAReductions.R_erdos_222_R1

theorem OMA.solution : OMA.R_erdos_222_R1.H2 := by
  refine ⟨4, fun n hn => ?_⟩
  set x := Nat.sqrt n with hx
  set d := n - x * x with hd
  set s := Nat.sqrt d with hs
  have hxx : x * x ≤ n := Nat.sqrt_le n
  have hxn : n < (x + 1) * (x + 1) := Nat.lt_succ_sqrt n
  have hss : s * s ≤ d := Nat.sqrt_le d
  have hsd : d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt d
  have hdx : d ≤ 2 * x := by
    have e : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
    omega
  refine ⟨x, s + 1, ?_, ?_⟩
  · have e1 : x ^ 2 = x * x := sq x
    have e2 : (s + 1) ^ 2 = (s + 1) * (s + 1) := sq (s + 1)
    omega
  have hmain : x ^ 2 + (s + 1) ^ 2 ≤ n + 2 * s + 1 := by
    have e1 : x ^ 2 = x * x := sq x
    have e2 : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
    omega
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by norm_num)
  have hr4 : r ^ 4 = (n : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hxr : (x : ℝ) ≤ r ^ 2 := by
    have h1 : (x : ℝ) ^ 2 ≤ (r ^ 2) ^ 2 := by
      have : (x : ℝ) * x ≤ n := by exact_mod_cast hxx
      calc (x : ℝ) ^ 2 = x * x := sq _
        _ ≤ n := this
        _ = (r ^ 2) ^ 2 := by rw [← hr4]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  have hsr : (s : ℝ) ≤ 3 / 2 * r := by
    have h1 : (s : ℝ) ^ 2 ≤ (3 / 2 * r) ^ 2 := by
      have a : (s : ℝ) * s ≤ 2 * x := by exact_mod_cast le_trans hss hdx
      nlinarith [sq_nonneg r]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  have hc : ((x ^ 2 + (s + 1) ^ 2 : ℕ) : ℝ) ≤ n + 2 * s + 1 := by
    exact_mod_cast hmain
  linarith
