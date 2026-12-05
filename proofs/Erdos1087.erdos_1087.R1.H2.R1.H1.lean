import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

/-!
Bridge for Erdos 1087 (R1.H2.R1.H1): if for every integer `m ≥ 3` we have
`(f n) ^ m ≤ C * n ^ (3 * m + 1)` eventually, then `f n = O(n ^ (3 + ε))` for every
`0 < ε < 1 / 2`. Pick `m = max 3 ⌈1 / ε⌉₊`, so `m * ε ≥ 1`. If `f n > C * n ^ (3 + ε)` with
`n ≥ 1`, raising to the `m`-th power gives `f n ^ m > C ^ m * n ^ ((3 + ε) * m) ≥ C * n ^ (3 * m + 1)`,
a contradiction. Hence `f n ≤ C * n ^ (3 + ε)` eventually.
-/

namespace OMABridge1087

open Filter Asymptotics Erdos1087

lemma key (ε : ℝ) (m C n F : ℕ) (hm : 1 ≤ (m : ℝ) * ε) (hm1 : 1 ≤ m) (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hF : F ^ m ≤ C * n ^ (3 * m + 1)) :
    (F : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (3 + ε) := by
  by_contra h
  rw [not_le] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h0 : (0 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (3 + ε) := by positivity
  have hm0 : m ≠ 0 := by omega
  have h1 : ((C : ℝ) * (n : ℝ) ^ (3 + ε)) ^ m < (F : ℝ) ^ m := pow_lt_pow_left₀ h h0 hm0
  have h2 : ((C : ℝ) * (n : ℝ) ^ (3 + ε)) ^ m = (C : ℝ) ^ m * (n : ℝ) ^ ((3 + ε) * m) := by
    rw [mul_pow, Real.rpow_mul_natCast (by positivity)]
  have h3 : (n : ℝ) ^ ((3 * m + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((3 + ε) * m) := by
    apply Real.rpow_le_rpow_of_exponent_le hn'
    push_cast
    nlinarith
  rw [Real.rpow_natCast] at h3
  have h4 : (C : ℝ) ≤ (C : ℝ) ^ m := le_self_pow₀ hC' hm0
  have h5 : (F : ℝ) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by exact_mod_cast hF
  have h6 : (C : ℝ) * (n : ℝ) ^ (3 * m + 1) ≤ (C : ℝ) ^ m * (n : ℝ) ^ ((3 + ε) * m) :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  linarith

end OMABridge1087

open Filter Asymptotics Erdos1087 in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε _
  set m : ℕ := max 3 ⌈1 / ε⌉₊ with hmdef
  have hm3 : 3 ≤ m := le_max_left _ _
  have hmε : 1 ≤ (m : ℝ) * ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast le_max_right 3 ⌈1 / ε⌉₊
    have h3 : 1 / ε ≤ (m : ℝ) := h1.trans h2
    rw [div_le_iff₀ hε] at h3
    linarith
  obtain ⟨C, N, hC, hb⟩ := h m hm3
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hk := OMABridge1087.key ε m C n (f n) hmε (by omega) hC hn1 (hb n hN)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hk
