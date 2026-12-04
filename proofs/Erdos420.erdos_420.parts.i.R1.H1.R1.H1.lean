import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1
import Mathlib

/-!
Step `Erdos420.erdos_420.parts.i.R1.H1.R1.H1`: re-measuring an integer certificate in
`Real.log x ^ A` instead of `Nat.log 3 x ^ A`.

The hypothesis gives, for almost every `x`, a jump `j ≥ 1` and a divisor `s ≥ 1` of `x + j`, both
bounded by `(Nat.log 3 x) ^ A`, with `s ^ 2 < x + j` and `(x + j) / s` prime.  The conclusion asks
for the same shape with the widths measured by `Real.log x ^ A`.  No new certificate is needed:
keep the given `j` and `s`, set `p = (x + j) / s`, and only convert the widths.  Two facts do the
conversion:

* `Nat.log 3 x ≤ Real.log x` (the integer logarithm in base `3` never exceeds the natural one),
  so `s ^ A ≤ (Real.log x) ^ A` and likewise for `j`; taking integer parts (`Nat.le_floor`)
  turns the real bound into the floor bound appearing in the conclusion;
* `s * p = x + j` exactly, hence `x < s * p` (as `j > 0`), `s * p ≤ x + ⌊Real.log x ^ A⌋₊`
  (as `j` is that small), and `s < p` (as `s ^ 2 < s * p` and `s > 0`).
-/

/-- The integer logarithm in base `3` is at most the natural logarithm. -/
private lemma natLog3_le_log (m : ℕ) : (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) := by
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have hpow : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 hm.ne'
    have hcast : (3 : ℝ) ^ Nat.log 3 m ≤ (m : ℝ) := by exact_mod_cast hpow
    have hpos : (0 : ℝ) < (3 : ℝ) ^ Nat.log 3 m := pow_pos (by norm_num) _
    have hlog := Real.log_le_log hpos hcast
    rw [Real.log_pow] at hlog
    have hm0 : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hsplit : (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 3 := by
      rw [le_div_iff₀ (by linarith)]
      simpa [mul_comm] using hlog
    refine hsplit.trans ?_
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right hm0 hlog3.le

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA] with x hx
  obtain ⟨j, s, hj0, hjA, hs0, hsA, hdvd, hsq, hprime⟩ := hx
  have hlog : (Nat.log 3 x : ℝ) ≤ Real.log (x : ℝ) := natLog3_le_log x
  -- the integer widths are bounded by the real power
  have hsReal : (s : ℝ) ≤ (Real.log (x : ℝ)) ^ A := by
    have h1 : (s : ℝ) ≤ ((Nat.log 3 x : ℕ) : ℝ) ^ A := by
      have hcast : (s : ℝ) ≤ (((Nat.log 3 x) ^ A : ℕ) : ℝ) := by exact_mod_cast hsA
      rwa [Nat.cast_pow] at hcast
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog A)
  have hjReal : (j : ℝ) ≤ (Real.log (x : ℝ)) ^ A := by
    have h1 : (j : ℝ) ≤ ((Nat.log 3 x : ℕ) : ℝ) ^ A := by
      have hcast : (j : ℝ) ≤ (((Nat.log 3 x) ^ A : ℕ) : ℝ) := by exact_mod_cast hjA
      rwa [Nat.cast_pow] at hcast
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog A)
  have hsFloor : s ≤ ⌊Real.log (x : ℝ) ^ A⌋₊ := Nat.le_floor hsReal
  have hjFloor : j ≤ ⌊Real.log (x : ℝ) ^ A⌋₊ := Nat.le_floor hjReal
  -- the exact factorisation `s * p = x + j`
  have hsplit : s * ((x + j) / s) = x + j := Nat.mul_div_cancel' hdvd
  have hlt : s < (x + j) / s := by
    have hss : s * s < s * ((x + j) / s) := by
      rw [hsplit]
      simpa [pow_two] using hsq
    exact lt_of_mul_lt_mul_left hss (Nat.zero_le s)
  refine ⟨(x + j) / s, s, hprime, hs0, hlt, hsFloor, ?_, ?_⟩
  · rw [hsplit]
    omega
  · rw [hsplit]
    omega
