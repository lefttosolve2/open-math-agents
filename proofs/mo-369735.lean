import OMAStatements.S_mo_369735

private lemma oddSum_eq_sq (k : ℕ) : OMA.S_mo_369735.oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [OMA.S_mo_369735.oddSum]
  | succ k ih =>
    unfold OMA.S_mo_369735.oddSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  constructor
  · intro n
    unfold OMA.S_mo_369735.alg
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sqrt_le_self n, ?_, ?_⟩
    · intro _
      rw [oddSum_eq_sq]
      exact Nat.sqrt_le' n
    · intro m hm _
      rw [oddSum_eq_sq]
      have h1 : n < (Nat.sqrt n + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt n
      have h2 : (Nat.sqrt n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      omega
  · intro n d
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    have hsq1 : (Nat.sqrt (n * 100 ^ d) : ℝ) ^ 2 ≤ (n : ℝ) * (100 : ℝ) ^ d := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (n * 100 ^ d))
    have hsq2 : (n : ℝ) * (100 : ℝ) ^ d < ((Nat.sqrt (n * 100 ^ d) : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt (n * 100 ^ d))
    have h100 : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 = (n : ℝ) * (100 : ℝ) ^ d := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have h10 : ((10 : ℝ) ^ d) ^ 2 = (100 : ℝ) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h10]
    have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d := by positivity
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (n * 100 ^ d))]
    · nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (n * 100 ^ d))]
