import OMAStatements.S_mo_369735

namespace OMA.P_mo_369735

private lemma oddSum_eq_sq (k : ℕ) : OMA.S_mo_369735.oddSum k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [OMA.S_mo_369735.oddSum, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      ring

private lemma alg_eq_sqrt (n : ℕ) : OMA.S_mo_369735.alg n = Nat.sqrt n := by
  unfold OMA.S_mo_369735.alg
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.sqrt_le_self n, ?_, ?_⟩
  · intro _
    rw [oddSum_eq_sq, sq]
    exact Nat.sqrt_le n
  · intro m hm1 _ hle
    rw [oddSum_eq_sq, sq] at hle
    exact Nat.not_lt_of_ge (Nat.le_sqrt.mpr hle) hm1

private lemma sqrt_mul_pow_eq_floor (n d : ℕ) :
    Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hle : (Nat.sqrt (n * 100 ^ d) : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 := by
    have hnat : Nat.sqrt (n * 100 ^ d) ^ 2 ≤ n * 100 ^ d := by
      rw [sq]
      exact Nat.sqrt_le _
    have hreal : ((Nat.sqrt (n * 100 ^ d) : ℝ) ^ 2) ≤ ((n * 100 ^ d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc
      (Nat.sqrt (n * 100 ^ d) : ℝ) ^ 2 ≤ ((n * 100 ^ d : ℕ) : ℝ) := hreal
      _ = (n : ℝ) * ((10 : ℝ) ^ d) ^ 2 := by
          push_cast
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 d]
      _ = (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hlt : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 < ((Nat.sqrt (n * 100 ^ d) : ℝ) + 1) ^ 2 := by
    have hnat : n * 100 ^ d < (Nat.sqrt (n * 100 ^ d) + 1) ^ 2 := by
      rw [sq]
      exact Nat.lt_succ_sqrt _
    have hreal : ((n * 100 ^ d : ℕ) : ℝ) < ((Nat.sqrt (n * 100 ^ d) + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hnat
    calc
      (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2
          = (n : ℝ) * ((10 : ℝ) ^ d) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = ((n * 100 ^ d : ℕ) : ℝ) := by
              push_cast
              rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 d]
      _ < ((Nat.sqrt (n * 100 ^ d) : ℝ) + 1) ^ 2 := by
              simpa using hreal
  have h0 : (0 : ℝ) ≤ (Nat.sqrt (n * 100 ^ d) : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

end OMA.P_mo_369735

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  exact ⟨OMA.P_mo_369735.alg_eq_sqrt, OMA.P_mo_369735.sqrt_mul_pow_eq_floor⟩
