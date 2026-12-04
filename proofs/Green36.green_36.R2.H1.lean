import OMAReductions.R_Green36_green_36_R2

-- Step Green36.green_36.R2.H1: bridge from the integer j-bounds to the real epsilon bounds.

open Filter

namespace OMA.Green36R2H1

lemma low (n x : ℝ) (j : ℕ) (hj : 0 < j) (hn : 1 ≤ n) (hx : 0 ≤ x)
    (h : n ^ (2 * j) ≤ x ^ j * n) : n ^ (2 - 1 / (j : ℝ)) ≤ x := by
  have hpos : 0 < n := by linarith
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  by_contra hc
  push_neg at hc
  have h1 : x ^ j < (n ^ (2 - 1 / (j : ℝ))) ^ j := pow_lt_pow_left₀ hc hx (by omega)
  have h2 : (n ^ (2 - 1 / (j : ℝ))) ^ j * n = n ^ (2 * j) := by
    calc (n ^ (2 - 1 / (j : ℝ))) ^ j * n
        = n ^ ((2 - 1 / (j : ℝ)) * j) * n ^ (1 : ℝ) := by
          rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      _ = n ^ ((2 - 1 / (j : ℝ)) * j + 1) := (Real.rpow_add hpos _ _).symm
      _ = n ^ (((2 * j : ℕ) : ℝ)) := by
          congr 1
          push_cast
          field_simp
          ring
      _ = n ^ (2 * j) := Real.rpow_natCast _ _
  have h3 := mul_lt_mul_of_pos_right h1 hpos
  linarith

lemma up (n x : ℝ) (j : ℕ) (hj : 0 < j) (hn : 1 ≤ n) (hx : 0 ≤ x)
    (h : x ^ j ≤ n ^ (2 * j + 1)) : x ≤ n ^ (2 + 1 / (j : ℝ)) := by
  have hpos : 0 < n := by linarith
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  by_contra hc
  push_neg at hc
  have h1 : (n ^ (2 + 1 / (j : ℝ))) ^ j < x ^ j :=
    pow_lt_pow_left₀ hc (Real.rpow_nonneg hpos.le _) (by omega)
  have h2 : (n ^ (2 + 1 / (j : ℝ))) ^ j = n ^ (2 * j + 1) := by
    calc (n ^ (2 + 1 / (j : ℝ))) ^ j
        = n ^ ((2 + 1 / (j : ℝ)) * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      _ = n ^ (((2 * j + 1 : ℕ) : ℝ)) := by
          congr 1
          push_cast
          field_simp
      _ = n ^ (2 * j + 1) := Real.rpow_natCast _ _
  linarith

end OMA.Green36R2H1

theorem OMA.solution : OMA.R_Green36_green_36_R2.H1 := by
  intro h ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hj : 0 < N + 1 := Nat.succ_pos N
  have hjε : 1 / ((N + 1 : ℕ) : ℝ) ≤ ε := by
    push_cast
    exact hN.le
  refine ((h (N + 1) hj).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨H, i1, i2, A, B, h1, h2, h3, hP⟩, hn⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨H, i1, i2, A, B, ?_, ?_, ?_, hP⟩
  · have := OMA.Green36R2H1.low (n : ℝ) (Nat.card H : ℝ) (N + 1) hj hn' (by positivity)
      (by exact_mod_cast h1)
    refine le_trans ?_ this
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  · have := OMA.Green36R2H1.up (n : ℝ) (Nat.card H : ℝ) (N + 1) hj hn' (by positivity)
      (by exact_mod_cast h2)
    refine le_trans this ?_
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  · intro i
    have := OMA.Green36R2H1.low (n : ℝ) (((A i).card : ℝ) * ((B i).card : ℝ)) (N + 1) hj hn'
      (by positivity) (by exact_mod_cast h3 i)
    refine le_trans ?_ this
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
