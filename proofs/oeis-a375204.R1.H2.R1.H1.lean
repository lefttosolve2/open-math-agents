import OMAReductions.R_oeis_a375204_R1_H2_R1

/-!
Step `oeis-a375204.R1.H2.R1.H1`: every `n < 43` has `a n < 3`.

`a n` is the least `x >= 0` with `(n : Z) = (x : Z) ^ 2 + y ^ 2 + z ^ 2`
(`y z : Z`), or `-1` when no such representation exists.  For each `n < 43`
we either exhibit a representation with `x <= 2`, or show that `n` has no
three-squares representation at all; the exceptional residues are
`n = 4^a (8 b + 7)`, excluded by squares modulo 8 (and modulo 32 for 28).
-/

lemma oma_a_le {n x : Nat} (h : ∃ y z : Int, (n : Int) = (x : Int) ^ 2 + y ^ 2 + z ^ 2) :
    OMA.S_oeis_a375204.a n <= (x : Int) := by
  classical
  unfold OMA.S_oeis_a375204.a
  rw [dif_pos ⟨x, h⟩]
  have hmin := Nat.find_min' (p := fun x : Nat => ∃ y z : Int, (n : Int) = (x : Int) ^ 2 + y ^ 2 + z ^ 2) ⟨x, h⟩ h
  exact_mod_cast hmin

lemma oma_a_neg {n : Nat}
    (h : ¬ ∃ x : Nat, ∃ y z : Int, (n : Int) = (x : Int) ^ 2 + y ^ 2 + z ^ 2) :
    OMA.S_oeis_a375204.a n = -1 := by
  classical
  unfold OMA.S_oeis_a375204.a
  rw [dif_neg h]

lemma oma_sq_mod_eight (x : Int) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma oma_sq_mod_thirtytwo (x : Int) :
    x ^ 2 % 32 = 0 ∨ x ^ 2 % 32 = 1 ∨ x ^ 2 % 32 = 4 ∨ x ^ 2 % 32 = 9 ∨
      x ^ 2 % 32 = 16 ∨ x ^ 2 % 32 = 17 ∨ x ^ 2 % 32 = 25 := by
  rw [pow_two, Int.mul_emod]
  have h : x % 32 = 0 ∨ x % 32 = 1 ∨ x % 32 = 2 ∨ x % 32 = 3 ∨ x % 32 = 4 ∨
      x % 32 = 5 ∨ x % 32 = 6 ∨ x % 32 = 7 ∨ x % 32 = 8 ∨ x % 32 = 9 ∨
      x % 32 = 10 ∨ x % 32 = 11 ∨ x % 32 = 12 ∨ x % 32 = 13 ∨ x % 32 = 14 ∨
      x % 32 = 15 ∨ x % 32 = 16 ∨ x % 32 = 17 ∨ x % 32 = 18 ∨ x % 32 = 19 ∨
      x % 32 = 20 ∨ x % 32 = 21 ∨ x % 32 = 22 ∨ x % 32 = 23 ∨ x % 32 = 24 ∨
      x % 32 = 25 ∨ x % 32 = 26 ∨ x % 32 = 27 ∨ x % 32 = 28 ∨ x % 32 = 29 ∨
      x % 32 = 30 ∨ x % 32 = 31 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide

lemma oma_not_of_mod_eight {n : Int} (hn : n % 8 = 7) :
    ¬ ∃ x y z : Int, n = x ^ 2 + y ^ 2 + z ^ 2 := by
  rintro ⟨x, y, z, h⟩
  rcases oma_sq_mod_eight x with hx | hx | hx <;>
    rcases oma_sq_mod_eight y with hy | hy | hy <;>
    rcases oma_sq_mod_eight z with hz | hz | hz <;>
    omega

lemma oma_not_of_mod_thirtytwo {n : Int} (hn : n % 32 = 28) :
    ¬ ∃ x y z : Int, n = x ^ 2 + y ^ 2 + z ^ 2 := by
  rintro ⟨x, y, z, h⟩
  rcases oma_sq_mod_thirtytwo x with hx | hx | hx | hx | hx | hx | hx <;>
    rcases oma_sq_mod_thirtytwo y with hy | hy | hy | hy | hy | hy | hy <;>
    rcases oma_sq_mod_thirtytwo z with hz | hz | hz | hz | hz | hz | hz <;>
    omega

theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  intro n hn
  interval_cases n
  · exact lt_of_le_of_lt (oma_a_le (n := 0) (x := 0) ⟨(0 : Int), (0 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 1) (x := 0) ⟨(0 : Int), (1 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 2) (x := 0) ⟨(1 : Int), (1 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 3) (x := 1) ⟨(1 : Int), (1 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 4) (x := 0) ⟨(0 : Int), (2 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 5) (x := 0) ⟨(1 : Int), (2 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 6) (x := 1) ⟨(1 : Int), (2 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 7) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_eight (n := 7) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 8) (x := 0) ⟨(2 : Int), (2 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 9) (x := 0) ⟨(0 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 10) (x := 0) ⟨(1 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 11) (x := 1) ⟨(1 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 12) (x := 2) ⟨(2 : Int), (2 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 13) (x := 0) ⟨(2 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 14) (x := 1) ⟨(2 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 15) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_eight (n := 15) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 16) (x := 0) ⟨(0 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 17) (x := 0) ⟨(1 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 18) (x := 0) ⟨(3 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 19) (x := 1) ⟨(3 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 20) (x := 0) ⟨(2 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 21) (x := 1) ⟨(2 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 22) (x := 2) ⟨(3 : Int), (3 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 23) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_eight (n := 23) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 24) (x := 2) ⟨(2 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 25) (x := 0) ⟨(0 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 26) (x := 0) ⟨(1 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 27) (x := 1) ⟨(1 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 28) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_thirtytwo (n := 28) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 29) (x := 0) ⟨(2 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 30) (x := 1) ⟨(2 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 31) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_eight (n := 31) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 32) (x := 0) ⟨(4 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 33) (x := 1) ⟨(4 : Int), (4 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 34) (x := 0) ⟨(3 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 35) (x := 1) ⟨(3 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 36) (x := 0) ⟨(0 : Int), (6 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 37) (x := 0) ⟨(1 : Int), (6 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 38) (x := 1) ⟨(1 : Int), (6 : Int), by norm_num⟩) (by norm_num)
  · rw [oma_a_neg (n := 39) (by
      rintro ⟨x, y, z, hx⟩
      exact oma_not_of_mod_eight (n := 39) (by norm_num) ⟨x, y, z, hx⟩)]
    norm_num
  · exact lt_of_le_of_lt (oma_a_le (n := 40) (x := 0) ⟨(2 : Int), (6 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 41) (x := 0) ⟨(4 : Int), (5 : Int), by norm_num⟩) (by norm_num)
  · exact lt_of_le_of_lt (oma_a_le (n := 42) (x := 1) ⟨(4 : Int), (5 : Int), by norm_num⟩) (by norm_num)
