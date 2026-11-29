import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1

-- Step Erdos686.erdos_686.variants.square.R1.H2.R1.H2.R1.H1
-- Credit: @xor2k

private def pellStep (n : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2)

private lemma pellStep_inv (n j : ℕ) :
    ((pellStep n)^[j] (1, 0)).1 ^ 2 =
      4 * (n + 1) * (n + 2) * ((pellStep n)^[j] (1, 0)).2 ^ 2 + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set X := ((pellStep n)^[j] (1, 0)).1
    set Y := ((pellStep n)^[j] (1, 0)).2
    change ((2 * n + 3) * X + 4 * (n + 1) * (n + 2) * Y) ^ 2 =
      4 * (n + 1) * (n + 2) * (X + (2 * n + 3) * Y) ^ 2 + 1
    have hZ : (((2 * n + 3) * X + 4 * (n + 1) * (n + 2) * Y : ℤ)) ^ 2 -
        4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((X : ℤ) + (2 * n + 3) * Y) ^ 2 =
        ((X : ℤ) ^ 2 - 4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * (Y : ℤ) ^ 2) := by
      ring
    have ihZ : (X : ℤ) ^ 2 = 4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * (Y : ℤ) ^ 2 + 1 := by
      exact_mod_cast ih
    have hgoalZ : (((2 * n + 3) * X + 4 * (n + 1) * (n + 2) * Y : ℤ)) ^ 2 =
        4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((X : ℤ) + (2 * n + 3) * Y) ^ 2 + 1 := by
      linarith
    exact_mod_cast hgoalZ

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1.H1 := by
  intro N hN _ hPell
  obtain ⟨n, j, rfl⟩ := hPell
  set X := ((pellStep n)^[j] (1, 0)).1
  set Y := ((pellStep n)^[j] (1, 0)).2
  have hN' : 2 ≤ Y ^ 2 := hN
  have hinv : X ^ 2 = 4 * (n + 1) * (n + 2) * Y ^ 2 + 1 := pellStep_inv n j
  have hY2 : 2 ≤ Y := by
    by_contra hlt
    have hYle : Y ≤ 1 := by omega
    have : Y ^ 2 ≤ 1 := by nlinarith
    omega
  have hY2_sq : 4 ≤ Y ^ 2 := by nlinarith
  have hXge : 2 * n + 7 ≤ X := by
    by_cases hn0 : n = 0
    · subst hn0
      have hY3 : 3 ≤ Y := by
        by_contra hlt
        have hYeq : Y = 2 := by omega
        rw [hYeq] at hinv
        have hX5 : X ≤ 5 ∨ 6 ≤ X := by omega
        rcases hX5 with h | h <;> nlinarith
      nlinarith
    · have hn1 : 1 ≤ n := by omega
      have hbig : 16 * (n + 1) * (n + 2) + 1 ≤ X ^ 2 := by
        rw [hinv]
        have : 4 * (n + 1) * (n + 2) * 4 ≤ 4 * (n + 1) * (n + 2) * Y ^ 2 :=
          Nat.mul_le_mul_left _ hY2_sq
        linarith
      nlinarith
  have hXodd : X % 2 = 1 := by
    have hev : 4 * (n + 1) * (n + 2) * Y ^ 2 = 2 * (2 * (n + 1) * (n + 2) * Y ^ 2) := by ring
    have hsq : X ^ 2 % 2 = 1 := by rw [hinv, hev]; omega
    rcases Nat.mod_two_eq_zero_or_one X with h | h
    · have : X ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h]
      omega
    · exact h
  set m := (X - 3) / 2
  have hm_eq : 2 * m + 3 = X := by omega
  have hm_ge : n + 2 ≤ m := by omega
  have hmul : (m + 1) * (m + 2) = (n + 1) * (n + 2) * Y ^ 2 := by
    have h4 : 4 * ((m + 1) * (m + 2)) + 1 = X ^ 2 := by
      rw [← hm_eq]
      ring
    have h4' : 4 * ((m + 1) * (m + 2)) = 4 * ((n + 1) * (n + 2) * Y ^ 2) := by linarith
    omega
  refine ⟨2, le_rfl, n, m, hm_ge, ?_⟩
  change ((Y ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 2, (m + i) : ℕ) : ℚ) / ((∏ i ∈ Finset.Icc 1 2, (n + i) : ℕ) : ℚ)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  have hden : ((n : ℚ) + 1) * ((n : ℚ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  have hmulQ : (((m + 1) * (m + 2) : ℕ) : ℚ) = (((n + 1) * (n + 2) * Y ^ 2 : ℕ) : ℚ) := by
    exact_mod_cast hmul
  push_cast at hmulQ ⊢
  linarith
