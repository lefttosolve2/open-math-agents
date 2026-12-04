import OMAStatements.S_mo_401389

namespace OMA.P_mo_401389

open OMA.S_mo_401389
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  let a : ℕ → ℝ := fun n => hermite n x * hermite n y / ((2 : ℝ) ^ n * (n.factorial : ℝ))
  have hCD : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), a k) = boundary n x y := by
    intro n
    induction n with
    | zero =>
      unfold boundary
      dsimp only [a]
      split_ifs
      · simp [hermite]
      · simp [hermite]; field_simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      by_cases hxy : x = y
      · subst hxy
        unfold boundary
        simp only [↓reduceIte, Nat.add_sub_cancel]
        dsimp only [a]
        cases k with
        | zero =>
          simp only [hermite, Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one,
            Nat.cast_zero, Nat.cast_one, zero_add]
          field_simp
          ring
        | succ m =>
          have hH1 : hermite (m + 2) x =
              2 * x * hermite (m + 1) x - 2 * ((m + 1 : ℕ) : ℝ) * hermite m x := rfl
          have hH2 : hermite (m + 3) x =
              2 * x * hermite (m + 2) x - 2 * ((m + 2 : ℕ) : ℝ) * hermite (m + 1) x := rfl
          have hfacm_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hpowm_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul, hH2, hH1]
          push_cast
          field_simp [hfacm_ne, hm1_ne, hm2_ne, hpowm_ne]
          ring
      · unfold boundary
        simp only [if_neg hxy]
        dsimp only [a]
        have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        have hHx : hermite (k + 2) x =
            2 * x * hermite (k + 1) x - 2 * ((k + 1 : ℕ) : ℝ) * hermite k x := rfl
        have hHy : hermite (k + 2) y =
            2 * y * hermite (k + 1) y - 2 * ((k + 1 : ℕ) : ℝ) * hermite k y := rfl
        simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, hHx, hHy]
        push_cast
        field_simp [hfac_ne, hk1_ne, hpow_ne, hxy_ne]
        ring
  -- Summation by parts: ∑_{n=0}^N t^n a_n = t^N S_N + (1 - t) ∑_{n=0}^{N-1} t^n S_n!
  have hSBP : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 1), t ^ n * a n) =
      t ^ M * (∑ k ∈ Finset.range (M + 1), a k) +
        (1 - t) * ∑ n ∈ Finset.range M, t ^ n * (∑ k ∈ Finset.range (n + 1), a k) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => t ^ n * ∑ k ∈ Finset.range (n + 1), a k),
        Finset.sum_range_succ a (m + 1)]
      ring
  have hgoal := hSBP N
  simp_rw [hCD] at hgoal
  have hlhs : (∑ n ∈ Finset.range (N + 1), t ^ n * a n) =
      ∑ n ∈ Finset.range (N + 1), t ^ n * hermite n x * hermite n y / (2 ^ n * n.factorial) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [a]
    ring
  rw [← hlhs]
  exact hgoal

end OMA.P_mo_401389

theorem OMA.solution : type_of% @OMA.S_mo_401389.main :=
  OMA.P_mo_401389.solution
