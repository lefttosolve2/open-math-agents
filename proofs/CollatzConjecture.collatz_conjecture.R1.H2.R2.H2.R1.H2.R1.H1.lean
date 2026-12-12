import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Credit: @HrBDev

private lemma count_steps (bs : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).1 = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact congrArg Nat.succ ih

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro bs
  induction bs with
  | nil =>
    intro x z
    dsimp only
    intro _ hz he
    norm_num at he ⊢
    omega
  | cons b bs ih =>
    intro x z
    dsimp only
    intro hp hz he
    have hb := hp b (by simp)
    have ht : ∀ d ∈ bs, 1 ≤ d := fun d hd => hp d (by simp [hd])
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons,
      pow_succ (3 : ℤ) (bs.length + 1), List.cons_append, List.foldr_cons] at he
    change 2 ^ b * 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * 3 * x +
      (3 ^ _ + 2 ^ b * C) at he
    rw [count_steps] at he
    have eq : 3 ^ (bs.length + 1) * (3 * x + 1) =
        2 ^ b * (2 ^ (bs.sum + 1) * z - C) := by linear_combination -he
    have cop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    obtain ⟨y, hy⟩ := (show IsCoprime ((2 : ℤ) ^ b) (3 ^ (bs.length + 1)) from
      cop.pow).dvd_of_dvd_mul_left (z := 3 * x + 1) ⟨_, eq⟩
    have hpow : (0 : ℤ) < 2 ^ b := by positivity
    have tail : 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * y + C := by
      apply mul_left_cancel₀ hpow.ne'
      rw [hy] at eq
      linear_combination -eq
    obtain ⟨oy, tz, rest⟩ := ih y z ht hz tail
    have even : (2 : ℤ) ∣ 3 * x + 1 := by
      rw [hy]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b ≠ 0)) _
    refine ⟨by omega, tz, fun hn => ?_⟩
    obtain ⟨ly, byBound⟩ := rest hn
    have lp : (2 : ℤ) ≤ 2 ^ b := by
      simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hb
    have lx : 3 ≤ x := by
      have := mul_le_mul lp ly (by decide) hpow.le
      omega
    refine ⟨lx, fun tx => ?_⟩
    have ty : y % 3 ≠ 0 := by
      intro h
      have : (3 : ℤ) ∣ 3 * x + 1 := by
        rw [hy]
        exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _
      omega
    have step : 5 * (2 ^ b * y) ≤ 16 * x := by omega
    rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons,
      pow_succ (5 : ℤ) (bs.length + 1), pow_succ (16 : ℤ) (bs.length + 1)]
    linear_combination (2 ^ b * 5) * byBound ty + 16 ^ (bs.length + 1) * step
