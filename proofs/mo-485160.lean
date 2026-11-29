import OMAStatements.S_mo_485160

namespace OMA.P_mo_485160

open OMA.S_mo_485160

private theorem df_even (k : ℕ) : dfact (2 * k) = 2 ^ k * k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    change (2 * k + 2) * dfact (2 * k) = 2 ^ (k + 1) * (k + 1).factorial
    rw [ih, pow_succ, Nat.factorial_succ]
    ring

private noncomputable def f (k : ℕ) : ℝ :=
  4 * ((k + 1).factorial : ℝ) ^ 3 / ((3 * (k + 1)).factorial : ℝ)

private theorem term_eq_f (k : ℕ) : summand (k + 1) = f k := by
  have hp : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k := by norm_num
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  have hd : 0 < ((3 * (k + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (3 * (k + 1))
  unfold summand f
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, df_even, Nat.factorial_succ k,
    pow_succ (4 : ℝ), hp]
  push_cast
  field_simp (disch := positivity) <;> ring

private noncomputable def ratio (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ 2 / (3 * (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 5))

private theorem f_step (k : ℕ) : f (k + 1) = f k * ratio k := by
  let m := 3 * (k + 1)
  have hm : 3 * (k + 1 + 1) = m + 3 := by dsimp [m]; omega
  have hd : 0 < ((3 * (k + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (3 * (k + 1))
  unfold f ratio
  rw [hm, Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1),
    Nat.factorial_succ m, Nat.factorial_succ (k + 1)]
  dsimp only [m]
  push_cast
  field_simp (disch := positivity) <;> ring

private noncomputable def v (k : ℕ) : ℝ :=
  hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k

private theorem v_step (k : ℕ) : v (k + 1) = v k * ratio k := by
  change v k * _ = v k * ratio k
  apply congrArg (fun t : ℝ => v k * t)
  unfold ratio
  field_simp (disch := positivity) <;> ring

private theorem f_eq_v (k : ℕ) : f k = (2 / 3 : ℝ) * v k := by
  induction k with
  | zero => norm_num [f, v, hypTerm, Nat.factorial]
  | succ k ih => rw [f_step, v_step, ih, mul_assoc]

private theorem v_bounds (k : ℕ) : 0 ≤ v k ∧ v k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [v, hypTerm]
  | succ k ih =>
    have hr₀ : 0 ≤ ratio k := by unfold ratio; positivity
    have hr : ratio k ≤ 1 / 2 := by
      unfold ratio
      apply (div_le_iff₀ (by positivity)).2
      have hk : 0 ≤ (k : ℝ) := by positivity
      nlinarith [sq_nonneg (k : ℝ)]
    rw [v_step, pow_succ]
    exact ⟨mul_nonneg ih.1 hr₀, mul_le_mul ih.2 hr hr₀ (by positivity)⟩

end OMA.P_mo_485160

open OMA.S_mo_485160 OMA.P_mo_485160 in
theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable v :=
    Summable.of_nonneg_of_le (fun k => (v_bounds k).1) (fun k => (v_bounds k).2) hg
  have he : (fun k : ℕ => summand (k + 1)) = (fun k : ℕ => (2 / 3 : ℝ) * v k) :=
    funext fun k => (term_eq_f k).trans (f_eq_v k)
  change HasSum (fun k : ℕ => summand (k + 1)) ((2 / 3 : ℝ) * (∑' k : ℕ, v k))
  rw [he]
  exact hs.hasSum.mul_left (2 / 3 : ℝ)
