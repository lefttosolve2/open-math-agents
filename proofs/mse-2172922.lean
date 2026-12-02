import OMAStatements.S_mse_2172922

open OMA.S_mse_2172922 Real

theorem OMA.solution : type_of% @OMA.S_mse_2172922.main := by
  intro ε hε B
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hgap : 0 < exp (2 * δ) - exp δ := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((B : ℝ) + 2) (((K : ℝ) + 2) / (exp (2 * δ) - exp δ)))
  have hexp : (m : ℝ) < exp m := by linarith [add_one_le_exp (m : ℝ)]
  have hwid : (K : ℝ) + 2 < exp ((m : ℝ) + 2 * δ) - exp ((m : ℝ) + δ) := by
    rw [exp_add, exp_add, ← mul_sub]
    exact ((div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hm)).trans
      (mul_lt_mul_of_pos_right hexp hgap)
  set N := ⌈exp ((m : ℝ) + δ)⌉₊
  have hNlo : exp ((m : ℝ) + δ) ≤ N := Nat.le_ceil _
  have hNhi : (N : ℝ) < exp ((m : ℝ) + δ) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hNB : (B : ℝ) + 2 < N :=
    ((le_max_left _ _).trans_lt hm).trans (hexp.trans_le ((exp_le_exp.mpr (by linarith)).trans hNlo))
  set f : ℕ → ℝ := fun i => logSum (N + i) - m * i
  have hstep (i : ℕ) (hi : i < K) : δ ≤ f (i + 1) - f i ∧ f (i + 1) - f i < 2 * δ := by
    have hpos : (0 : ℝ) < (N + i + 1 : ℕ) := by positivity
    have h1 : (m : ℝ) + δ ≤ log (N + i + 1 : ℕ) :=
      (le_log_iff_exp_le hpos).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
    have h2 : log (N + i + 1 : ℕ) < (m : ℝ) + 2 * δ :=
      (log_lt_iff_lt_exp hpos).mpr (by push_cast; linarith [show (i : ℝ) < K by exact_mod_cast hi])
    have h2N : 2 ≤ N + i + 1 := by
      exact_mod_cast (show (2 : ℝ) ≤ (N + i + 1 : ℕ) by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) i])
    have heq : f (i + 1) - f i = log (N + i + 1 : ℕ) - m := by
      simp only [f, ← Nat.add_assoc, logSum, Finset.sum_Icc_succ_top h2N, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]; constructor <;> linarith
  have hgrow (i : ℕ) (hi : i ≤ K) : f 0 + i * δ ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih => push_cast; linarith [ih (by omega), (hstep i (by omega)).1]
  set z : ℤ := ⌊f 0⌋ + 1
  have hzK : (z : ℝ) ≤ f K := by
    have : (z : ℝ) ≤ f 0 + 1 := by simp [z, Int.floor_le]
    linarith [hgrow K le_rfl, (div_lt_iff₀ hδ).mp hK]
  have hEx : ∃ i, (z : ℝ) ≤ f i := ⟨K, hzK⟩
  set i := Nat.find hEx
  have hi : (z : ℝ) ≤ f i := Nat.find_spec hEx
  have hiK : i ≤ K := Nat.find_min' hEx hzK
  have hi0 : 0 < i := (Nat.find_pos hEx).mpr (by simp [z, (Int.lt_floor_add_one (f 0)).not_ge])
  have hprev : f (i - 1) < z := lt_of_not_ge (Nat.find_min hEx (by omega))
  have hst := (hstep (i - 1) (by omega)).2
  rw [show i - 1 + 1 = i by omega] at hst
  refine ⟨N + i, by exact_mod_cast (show (B : ℝ) < (N + i : ℕ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]), ?_⟩
  rw [show logSum (N + i) = f i + ((m * i : ℤ) : ℝ) by simp [f], Int.fract_add_intCast]
  have hfl : (z : ℝ) ≤ ⌊f i⌋ := by exact_mod_cast Int.le_floor.mpr hi
  dsimp only [δ] at hst; change f i - ⌊f i⌋ < ε; linarith
