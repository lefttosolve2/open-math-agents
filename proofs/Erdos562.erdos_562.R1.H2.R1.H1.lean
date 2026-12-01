import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1

open Filter Asymptotics

private theorem logIterate_le (d n : ℕ) (x : ℝ) (hx : (n : ℝ) ≤ x)
    (hp : 0 < (Nat.log 3)^[d] n) : ((Nat.log 3)^[d] n : ℝ) ≤ Real.log^[d] x := by
  induction d generalizing n x with
  | zero => simpa using hx
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hp ⊢
    apply ih _ _ ?_ hp
    by_cases hn : n = 0
    · subst n
      have hz : ∀ j : ℕ, (Nat.log 3)^[j] 0 = 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [Function.iterate_succ_apply', ihj]; decide
      have : Nat.log 3 0 = 0 := by decide
      rw [this, hz] at hp
      omega
    · have hbase : (1 : ℝ) ≤ Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      have hpw : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 3 hn
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ Nat.log 3 n) (hpw.trans hx)
      rw [Real.log_pow] at hlog
      calc
        (Nat.log 3 n : ℝ) ≤ (Nat.log 3 n : ℝ) * Real.log 3 := by
          simpa using mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ Nat.log 3 n)
        _ ≤ _ := hlog

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1.H1 := by
  intro h r hr
  obtain ⟨C, N, hN⟩ := h r hr
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hle := hN n ((le_max_left N 1).trans hn)
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  let a := (Nat.log 3)^[r-1] (Combinatorics.hypergraphRamsey r n)
  have ha : 0 < a := by
    by_contra! hna
    have hz : a = 0 := by omega
    change n ≤ C * a at hle
    rw [hz, mul_zero] at hle
    omega
  have hb := logIterate_le (r-1) (Combinatorics.hypergraphRamsey r n) _ le_rfl ha
  have hle' : (n : ℝ) ≤ (C : ℝ) * (a : ℝ) := by exact_mod_cast hle
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
  exact hle'.trans (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (Nat.cast_nonneg C))
