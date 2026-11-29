import OMAReductions.R_Erdos445_erdos_445_R1

-- Credit: @Oceanswave
/-! Periodicity reduction (`n ↦ n % p`) and `rpow`-free window-lifting bridge
(`Erdos445.erdos_445.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos445_erdos_445_R1.H1 := by
  intro h2 c hc
  have hgap_pos : (0 : ℝ) < 2 * c - 1 := by linarith
  set k : ℕ := max 1 ⌈1 / (2 * c - 1)⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_le : ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ≤ c := by
    have h1 : 1 / (2 * c - 1) ≤ (⌈1 / (2 * c - 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / (2 * c - 1)⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / (2 * c - 1) ≤ (k : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hgap_pos] at h3
    push_cast
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    linarith
  obtain ⟨P, hP⟩ := h2 k hk1
  filter_upwards [eventually_ge_atTop P] with p hpP hp_prime n
  set q : ℕ := n / p
  set r : ℕ := n % p
  have hr_lt : r < p := Nat.mod_lt n hp_prime.pos
  have hn_eq : p * q + r = n := Nat.div_add_mod n p
  obtain ⟨a', b', hra', ha'_pow, hrb', hb'_pow, hmod⟩ := hP p hpP hp_prime r hr_lt
  refine ⟨p * q + a', p * q + b', by omega, ?_, by omega, ?_, ?_⟩
  · have hlt_r : ((a' - r : ℕ) : ℝ) ^ (2 * k) < (p : ℝ) ^ (k + 1) := by exact_mod_cast ha'_pow
    have hlt1 : ((a' - r : ℕ) : ℝ) < (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
      have h1 := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) (2 * k)) hlt_r
        (by positivity : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ))
      have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel h2k_ne, Real.rpow_one] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div] at h1
      exact h1
    have hlt2 : ((a' - r : ℕ) : ℝ) < (p : ℝ) ^ c :=
      hlt1.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le) hexp_le)
    have hcast : ((p * q + a' : ℕ) : ℝ) = (n : ℝ) + ((a' - r : ℕ) : ℝ) := by
      have : p * q + a' = n + (a' - r) := by omega
      exact_mod_cast this
    linarith
  · have hlt_r : ((b' - r : ℕ) : ℝ) ^ (2 * k) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hb'_pow
    have hlt1 : ((b' - r : ℕ) : ℝ) < (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
      have h1 := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) (2 * k)) hlt_r
        (by positivity : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ))
      have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel h2k_ne, Real.rpow_one] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div] at h1
      exact h1
    have hlt2 : ((b' - r : ℕ) : ℝ) < (p : ℝ) ^ c :=
      hlt1.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le) hexp_le)
    have hcast : ((p * q + b' : ℕ) : ℝ) = (n : ℝ) + ((b' - r : ℕ) : ℝ) := by
      have : p * q + b' = n + (b' - r) := by omega
      exact_mod_cast this
    linarith
  · have ha_mod : p * q + a' ≡ a' [MOD p] := by
      rw [Nat.ModEq, Nat.mul_add_mod]
    have hb_mod : p * q + b' ≡ b' [MOD p] := by
      rw [Nat.ModEq, Nat.mul_add_mod]
    exact (ha_mod.mul hb_mod).trans hmod
