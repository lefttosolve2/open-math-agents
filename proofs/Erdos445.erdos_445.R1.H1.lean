import OMAReductions.R_Erdos445_erdos_445_R1

-- Step Erdos445.erdos_445.R1.H1
-- Credit: @xor2k

open Filter

theorem OMA.solution : OMA.R_Erdos445_erdos_445_R1.H1 := by
  intro h c hc
  set δ : ℝ := c - 1 / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨k, hk_lt⟩ := exists_nat_gt (1 / (2 * δ))
  have hk_pos : 1 ≤ k := by
    have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_lt
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < k)
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_le : ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ≤ c := by
    have h1 : 1 < 2 * δ * (k : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hk_lt
      linarith
    push_cast
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    dsimp only [δ] at h1
    linarith
  obtain ⟨P, hP⟩ := h k hk_pos
  filter_upwards [eventually_ge_atTop (max P 2)] with p hp hprime n
  have hpP : P ≤ p := le_trans (le_max_left P 2) hp
  have hp2 : 2 ≤ p := le_trans (le_max_right P 2) hp
  have hp_pos : 0 < p := by omega
  set r : ℕ := n % p
  set q : ℕ := n / p
  have hr_lt : r < p := Nat.mod_lt n hp_pos
  have hn_eq : p * q + r = n := Nat.div_add_mod n p
  obtain ⟨a', b', ha'r, ha'pow, hb'r, hb'pow, hab'⟩ := hP p hpP hprime r hr_lt
  refine ⟨a' + p * q, b' + p * q, by omega, ?_, by omega, ?_, ?_⟩
  · have hbound : ((a' - r : ℕ) : ℝ) < (p : ℝ) ^ c := by
      have hpowR : (((a' - r : ℕ) : ℝ)) ^ (2 * k) < ((p : ℝ)) ^ (k + 1) := by
        exact_mod_cast ha'pow
      have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      have h1 : ((a' - r : ℕ) : ℝ) < ((p : ℝ) ^ (k + 1)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
        have := Real.rpow_lt_rpow (by positivity) hpowR (by positivity : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (ne_of_gt h2k_pos), Real.rpow_one] at this
        exact this
      have h2 : ((p : ℝ) ^ (k + 1)) ^ (1 / ((2 * k : ℕ) : ℝ)) =
          (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
      have h3 : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (p : ℝ) ^ c :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) hexp_le
      exact lt_of_lt_of_le (h2 ▸ h1) h3
    have hdiff : (a' + p * q : ℕ) = n + (a' - r) := by omega
    rw [hdiff, Nat.cast_add]
    linarith
  · have hbound : ((b' - r : ℕ) : ℝ) < (p : ℝ) ^ c := by
      have hpowR : (((b' - r : ℕ) : ℝ)) ^ (2 * k) < ((p : ℝ)) ^ (k + 1) := by
        exact_mod_cast hb'pow
      have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      have h1 : ((b' - r : ℕ) : ℝ) < ((p : ℝ) ^ (k + 1)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
        have := Real.rpow_lt_rpow (by positivity) hpowR (by positivity : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (ne_of_gt h2k_pos), Real.rpow_one] at this
        exact this
      have h2 : ((p : ℝ) ^ (k + 1)) ^ (1 / ((2 * k : ℕ) : ℝ)) =
          (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
      have h3 : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (p : ℝ) ^ c :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) hexp_le
      exact lt_of_lt_of_le (h2 ▸ h1) h3
    have hdiff : (b' + p * q : ℕ) = n + (b' - r) := by omega
    rw [hdiff, Nat.cast_add]
    linarith
  · have ha_mod : a' + p * q ≡ a' [MOD p] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hb_mod : b' + p * q ≡ b' [MOD p] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact (ha_mod.mul hb_mod).trans hab'
