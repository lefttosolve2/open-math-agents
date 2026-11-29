import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5

-- Step Erdos687.erdos_687.parts.iii.R5.H1: hypothesis H1 of reduction Erdos687.erdos_687.parts.iii.R5
-- Credit: @xor2k

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5.H1 := by
  intro h ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
  set k := k0 + 1 with hk_def
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1k_lt : (1 : ℝ) / (k : ℝ) < ε := by
    simpa [hk_def, Nat.cast_add, Nat.cast_one] using hk0
  obtain ⟨X, hX⟩ := h k hk1
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hS_ne : {y : ℕ | Green46.IsCoveredByResidues x y}.Nonempty :=
    ⟨0, fun _ => 0, fun m hm => by simp at hm⟩
  have hS_bdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} := by
    refine ⟨x ^ (k + 1), ?_⟩
    intro y hy
    have hpow : y ^ k ≤ x ^ (k + 1) := hX x hxX y hy
    have hy_le : y ≤ y ^ k := Nat.le_self_pow (by omega : k ≠ 0) y
    exact hy_le.trans hpow
  have hY_mem : Green46.IsCoveredByResidues x (Erdos687.Y x) :=
    Nat.sSup_mem hS_ne hS_bdd
  have hY_pow : (Erdos687.Y x) ^ k ≤ x ^ (k + 1) := hX x hxX (Erdos687.Y x) hY_mem
  have hY_powR : (Erdos687.Y x : ℝ) ^ k ≤ (x : ℝ) ^ (k + 1) := by exact_mod_cast hY_pow
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx0R : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hexp_le : ((k + 1 : ℕ) : ℝ) ≤ (1 + ε) * (k : ℝ) := by
    have h1 : (1 : ℝ) < ε * (k : ℝ) := (div_lt_iff₀ hk_pos).mp h1k_lt
    push_cast
    linarith
  have hpow_rpow : (x : ℝ) ^ (k + 1) ≤ ((x : ℝ) ^ (1 + ε)) ^ k := by
    calc (x : ℝ) ^ (k + 1)
        = (x : ℝ) ^ (((k + 1 : ℕ) : ℝ)) := (Real.rpow_natCast (x : ℝ) (k + 1)).symm
      _ ≤ (x : ℝ) ^ ((1 + ε) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1R hexp_le
      _ = ((x : ℝ) ^ (1 + ε)) ^ (k : ℝ) := Real.rpow_mul hx0R (1 + ε) (k : ℝ)
      _ = ((x : ℝ) ^ (1 + ε)) ^ k := Real.rpow_natCast _ k
  have hY_le : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) (hY_powR.trans hpow_rpow)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  exact hY_le
