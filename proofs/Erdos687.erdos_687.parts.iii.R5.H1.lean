import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5

-- Credit: @Oceanswave
/-! Covering nonemptiness, `sSup`-elimination, and `rpow`-lifting bridge
(`Erdos687.erdos_687.parts.iii.R5.H1`). -/

open Filter

private lemma isCoveredByResidues_zero (x : ℕ) : Green46.IsCoveredByResidues x 0 :=
  ⟨fun _ => 0, fun m hm => by
    rw [Finset.mem_Icc] at hm
    omega⟩

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5.H1 := by
  intro h2 ε hε
  set k : ℕ := max 1 ⌈1 / ε⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_inv : 1 / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / ε ≤ (k : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hk_pos]
    linarith
  obtain ⟨X, hX⟩ := h2 k hk1
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx_rpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hY_le_floor : Erdos687.Y x ≤ ⌊(x : ℝ) ^ (1 + ε)⌋₊ := by
    unfold Erdos687.Y
    refine csSup_le ⟨0, isCoveredByResidues_zero x⟩ ?_
    intro y hy
    have hpow : y ^ k ≤ x ^ (k + 1) := hX x hxX y hy
    have hpow_r : (y : ℝ) ^ k ≤ (x : ℝ) ^ (k + 1) := by exact_mod_cast hpow
    have hy_rpow : (y : ℝ) ≤ (x : ℝ) ^ (1 + 1 / (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg y) k) hpow_r
        (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg y),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)] at h1
      have hexp : ((k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 + 1 / (k : ℝ) := by
        push_cast
        field_simp
      rwa [hexp] at h1
    have hy_le : (y : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
      hy_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith))
    exact Nat.le_floor hy_le
  have hY_le_r : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
    (by exact_mod_cast hY_le_floor : (Erdos687.Y x : ℝ) ≤ (⌊(x : ℝ) ^ (1 + ε)⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _), one_mul]
  exact hY_le_r
