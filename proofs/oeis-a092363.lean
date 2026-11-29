import OMAStatements.S_oeis_a092363

open OMA.S_oeis_a092363

private theorem rootDistance_nonneg (n k : ℕ) : 0 ≤ rootDistance n k := by
  unfold rootDistance
  exact le_min (sub_nonneg.mpr (Int.floor_le _)) (sub_nonneg.mpr (Int.le_ceil _))

private theorem rootDistance_square (m : ℕ) : rootDistance (m ^ 2) 2 = 0 := by
  unfold rootDistance
  have hs : (↑(m ^ 2) : ℝ) ^ (1 / (↑(2 : ℕ) : ℝ)) = m := by
    rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Nat.cast_pow,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
  rw [hs]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092363.main) := by
  rintro ⟨a, ha, hlim⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) < (a n : ℝ) / n :=
    (tendsto_order.1 hlim).1 _ (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  set m : ℕ := N + 2 with hm
  have hlarge : N ≤ m ^ 2 := by nlinarith
  have htwo : 2 ≤ m ^ 2 := by nlinarith
  obtain ⟨hmin, _, hd⟩ := ha (m ^ 2) htwo
  obtain ⟨hbest, htie⟩ := hd 2 le_rfl htwo
  rw [rootDistance_square] at hbest htie
  have heq : a (m ^ 2) = 2 :=
    le_antisymm (htie (le_antisymm (rootDistance_nonneg _ _) hbest)) hmin
  have hcontra := hN (m ^ 2) hlarge
  rw [heq] at hcontra
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hp : (0 : ℝ) < (↑(m ^ 2) : ℝ) := by positivity
  have hbound := (lt_div_iff₀ hp).mp hcontra
  push_cast at hbound
  nlinarith
