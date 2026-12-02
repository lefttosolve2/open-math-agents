import OMAReductions.R_Erdos61_erdos_61_R2

-- Step Erdos61.erdos_61.R2.H1: hypothesis H1 of reduction Erdos61.erdos_61.R2

open Filter

lemma OMA.erdos61_root_le (n a k : ℕ) (hk : 0 < k) (h : n ≤ a ^ k) :
    (n : ℝ) ^ ((1 : ℝ) / k) ≤ (a : ℝ) := by
  have h1 : (n : ℝ) ≤ (a : ℝ) ^ k := by exact_mod_cast h
  have h2 : (n : ℝ) ^ ((1 : ℝ) / k) ≤ ((a : ℝ) ^ k) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
  have hk' : (k : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk'] at h2
  rw [one_div]
  exact h2

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2.H1 := by
  intro h m H
  obtain ⟨k, hk, hev⟩ := h m H
  refine ⟨(1 : ℝ) / k, by positivity, ?_⟩
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [hev] with n hn G hG
  rcases hn G hG with h1 | h1
  · exact Or.inl (OMA.erdos61_root_le _ _ _ hk h1)
  · exact Or.inr (OMA.erdos61_root_le _ _ _ hk h1)
