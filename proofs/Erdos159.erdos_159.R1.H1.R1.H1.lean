import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1

-- Take k-th roots of the moment bound: with epsilon = 1 / k and the same constant A,
-- (A * n ^ (2 - 1 / k)) ^ k = A ^ k * n ^ (2 * k - 1), so card S ^ k is at most that k-th power.

namespace OMA.Erdos159_R1_H1_R1_H1_proof

lemma root_bound (s A n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : s ^ k ≤ A ^ k * n ^ (2 * k - 1)) :
    (s : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (k : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    have h2 : 2 * k - 1 + 1 = 2 * k := by omega
    exact_mod_cast h2
  have hexp : ((2 : ℝ) - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [sub_mul, one_div, inv_mul_cancel₀ hkR]
    linarith
  have e : (n : ℝ) ^ (2 * k - 1) = ((n : ℝ) ^ ((2 : ℝ) - 1 / (k : ℝ))) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) - 1 / (k : ℝ))) k, ← Real.rpow_mul hnpos.le,
      hexp, Real.rpow_natCast]
  have hR : (s : ℝ) ^ k ≤ ((A : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (k : ℝ))) ^ k := by
    rw [mul_pow, ← e]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ hk0 (by positivity) hR

end OMA.Erdos159_R1_H1_R1_H1_proof

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos159_erdos_159_R1_H1_R1.H1
  rintro ⟨k, A, hk, hA, hb⟩
  refine ⟨1 / (k : ℝ), A, ?_, ?_, ?_, ?_⟩
  · exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  · rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hk
  · exact_mod_cast hA
  · intro n m G S hn h1 h2 h3 h4
    exact OMA.Erdos159_R1_H1_R1_H1_proof.root_bound S.card A n k hk hn (hb n m G S hn h1 h2 h3 h4)
