import OMAStatements.S_mo_199108

open OMA.S_mo_199108

namespace OMA.P_mo_199108

lemma upper_zero (k : ℕ) (t : ℝ) (ht : 0 < t) : upper k k 0 t = 0 := by
  unfold upper
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · cases i with
    | zero =>
      exfalso
      simp at h
      linarith
    | succ j => simp
  · rfl

end OMA.P_mo_199108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199108.main) := by
  rintro ⟨f, h1, h2⟩
  obtain ⟨k, hk, t, ht, hlt⟩ := h2 1 1 0 Nat.one_pos le_rfl (Nat.zero_le 1) (1 / 4) (by norm_num)
  have hb := (h1 (k * 1) (k * 1) (k * 0) (by simpa using hk) le_rfl (by simp) t ht).1
  simp only [mul_one, mul_zero] at hb hlt
  rw [OMA.P_mo_199108.upper_zero k t ht] at hb
  linarith
