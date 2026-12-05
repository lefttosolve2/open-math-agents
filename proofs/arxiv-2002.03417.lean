import OMAStatements.S_arxiv_2002_03417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 2 h) hgn)
  have hhm : h ≤ m := by omega
  have e1 : m + 2 - 2 = m := by omega
  have e2 : h + 2 - 1 = h + 1 := by omega
  have e3 : h + 2 - 2 = h := by omega
  have e4 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e3, e4]
  have h1 : ((m + 1).choose (h + 1) : ℚ) = (m.choose h : ℚ) + (m.choose (h + 1) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ' m h
  have h2 : ((m : ℚ) + 1) * (m.choose h : ℚ)
      = ((m + 1).choose (h + 1) : ℚ) * ((h : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m h
  have hpos : (0 : ℚ) < ((m + 1).choose (h + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : h + 1 ≤ m + 1)
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by linarith
  have hrhs : 2 + (((h + 2 : ℕ) : ℚ) - 1) / (((m + 2 : ℕ) : ℚ) - 1)
      = (2 * ((m : ℚ) + 1) + ((h : ℚ) + 1)) / ((m : ℚ) + 1) := by
    push_cast
    have e5 : (m : ℚ) + 2 - 1 = (m : ℚ) + 1 := by ring
    have e6 : (h : ℚ) + 2 - 1 = (h : ℚ) + 1 := by ring
    rw [e5, e6]
    field_simp
  rw [hrhs, div_eq_div_iff hpos.ne' hm1]
  linear_combination (-2 * ((m : ℚ) + 1)) * h1 + h2
