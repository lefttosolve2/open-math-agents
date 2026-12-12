import OMAStatements.S_mse_3586069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3586069.main := by
  intro f g hf hg f1 g1 hfr hgr
  have inv : ∀ n, 1 ≤ n → 1 / (f n + 1) - 1 / (g n + 1) = 1 / 6 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [f1, g1]; norm_num
    | succ n hn ih =>
      have hf0 : f n ≠ 0 := (hf n).ne'
      have hg0 : g n ≠ 0 := (hg n).ne'
      have hf1 : f n + 1 ≠ 0 := by linarith [hf n]
      have hg1 : g n + 1 ≠ 0 := by linarith [hg n]
      have e1 : f (n + 1) + 1 = (f n + 1) * (g n + 1) / g n := by
        rw [hfr n hn]
        first | (field_simp; ring) | field_simp
      have e2 : g (n + 1) + 1 = (f n + 1) * (g n + 1) / f n := by
        rw [hgr n hn]
        first | (field_simp; ring) | field_simp
      rw [e1, e2, one_div_div, one_div_div, ← ih]
      first | (field_simp; ring) | field_simp
  have h := inv 2020 (by norm_num)
  have hg2 : 0 < 1 / (g 2020 + 1) := one_div_pos.mpr (by linarith [hg 2020])
  have hlt : 1 / 6 < 1 / (f 2020 + 1) := by linarith
  have hpos : 0 < f 2020 + 1 := by linarith [hf 2020]
  have := (one_div_lt_one_div (by norm_num : (0 : ℝ) < 6) hpos).mp hlt
  linarith
