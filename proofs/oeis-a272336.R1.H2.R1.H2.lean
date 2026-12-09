import OMAReductions.R_oeis_a272336_R1_H2_R1

/-!
Step oeis-a272336.R1.H2.R1.H2. The `n ≤ 100` with `n % 8 = 7` are 7, 15, ..., 95; among them only
63 = 3 * 3 * 7 is not squarefree. Each of the other eleven gets an explicit witness `(x, y, z, w)`
with `0 < z`, `n = x^2 + y^2 + z^2 + w^2` and `x^4 + y^3 * z = r * r` (found by search), checked
by `norm_num`. The other residues are excluded by `omega`.
-/

theorem OMA.solution : OMA.R_oeis_a272336_R1_H2_R1.H2 := by
  intro n hmod hsq hle
  interval_cases n
  all_goals try omega
  · exact ⟨1, 2, 1, 1, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 2, 3, 3, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨1, 2, 1, 5, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨1, 2, 3, 5, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 2, 1, 7, by norm_num, by norm_num, 3, by norm_num⟩
  · exact absurd (hsq 3 ⟨7, by norm_num⟩) (by rw [Nat.isUnit_iff]; norm_num)
  · exact ⟨5, 6, 1, 3, by norm_num, by norm_num, 29, by norm_num⟩
  · exact ⟨3, 6, 3, 5, by norm_num, by norm_num, 27, by norm_num⟩
  · exact ⟨1, 2, 1, 9, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨1, 2, 3, 9, by norm_num, by norm_num, 5, by norm_num⟩
