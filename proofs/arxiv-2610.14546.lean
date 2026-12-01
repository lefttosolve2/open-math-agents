import OMAStatements.S_arxiv_2610_14546

/- First part: a = 1 contradicts 1 < |a|. Second: with x = ad, y = bc we get x = y + 1 and x³ - y³ = 1, so y(y+1) = 0; but |y| = |b||c| ≥ 4. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14546.main := by
  refine ⟨fun a ha ⟨h1, _⟩ => by subst h1; simp at ha, ?_⟩
  rintro a b c d - hb hc - ⟨h1, h2⟩
  have e : a ^ 3 * d ^ 3 - b ^ 3 * c ^ 3 = (a * d) ^ 3 - (b * c) ^ 3 := by ring
  rw [e] at h2
  have hb2 : 2 ≤ |b| := by omega
  have hc2 : 2 ≤ |c| := by omega
  have hy : 4 ≤ |b * c| := by rw [abs_mul]; nlinarith
  have hx : a * d = b * c + 1 := by linarith
  rw [hx] at h2
  have hz : (b * c) * (b * c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · rw [h] at hy; norm_num at hy
  · rw [show b * c = -1 by linarith] at hy; norm_num at hy
