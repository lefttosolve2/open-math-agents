import OMAStatements.S_mo_286370

open OMA.S_mo_286370 in
theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p h1 h2
  let q := p * (1 - p)
  have hq : 0 < q := mul_pos (by linarith) (by linarith)
  have ht : 0 < p - 1 / 2 := by linarith
  have h4 : 0 < 1 - 4 * q := by nlinarith
  have f {a b : ℝ} (c : ℝ) (_ : 0 < c) (_ : a - b = (p - 1 / 2) * c) : a > b := by nlinarith
  simp only [P, W]
  exact ⟨⟨f (16 * q ^ 4) (by positivity) (by dsimp [q]; ring),
    f (q ^ 6 * (384 + 192 * q)) (by positivity) (by dsimp [q]; ring),
    f (q ^ 6 * (324 + 432 * q)) (by positivity) (by dsimp [q]; ring)⟩, ⟨by ring, by ring⟩,
    f (60 * q ^ 6 * (1 - 4 * q)) (by positivity) (by dsimp [q]; ring),
    f (1680 * q ^ 8 * (1 - 4 * q) * (1 + 2 * q)) (by positivity) (by dsimp [q]; ring)⟩
