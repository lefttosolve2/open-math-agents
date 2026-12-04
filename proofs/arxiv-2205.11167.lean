import OMAStatements.S_arxiv_2205_11167

open OMA.S_arxiv_2205_11167 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x hx
  let k : ℤ := ⌊x / 2⌋
  let z : ℝ := x - 2 * k
  have hfloor := Int.floor_le (x / 2)
  have hceil := Int.lt_floor_add_one (x / 2)
  have hz : 0 ≤ z := by dsimp [z, k]; linarith
  have hz' : z ≤ 2 := by dsimp [z, k]; linarith
  have hsq : (z - 1) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  have hsq' : ((z - 1) ^ 2 + 1) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (by positivity : 0 ≤ (z - 1) ^ 2 + 3)]
  by_cases h : z ≤ 1
  · have hB := hx k sphereB (by simp [spinalSpheres])
    change sphereB.Exterior z 0 (0 + 4 * (k : ℝ) * 0) at hB
    norm_num [SpinalSphere.Exterior, sphereB] at hB
    have hn : z ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1 + z)]
    nlinarith
  · have hB := hx k sphereBInv (by simp [spinalSpheres])
    change sphereBInv.Exterior z 0 (0 + 4 * (k : ℝ) * 0) at hB
    norm_num [SpinalSphere.Exterior, sphereBInv] at hB
    have hn : (2 * z - 4) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ z - 1) (by linarith : 0 ≤ 3 - z)]
    nlinarith
