import OMAStatements.S_arxiv_1807_05121

open OMA.S_arxiv_1807_05121 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hk
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = r + 4 + m := ⟨k - (r + 4), by omega⟩
  have e1 : (r + 4 + m).choose (r + 1 + 1) * (r + 2) * (r + 1) =
      (r + m + 4) * (r + m + 3) * (r + m + 2).choose r := by
    have a := Nat.add_one_mul_choose_eq (r + m + 3) (r + 1)
    have b := Nat.add_one_mul_choose_eq (r + m + 2) r
    rw [show r + 4 + m = r + m + 3 + 1 by ring]
    calc (r + m + 3 + 1).choose (r + 1 + 1) * (r + 2) * (r + 1)
        = ((r + m + 3 + 1).choose (r + 1 + 1) * (r + 1 + 1)) * (r + 1) := by ring
      _ = (r + m + 3 + 1) * ((r + m + 2 + 1).choose (r + 1) * (r + 1)) := by rw [← a]; ring
      _ = (r + m + 3 + 1) * ((r + m + 2 + 1) * (r + m + 2).choose r) := by rw [← b]
      _ = _ := by ring
  have e2 : (r + m + 2).choose r * (m + 2) * (m + 1) =
      (r + m + 2) * (r + m + 1) * (r + m).choose r := by
    have a := Nat.choose_mul_succ_eq (r + m + 1) r
    have b := Nat.choose_mul_succ_eq (r + m) r
    rw [show r + m + 1 + 1 - r = m + 2 by omega] at a
    rw [show r + m + 1 - r = m + 1 by omega] at b
    calc (r + m + 2).choose r * (m + 2) * (m + 1)
        = ((r + m + 1 + 1).choose r * (m + 2)) * (m + 1) := by ring
      _ = (r + m + 1).choose r * (r + m + 1 + 1) * (m + 1) := by rw [← a]
      _ = ((r + m + 1).choose r * (m + 1)) * (r + m + 2) := by ring
      _ = (r + m).choose r * (r + m + 1) * (r + m + 2) := by rw [← b]
      _ = _ := by ring
  have h1 : r + 4 + m - 2 = r + m + 2 := by omega
  have h2 : r + 1 - 1 = r := by omega
  have h3 : r + 4 + m - 4 = r + m := by omega
  unfold betaSchreyer rankN coeffA
  rw [h1, h2, h3]
  have e1q : ((r + 4 + m).choose (r + 1 + 1) : ℚ) * (r + 2) * (r + 1) =
      (r + m + 4) * (r + m + 3) * (r + m + 2).choose r := by exact_mod_cast e1
  have e2q : ((r + m + 2).choose r : ℚ) * (m + 2) * (m + 1) =
      (r + m + 2) * (r + m + 1) * (r + m).choose r := by exact_mod_cast e2
  have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have c1 : ((r + 4 + m).choose (r + 1 + 1) : ℚ) =
      (r + m + 4) * (r + m + 3) * (r + m + 2).choose r / ((r + 2) * (r + 1)) := by
    rw [eq_div_iff (by positivity), ← e1q]; ring
  have c2 : ((r + m + 2).choose r : ℚ) =
      (r + m + 2) * (r + m + 1) * (r + m).choose r / ((m + 2) * (m + 1)) := by
    rw [eq_div_iff (by positivity), ← e2q]; ring
  push_cast
  rw [c1, c2]
  have d1 : (r : ℚ) + 4 + m - 1 ≠ 0 := by linarith
  have d2 : (r : ℚ) + 4 + m - (r + 1) - 1 ≠ 0 := by linarith
  have d3 : (r : ℚ) + 4 + m ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    ring
