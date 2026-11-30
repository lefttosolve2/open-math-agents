import OMAStatements.S_arxiv_2411_02312

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02312.main := by
  intro K _ y hy hy4 a b
  have hd : y - y⁻¹ ≠ 0 := by
    intro h
    apply hy4
    field_simp at h
    have : y ^ 2 = 1 := by linear_combination h
    linear_combination (y ^ 2 + 1) * this
  have hd2 : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := by
    intro h
    apply hy4
    field_simp at h
    linear_combination h
  have ha : y ^ a ≠ 0 := zpow_ne_zero a hy
  have hb : y ^ b ≠ 0 := zpow_ne_zero b hy
  have e3 : ∀ n : ℤ, (y ^ 2) ^ n = (y ^ n) ^ 2 := fun n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
  have e4 : y ^ (2 : ℤ) = y ^ 2 := by simp
  simp only [OMA.S_arxiv_2411_02312.qint2, OMA.S_arxiv_2411_02312.qint, zpow_neg, zpow_add₀ hy,
    e3, e4]
  generalize y ^ a = u at *
  generalize y ^ b = v at *
  have hv2 : (y ^ 2) ^ 2 ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring
