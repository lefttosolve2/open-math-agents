import OMAStatements.S_mo_99052

namespace OMA.P_mo_99052

theorem solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, hsum, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination hsum
    rw [hz]
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    rw [← hx, ← hy] at h
    have hfac : (x ^ 2 + y ^ 2 - Z - 2 * x * y) * (x ^ 2 + y ^ 2 - Z + 2 * x * y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · refine ⟨x, -y, -(x - y), by ring, hx, by rw [neg_sq, hy], ?_⟩
      linear_combination h1
    · refine ⟨x, y, -(x + y), by ring, hx, hy, ?_⟩
      linear_combination h2

end OMA.P_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main :=
  OMA.P_mo_99052.solution
