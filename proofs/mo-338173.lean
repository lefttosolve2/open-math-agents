import OMAStatements.S_mo_338173

open OMA.S_mo_338173

lemma mo_338173_power_sum (x y z : ℤ) (k : ℕ) :
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
      x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [P]
    | succ k =>
      cases k with
      | zero =>
        simp [P]
        ring
      | succ k =>
        cases k with
        | zero =>
          simp [P]
          ring
        | succ k =>
          have ih0 := ih k (by omega)
          have ih1 := ih (k + 1) (by omega)
          have ih2 := ih (k + 1 + 1) (by omega)
          simp only [P]
          rw [ih2, ih1, ih0]
          have hx4 : x ^ (k + 1 + 1 + 1 + 1) = x ^ 3 * x ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 + 1 = 3 + (k + 1) by omega]
            exact pow_add x 3 (k + 1)
          have hx3 : x ^ (k + 1 + 1 + 1) = x ^ 2 * x ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 = 2 + (k + 1) by omega]
            exact pow_add x 2 (k + 1)
          have hx2 : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by
            rw [show k + 1 + 1 = 1 + (k + 1) by omega]
            simpa using pow_add x 1 (k + 1)
          have hy4 : y ^ (k + 1 + 1 + 1 + 1) = y ^ 3 * y ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 + 1 = 3 + (k + 1) by omega]
            exact pow_add y 3 (k + 1)
          have hy3 : y ^ (k + 1 + 1 + 1) = y ^ 2 * y ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 = 2 + (k + 1) by omega]
            exact pow_add y 2 (k + 1)
          have hy2 : y ^ (k + 1 + 1) = y * y ^ (k + 1) := by
            rw [show k + 1 + 1 = 1 + (k + 1) by omega]
            simpa using pow_add y 1 (k + 1)
          have hz4 : z ^ (k + 1 + 1 + 1 + 1) = z ^ 3 * z ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 + 1 = 3 + (k + 1) by omega]
            exact pow_add z 3 (k + 1)
          have hz3 : z ^ (k + 1 + 1 + 1) = z ^ 2 * z ^ (k + 1) := by
            rw [show k + 1 + 1 + 1 = 2 + (k + 1) by omega]
            exact pow_add z 2 (k + 1)
          have hz2 : z ^ (k + 1 + 1) = z * z ^ (k + 1) := by
            rw [show k + 1 + 1 = 1 + (k + 1) by omega]
            simpa using pow_add z 1 (k + 1)
          rw [hx4, hx3, hx2, hy4, hy3, hy2, hz4, hz3, hz2]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have h := mo_338173_power_sum x y z (n - 1)
  rwa [Nat.sub_add_cancel hn] at h
