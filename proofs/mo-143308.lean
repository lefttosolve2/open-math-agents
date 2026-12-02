import OMAStatements.S_mo_143308
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm he
  obtain ⟨n, rfl⟩ := he
  have h2 : (n + n) / 2 = n := by omega
  unfold OMA.S_mo_143308.IsSolution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [h2] at hk
    have key : ∀ j ∈ Finset.range (n + n),
        (fun i : ℕ => if i = 0 then (2 - ((n + n : ℕ) : ℂ)) / 2 else 1) j *
        (fun i : ℕ => if i = 0 then (2 - ((n + n : ℕ) : ℂ)) / 2 else 1) ((2 * k + (n + n) - j) % (n + n))
        = 1 + ((2 - ((n + n : ℕ) : ℂ)) / 2 - 1) * (if j = 0 then 1 else 0)
            + ((2 - ((n + n : ℕ) : ℂ)) / 2 - 1) * (if j = 2 * k then 1 else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases a : j = 0
      · subst a
        have : (2 * k + (n + n) - 0) % (n + n) = 2 * k := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [this]
        have : (2 * k = 0) = False := by simp; omega
        simp [this]
        intro h; omega
      · by_cases b : j = 2 * k
        · subst b
          have : (2 * k + (n + n) - 2 * k) % (n + n) = 0 := by
            rw [Nat.add_sub_cancel_left]; simp
          simp only [this]
          simp [a]
        · have : (2 * k + (n + n) - j) % (n + n) ≠ 0 := by
            intro h
            have := (Nat.dvd_of_mod_eq_zero h)
            obtain ⟨c, hc⟩ := this
            rcases c with _ | _ | c
            · omega
            · omega
            · have : (n + n) * 2 ≤ (n + n) * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
              omega
          simp [a, b, this]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq' (Finset.range (n+n)) 0, Finset.sum_ite_eq' (Finset.range (n+n)) (2*k)]
    simp [Finset.mem_range, show 2 * k < n + n by omega, show 0 < n + n by omega]
    push_cast
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [h2] at hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have : k ≠ 0 := by omega
    have : n + n - k ≠ 0 := by omega
    simp [*]
  · rw [h2, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [h2] at hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have : k ≠ 0 := by omega
    have : n + k ≠ 0 := by omega
    have : 2 * k ≠ 0 := by omega
    simp [*]
  · simp
