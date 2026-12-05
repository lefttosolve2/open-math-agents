import OMAReductions.R_oeis_a232465_R1

-- Step oeis-a232465.R1.H2: hypothesis H2 of reduction oeis-a232465.R1
-- Credit: @markgoho

theorem OMA.nth_of_count (k q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = k) :
    Nat.nth Nat.Prime k = q := by
  rw [← hc, Nat.nth_count hq]

theorem OMA.solution : OMA.R_oeis_a232465_R1.H2 := by
  have e0 : Nat.nth Nat.Prime 0 = 2 := OMA.nth_of_count 0 2 (by norm_num) (by decide)
  have e1 : Nat.nth Nat.Prime 1 = 3 := OMA.nth_of_count 1 3 (by norm_num) (by decide)
  have e2 : Nat.nth Nat.Prime 2 = 5 := OMA.nth_of_count 2 5 (by norm_num) (by decide)
  have e3 : Nat.nth Nat.Prime 3 = 7 := OMA.nth_of_count 3 7 (by norm_num) (by decide)
  have e4 : Nat.nth Nat.Prime 4 = 11 := OMA.nth_of_count 4 11 (by norm_num) (by decide)
  rintro n (rfl | rfl | rfl)
  · rintro ⟨k, hk0, hk, _⟩
    omega
  · rintro ⟨k, hk0, hk, h⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [OMA.S_oeis_a232465.prime, Nat.sub_self, Nat.reduceSub, e0, e1] at h
    revert h; decide
  · rintro ⟨k, hk0, hk, h⟩
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;>
      simp only [OMA.S_oeis_a232465.prime, Nat.sub_self, Nat.reduceSub, e0, e1, e2, e3, e4] at h <;>
      revert h <;> decide
