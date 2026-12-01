import OMAStatements.S_oeis_a230370

namespace OMA.X_oeis_a230370

open OMA.S_oeis_a230370 PowerSeries

theorem shift (f : ℕ → ℤ) (k : ℕ) :
    mk f * (1 - X ^ k) = mk (fun n => f n - if k ≤ n then f (n - k) else 0) := by
  ext n
  simp [mul_sub, PowerSeries.coeff_mul_X_pow']

def g (n : ℕ) : ℤ :=
  let b := fun n => a n - if 1 ≤ n then a (n - 1) else 0
  let c := fun n => b n - if 2 ≤ n then b (n - 2) else 0
  c n - if 2 ≤ n then c (n - 2) else 0

theorem lhs : mk a * ((1 - X) * (1 - X ^ 2) ^ 2) = mk g := by
  rw [show ((1 : PowerSeries ℤ) - X) * (1 - X ^ 2) ^ 2 = (1 - X ^ 1) * (1 - X ^ 2) * (1 - X ^ 2) by
    ring]
  rw [← mul_assoc, ← mul_assoc, shift, shift, shift]
  rfl

theorem d2_step (m : ℕ) : d2 (m + 2) - d2 m = if m % 2 = 0 then -1 else 1 := by
  unfold d2
  split_ifs <;> push_cast <;> omega

theorem key (k : ℕ) : g (k + 12) =
    (a (k + 12) - a (k + 11)) - 2 * (a (k + 10) - a (k + 9)) + (a (k + 8) - a (k + 7)) := by
  simp only [g]
  simp
  ring

theorem g_large (k : ℕ) : g (k + 12) = 0 := by
  have e1 : ∀ j, a (j + 7) = prog (j + 8) := fun j => by unfold a; simp
  have hp : ∀ j, prog (j + 8) - prog (j + 7) = d1 (j + 8) := fun j => by
    rw [show j + 8 = (j + 5) + 3 by ring]; simp [prog]
  have hd : ∀ j, d1 (j + 8) - d1 (j + 6) = d2 (j + 8) + d2 (j + 7) := fun j => by
    rw [show j + 8 = (j + 4) + 4 by ring, show j + 7 = (j + 3) + 4 by ring,
      show j + 6 = (j + 2) + 4 by ring]
    simp only [d1]
    ring
  have a12 : a (k + 12) = prog (k + 13) := by simpa using e1 (k + 5)
  have a11 : a (k + 11) = prog (k + 12) := by simpa using e1 (k + 4)
  have a10 : a (k + 10) = prog (k + 11) := by simpa using e1 (k + 3)
  have a9 : a (k + 9) = prog (k + 10) := by simpa using e1 (k + 2)
  have a8 : a (k + 8) = prog (k + 9) := by simpa using e1 (k + 1)
  have a7 : a (k + 7) = prog (k + 8) := e1 k
  have p1 : prog (k + 13) - prog (k + 12) = d1 (k + 13) := by simpa using hp (k + 5)
  have p2 : prog (k + 11) - prog (k + 10) = d1 (k + 11) := by simpa using hp (k + 3)
  have p3 : prog (k + 9) - prog (k + 8) = d1 (k + 9) := by simpa using hp (k + 1)
  have q1 : d1 (k + 13) - d1 (k + 11) = d2 (k + 13) + d2 (k + 12) := by simpa using hd (k + 5)
  have q2 : d1 (k + 11) - d1 (k + 9) = d2 (k + 11) + d2 (k + 10) := by simpa using hd (k + 3)
  have s1 := d2_step (k + 11)
  have s2 := d2_step (k + 10)
  rw [show k + 11 + 2 = k + 13 by ring] at s1
  rw [show k + 10 + 2 = k + 12 by ring] at s2
  rw [key, a12, a11, a10, a9, a8, a7]
  split_ifs at s1 s2 <;> omega

end OMA.X_oeis_a230370

open OMA.S_oeis_a230370 OMA.X_oeis_a230370 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230370.main := by
  rw [lhs]
  rw [← map_ofNat (C (R := ℤ)) 11, ← map_ofNat (C (R := ℤ)) 5, ← map_ofNat (C (R := ℤ)) 21,
    ← map_ofNat (C (R := ℤ)) 6, ← map_ofNat (C (R := ℤ)) 9, ← map_ofNat (C (R := ℤ)) 3]
  ext n
  rw [coeff_mk, coeff_X_pow_mul']
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
    rw [g_large]
    split_ifs <;> omega
