import OMAReductions.R_oeis_a217157_R1_H2_R1_H1_R1

-- Credit: @lxc83683625

namespace A217157TwelfthPower

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1 (digit_eq)

/-- After removing a factor of five from the base, reduction modulo 512 suffices
to determine the last nine digits of its twelfth power. -/
private theorem reduceQuotient (q u : ℕ) :
    (640 * q + 5 * u) ^ 12 % 1000000000 =
    (640 * (q % 4) + 5 * u) ^ 12 % 1000000000 := by
  have lift : 128 * q + u ≡ 128 * (q % 4) + u [MOD 512] :=
    ((Nat.mod_modEq q 4).symm.mul_left' 128).add_right u
  have same := ((lift.pow 12).mul_left' (5 ^ 12)).of_dvd
    (by decide : 1000000000 ∣ 5 ^ 12 * 512)
  have factor (t : ℕ) : 640 * t + 5 * u = 5 * (128 * t + u) := by ring
  simpa only [Nat.ModEq, factor, mul_pow] using same

/-- The two residue classes have fixed nine-digit endings for every quotient. -/
theorem twelfthPowerSuffix (q : ℕ) :
    (640 * q + 25) ^ 12 % 1000000000 = 775390625 ∧
    (640 * q + 585) ^ 12 % 1000000000 = 400390625 := by
  have table : ∀ j : Fin 4,
      (640 * j.val + 25) ^ 12 % 1000000000 = 775390625 ∧
      (640 * j.val + 585) ^ 12 % 1000000000 = 400390625 := by decide +kernel
  obtain ⟨first, second⟩ := table ⟨q % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨(reduceQuotient q 5).trans first, (reduceQuotient q 117).trans second⟩

private theorem repeatedOfSuffix (N : ℕ)
    (h : N % 1000000000 = 775390625 ∨ N % 1000000000 = 400390625) :
    HasRepeatedDigit N := by
  have bound : 100000000 ≤ N := by
    have := Nat.mod_le N 1000000000
    omega
  have len : 8 < (Nat.digits 10 N).length := by
    by_contra! hlen
    have le := Nat.pow_le_pow_right (by decide : 0 < 10) hlen
    have lt := Nat.lt_base_pow_length_digits (b := 10) (m := N) (by decide)
    norm_num at le
    omega
  rcases h with h | h
  · refine ⟨7, by omega, ?_⟩
    rw [digit_eq, digit_eq]
    norm_num
    omega
  · refine ⟨6, by omega, ?_⟩
    rw [digit_eq, digit_eq]
    norm_num
    omega

private theorem classify {rs : List ℕ} {r : ℕ} (mem : r ∈ rs)
    (checked : rs.all (fun x => decide (x % 640 = 25 ∨ x % 640 = 585)) = true) :
    r % 640 = 25 ∨ r % 640 = 585 := by
  simpa using List.all_eq_true.mp checked r mem

theorem repeatedTwelfthPower (n : ℕ) (h : n % 640 = 25 ∨ n % 640 = 585) :
    HasRepeatedDigit (n ^ 12) := by
  apply repeatedOfSuffix
  have decomp := Nat.mod_add_div n 640
  rcases h with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 640 * q + 25 := ⟨n / 640, by omega⟩
    exact Or.inl (twelfthPowerSuffix q).1
  · obtain ⟨q, rfl⟩ : ∃ q, n = 640 * q + 585 := ⟨n / 640, by omega⟩
    exact Or.inr (twelfthPowerSuffix q).2

end A217157TwelfthPower

theorem OMA.solution : OMA.R_oeis_a217157_R1_H2_R1_H1_R1.H2 := by
  intro n _ mem
  have h := A217157TwelfthPower.classify mem (by decide +kernel)
  rw [Nat.mod_mod_of_dvd n (by decide : 640 ∣ 10000000)] at h
  exact ⟨12, by decide, by decide, A217157TwelfthPower.repeatedTwelfthPower n h⟩
