import OMAStatements.S_oeis_a260078

-- Reduction oeis-a260078.R1 of A260078: Least positive integer k such that prime(k*n)-1+(prime(h*n)-1) = prime(i*n)-1 and prime(k*n)-1-(prime(h*n)-1) = prime(j*n)-1 for s
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a260078_R1

open OMA.S_oeis_a260078

lemma mem_of_rank_mul {m x : ℤ} {a n : ℕ} (ha : 1 ≤ a) (hx : x ∈ S m (a * n)) :
    x ∈ S m n := by
  obtain ⟨k, hk, h⟩ := hx
  exact ⟨k * a, Nat.mul_pos hk ha, by simpa only [Nat.mul_assoc] using h⟩

lemma prime_sub_shift_not_dvd {m x : ℤ} {n q : ℕ} (hn : 3 ≤ n)
    (hq : q.Prime) (hqle : q ≤ 3) (hx : x ∈ S m n) : ¬ (q : ℤ) ∣ x - m := by
  obtain ⟨k, hk, rfl⟩ := hx
  have hkn : n ≤ k * n := by simpa using Nat.mul_le_mul_right n hk
  have hindex : 1 < k * n - 1 := by omega
  have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k * n - 1)
  have hlarge := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hindex
  rw [Nat.nth_prime_one_eq_three] at hlarge
  intro h
  have hd : q ∣ Nat.nth Nat.Prime (k * n - 1) := by
    exact_mod_cast (show (q : ℤ) ∣ (Nat.nth Nat.Prime (k * n - 1) : ℤ) by simpa using h)
  have he := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hd
  omega

/-- The sum and difference force the second shifted term to vanish modulo six. -/
lemma six_dvd_second {m x y : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hx : x ∈ S m n) (hadd : x + y ∈ S m n) (hsub : x - y ∈ S m n) : 6 ∣ y := by
  have hx2 := prime_sub_shift_not_dvd hn Nat.prime_two (by decide) hx
  have hadd2 := prime_sub_shift_not_dvd hn Nat.prime_two (by decide) hadd
  have hy2 : (2 : ℤ) ∣ y := by omega
  have hx3 := prime_sub_shift_not_dvd hn Nat.prime_three (by decide) hx
  have hadd3 := prime_sub_shift_not_dvd hn Nat.prime_three (by decide) hadd
  have hsub3 := prime_sub_shift_not_dvd hn Nat.prime_three (by decide) hsub
  have hres : y % 3 = 0 ∨ (x - m + y) % 3 = 0 ∨ (x - m - y) % 3 = 0 := by
    by_cases hy : y % 3 = 0
    · exact Or.inl hy
    have hxCases : (x - m) % 3 = 1 ∨ (x - m) % 3 = 2 := by omega
    have hyCases : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rw [Int.add_emod (x - m) y, Int.sub_emod (x - m) y]
    rcases hxCases with ha | ha <;> rcases hyCases with hb | hb <;> norm_num [ha, hb]
  have hy3 : (3 : ℤ) ∣ y := by omega
  omega

lemma configuration_iff_six {m : ℤ} {n : ℕ} (hn : 3 ≤ n) :
    (∃ x ∈ S m n, ∃ y ∈ S m n, x ≠ y ∧ x + y ∈ S m n ∧ x - y ∈ S m n) ↔
    (∃ x ∈ S m n, ∃ t : ℤ, 6 * t ∈ S m n ∧ x ≠ 6 * t ∧
      x + 6 * t ∈ S m n ∧ x - 6 * t ∈ S m n) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy, ha, hs⟩
    obtain ⟨t, rfl⟩ := six_dvd_second hn hx ha hs
    exact ⟨x, hx, t, hy, hxy, ha, hs⟩
  · rintro ⟨x, hx, t, ht, hxt, ha, hs⟩
    exact ⟨x, hx, 6 * t, ht, hxt, ha, hs⟩

/-- The shift by minus one, on ranks at which neither two nor three occurs. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  ∃ x ∈ S (-1) n, ∃ t : ℤ, 6 * t ∈ S (-1) n ∧ x ≠ 6 * t ∧
    x + 6 * t ∈ S (-1) n ∧ x - 6 * t ∈ S (-1) n

/-- The other coprime shifts, with the same restriction on the second term. -/
def H2 : Prop := ∀ m : ℤ, Int.gcd 6 m = 1 → m ≠ -1 → ∀ n : ℕ, 3 ≤ n →
  ∃ x ∈ S m n, ∃ t : ℤ, 6 * t ∈ S m n ∧ x ≠ 6 * t ∧
    x + 6 * t ∈ S m n ∧ x - 6 * t ∈ S m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260078.main := by
  intro h1 h2
  have allShifts (m : ℤ) (hm : Int.gcd 6 m = 1) (n : ℕ) (hn : 1 ≤ n) :
      ∃ x ∈ S m n, ∃ y ∈ S m n, x ≠ y ∧ x + y ∈ S m n ∧ x - y ∈ S m n := by
    have hlarge : 3 ≤ 3 * n := by omega
    have h := (configuration_iff_six (m := m) hlarge).mpr
      (by
        by_cases he : m = -1
        · subst m
          exact h1 (3 * n) hlarge
        · exact h2 m hm he (3 * n) hlarge)
    obtain ⟨x, hx, y, hy, hxy, ha, hs⟩ := h
    exact ⟨x, mem_of_rank_mul (by decide) hx, y, mem_of_rank_mul (by decide) hy,
      hxy, mem_of_rank_mul (by decide) ha, mem_of_rank_mul (by decide) hs⟩
  refine ⟨?_, allShifts⟩
  intro n hn
  obtain ⟨x, hx, y, hy, _, ha, hs⟩ := allShifts (-1) (by decide) n hn
  exact ⟨x, hx, y, hy, ha, hs⟩

end OMA.R_oeis_a260078_R1
