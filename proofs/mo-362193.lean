import OMAStatements.S_mo_362193

-- Problem: mo-362193
-- Credit: @Kaarssteun

theorem mo362193_bound (c p : ℕ) (hc : 0 < c) (hp : p < 500) :
    (∃ x y : ℕ, p = x ^ 2 + c * y ^ 2) ↔ ∃ x < 23, ∃ y < 23, p = x ^ 2 + c * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩
    · by_contra hx
      rw [not_lt] at hx
      have h1 : 23 * 23 ≤ x * x := Nat.mul_le_mul hx hx
      have h2 : 0 ≤ c * y ^ 2 := Nat.zero_le _
      nlinarith
    · by_contra hy
      rw [not_lt] at hy
      have h1 : 23 * 23 ≤ y * y := Nat.mul_le_mul hy hy
      have h2 : y ^ 2 ≤ c * y ^ 2 := Nat.le_mul_of_pos_left _ hc
      have h3 : 0 ≤ x ^ 2 := Nat.zero_le _
      nlinarith
  · rintro ⟨x, _, y, _, h⟩
    exact ⟨x, y, h⟩

theorem mo362193_core3 : ∀ p < 500, (p % 3 = 1 ∧ (∀ q < 23, 2 ≤ q → q ∣ p → q = p) ∧ p ≠ 1) →
    (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x < 23, ∃ y < 23, p = x ^ 2 + 27 * y ^ 2) := by
  decide +kernel

theorem mo362193_core4 : ∀ p < 500, (p % 4 = 1 ∧ (∀ q < 23, 2 ≤ q → q ∣ p → q = p) ∧ p ≠ 1) →
    (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x < 23, ∃ y < 23, p = x ^ 2 + 64 * y ^ 2) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · intro p hp hprime h3
    rw [mo362193_bound 27 p (by norm_num) hp]
    exact mo362193_core3 p hp ⟨h3,
      fun q _ hq2 hqp => (hprime.eq_one_or_self_of_dvd q hqp).resolve_left (by omega), hprime.ne_one⟩
  · intro p hp hprime h4
    rw [mo362193_bound 64 p (by norm_num) hp]
    exact mo362193_core4 p hp ⟨h4,
      fun q _ hq2 hqp => (hprime.eq_one_or_self_of_dvd q hqp).resolve_left (by omega), hprime.ne_one⟩
