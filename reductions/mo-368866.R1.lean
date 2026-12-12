import OMAStatements.S_mo_368866

/-!
# mo-368866, R1: 2-adic descent for x^2 + y^3 = z!

Target: every solution of x^2 + y^3 = z! in natural numbers has z <= 21
(the largest known solution is 6389296200^2 + 2173500^3 = 21!; OEIS A273553).

For z >= 8 we have 64 | z!, and a 2-adic analysis of x^2 + y^3 modulo 8 and 16 shows:

* x and y have the same parity (otherwise the left side is odd);
* if both are odd, then x^2 = 1 (mod 8), so y^3 = 7 (mod 8), i.e. y = 7 (mod 8);
* if both are even, x = 2a, y = 2b, then a^2 + 2 b^3 = 0 (mod 16), which forces 4 | a and
  2 | b; hence x = 8u, y = 4w and x^2 + y^3 = 64 (u^2 + w^3).

So the problem splits into the odd branch H1 (with the extra congruence y = 7 mod 8) and the
descended even branch H2, where the equation becomes 64 (u^2 + w^3) = z!. The known solution
for z = 21 lies in the even branch (u = 798662025, w = 543375).
-/

namespace OMA.R_mo_368866_R1

/-- Odd branch: x odd and y = 7 (mod 8). -/
def H1 : Prop := ∀ x y z : ℕ, x % 2 = 1 → y % 8 = 7 → x ^ 2 + y ^ 3 = z.factorial → z ≤ 21

/-- Even branch after 2-adic descent: 64 (u^2 + w^3) = z! forces z <= 21. -/
def H2 : Prop := ∀ u w z : ℕ, 64 * (u ^ 2 + w ^ 3) = z.factorial → z ≤ 21

/-- Residues modulo 8: a solution of x^2 + y^3 = 0 (mod 8) has x, y both odd with
y = 7 (mod 8), or both even. -/
theorem mod_eight (x y : ℕ) (h : (x ^ 2 + y ^ 3) % 8 = 0) :
    (x % 2 = 1 ∧ y % 8 = 7) ∨ (x % 2 = 0 ∧ y % 2 = 0) := by
  have hx := Nat.pow_mod x 2 8
  have hy := Nat.pow_mod y 3 8
  rw [Nat.add_mod, hx, hy] at h
  have h1 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hx8 : x % 8 <;> interval_cases hy8 : y % 8 <;> simp_all <;> omega

/-- Residues modulo 16: a^2 + 2 b^3 = 0 (mod 16) forces 4 | a and 2 | b. -/
theorem mod_sixteen (a b : ℕ) (h : (a ^ 2 + 2 * b ^ 3) % 16 = 0) :
    a % 4 = 0 ∧ b % 2 = 0 := by
  have ha := Nat.pow_mod a 2 16
  have hb := Nat.pow_mod b 3 16
  rw [Nat.add_mod, Nat.mul_mod, hb, ha] at h
  have h1 : a % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h2 : b % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases ha16 : a % 16 <;> interval_cases hb16 : b % 16 <;> simp_all <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_368866.main := by
  intro h1 h2 x y z h
  by_contra hz
  have hz' : 8 ≤ z := by omega
  have h64 : 64 ∣ z.factorial :=
    (show 64 ∣ (8 : ℕ).factorial by norm_num [Nat.factorial]).trans
      (Nat.factorial_dvd_factorial hz')
  have h8 : (x ^ 2 + y ^ 3) % 8 = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd ((show (8 : ℕ) ∣ 64 by norm_num).trans h64)
  rcases mod_eight x y h8 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hz (h1 x y z hx hy h)
  · obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
    have h16 : (a ^ 2 + 2 * b ^ 3) % 16 = 0 := by
      have e : (2 * a) ^ 2 + (2 * b) ^ 3 = 4 * (a ^ 2 + 2 * b ^ 3) := by ring
      rw [← h, e] at h64
      generalize a ^ 2 + 2 * b ^ 3 = t at h64 ⊢
      omega
    obtain ⟨ha, hb⟩ := mod_sixteen a b h16
    obtain ⟨u, rfl⟩ : ∃ u, a = 4 * u := ⟨a / 4, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 2 * w := ⟨b / 2, by omega⟩
    exact hz (h2 u w z (by rw [← h]; ring))

end OMA.R_mo_368866_R1
