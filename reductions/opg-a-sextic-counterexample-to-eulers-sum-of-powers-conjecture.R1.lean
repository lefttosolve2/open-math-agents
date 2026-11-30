import OMAStatements.S_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture

-- Reduction opg-a-sextic-counterexample-to-eulers-sum-of-powers-conjecture.R1 of A sextic counterexample to Euler's sum of powers conjecture
-- Credit: @sparklesviii23
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1

/-- For fixed a,b,c,f, the remaining sum is u * (u² - 3v²).
Here u is the sum of the two missing squares and v is their product of bases.
The two square tests reconstruct the bases without searching pairs of sixth powers. -/
def H1 : Prop :=
  ∃ a b c f u v s d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < f ∧
    d < s ∧ s % 2 = d % 2 ∧ s ^ 2 = u + 2 * v ∧ d ^ 2 + 2 * v = u ∧
    f ^ 6 + 3 * u * v ^ 2 = a ^ 6 + b ^ 6 + c ^ 6 + u ^ 3

/-- Recover two positive bases from their sum and difference. -/
def H2 : Prop :=
  ∀ u v s d : ℕ, d < s → s % 2 = d % 2 →
    s ^ 2 = u + 2 * v → d ^ 2 + 2 * v = u →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = u ∧ x * y = v

theorem reconstruct : H2 := by
  intro u v s d hlt hpar hs hd
  let x := (s + d) / 2
  let y := (s - d) / 2
  have hsum : s = x + y := by dsimp [x, y]; omega
  have hdiff : x = d + y := by dsimp [x, y]; omega
  refine ⟨x, y, by dsimp [x]; omega, by dsimp [y]; omega, ?_, ?_⟩ <;>
    rw [hsum, hdiff] at hs <;> rw [hdiff] <;> nlinarith

/-- Every pair with x ≥ y supplies both of the square tests. -/
theorem square_tests (y t : ℕ) :
    ((y + t) + y) ^ 2 = ((y + t) ^ 2 + y ^ 2) + 2 * ((y + t) * y) ∧
    t ^ 2 + 2 * ((y + t) * y) = (y + t) ^ 2 + y ^ 2 := by
  constructor <;> ring

/-- Balancing the three sixth-power residues 0, 1, and -1 modulo 13
turns the congruence on five summands into an ordinary integer equality. -/
theorem balanced_residues (a b c x y f : ℤ)
    (h : a^6 + b^6 + c^6 + x^6 + y^6 = f^6) :
    let r := fun z : ℤ => (z^6 + 1) % 13 - 1
    r a + r b + r c + r x + r y = r f := by
  dsimp
  have bound (z : ℤ) : (z^6 + 1) % 13 ≤ 2 := by
    have hz : z^6 % 13 = (z % 13)^6 % 13 := ((Int.mod_modEq z 13).pow 6).symm
    rw [Int.add_emod, hz]
    have hlo := Int.emod_nonneg z (by decide : (13 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 13)
    interval_cases z % 13 <;> decide
  have := bound a
  have := bound b
  have := bound c
  have := bound x
  have := bound y
  have := bound f
  omega

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture.main := by
  rintro ⟨a, b, c, f, u, v, s, d, ha, hb, hc, hf, hlt, hpar, hs, hd, he⟩ recover
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := recover u v s d hlt hpar hs hd
  refine ⟨a, b, c, x, y, f, ha, hb, hc, hx, hy, hf, ?_⟩
  linarith only [he, show (x ^ 2 + y ^ 2) ^ 3 =
    x ^ 6 + y ^ 6 + 3 * (x ^ 2 + y ^ 2) * (x * y) ^ 2 by ring]

end OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1
