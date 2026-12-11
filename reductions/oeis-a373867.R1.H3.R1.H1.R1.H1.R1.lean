import OMAReductions.R_oeis_a373867_R1_H3_R1_H1_R1

/-!
# A narrow range for a Leyland square

When `y ≥ 4 * x`, the summand `y^x` is positive and small enough that
`x^y + y^x` lies between consecutive squares. Modulo three, at least one of
the bases must be divisible by three. Fermat's right-triangle theorem rules
out both bases being multiples of four. The remaining cases are split by
whether one or both bases are divisible by three.
-/

namespace OMA.R_oeis_a373867_R1_H3_R1_H1_R1_H1_R1

private theorem linear_le_pow (x : ℕ) (hx : 6 ≤ x) (r : ℕ) :
    2 * (r + 3) ≤ x^(r + 1) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ]
    calc
      2 * (r + 1 + 3) ≤ 2 * (r + 3) * 6 := by omega
      _ ≤ 2 * (r + 3) * x := Nat.mul_le_mul_left _ hx
      _ ≤ x^(r + 1) * x := Nat.mul_le_mul_right _ ih

private theorem square_ne_of_four_mul_le {x y z : ℕ} (hx : 6 ≤ x)
    (hy : y % 2 = 0) (hxy : 4 * x ≤ y) : x^y + y^x ≠ z^2 := by
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  let t := y / 2
  let q := t / x
  have hyt : y = t * 2 := by dsimp [t]; omega
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hxpos).2 (by omega)
  have htlo : q * x ≤ t := Nat.div_mul_le_self t x
  have hthi : t < (q + 1) * x := Nat.lt_mul_of_div_lt (Nat.lt_succ_self q) hxpos
  have hqpow : 2 * (q + 1) ≤ x^(q - 1) := by
    have he := linear_le_pow x hx (q - 2)
    rw [show q - 2 + 3 = q + 1 by omega, show q - 2 + 1 = q - 1 by omega] at he
    exact he
  have hyq : y ≤ x^q := by
    calc
      y = t * 2 := hyt
      _ ≤ ((q + 1) * x) * 2 := Nat.mul_le_mul_right 2 hthi.le
      _ = (2 * (q + 1)) * x := by ring
      _ ≤ x^(q - 1) * x := Nat.mul_le_mul_right x hqpow
      _ = x^q := by rw [← pow_succ, show q - 1 + 1 = q by omega]
  have hsmall : y^x ≤ x^t := by
    calc
      y^x ≤ (x^q)^x := Nat.pow_le_pow_left hyq x
      _ = x^(q * x) := (pow_mul _ _ _).symm
      _ ≤ x^t := Nat.pow_le_pow_right hxpos htlo
  have hsquare : x^y = (x^t)^2 := by rw [← pow_mul, ← hyt]
  have hyxpos : 0 < y^x := pow_pos hypos _
  intro he
  rw [hsquare] at he
  by_cases hz : z ≤ x^t
  · have hs := Nat.pow_le_pow_left hz 2
    omega
  · have hs := Nat.pow_le_pow_left (show x^t + 1 ≤ z by omega) 2
    have hexpand : (x^t + 1)^2 = (x^t)^2 + (x^t + x^t + 1) := by ring
    rw [hexpand] at hs
    omega

private theorem square_residue_three (a : ℕ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1 := by
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  rw [Nat.pow_mod]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha with h | h | h <;> norm_num [h]

private theorem even_pow_mod_three {a n : ℕ} (ha : ¬ 3 ∣ a) (hn : n % 2 = 0) :
    a^n % 3 = 1 := by
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hne : a % 3 ≠ 0 := fun h => ha (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hsq : a^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have h : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h | h <;> norm_num [h]
  have hn' : n = 2 * (n / 2) := by omega
  rw [hn', pow_mul, Nat.pow_mod, hsq]
  simp

private theorem square_ne_of_three_not_dvd {x y z : ℕ} (hx : x % 2 = 0)
    (hy : y % 2 = 0) (hx3 : ¬ 3 ∣ x) (hy3 : ¬ 3 ∣ y) : x^y + y^x ≠ z^2 := by
  intro he
  have hm := congrArg (fun a : ℕ => a % 3) he
  change (x^y + y^x) % 3 = z^2 % 3 at hm
  rw [Nat.add_mod, even_pow_mod_three hx3 hy, even_pow_mod_three hy3 hx] at hm
  rcases square_residue_three z with h | h <;> rw [h] at hm <;> contradiction

private theorem square_ne_of_four_dvd {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hx4 : 4 ∣ x) (hy4 : 4 ∣ y) : x^y + y^x ≠ z^2 := by
  obtain ⟨r, hr⟩ := hx4
  obtain ⟨s, hs⟩ := hy4
  have hxp : x^y = (x^s)^4 := by rw [← pow_mul, Nat.mul_comm s 4, ← hs]
  have hyp : y^x = (y^r)^4 := by rw [← pow_mul, Nat.mul_comm r 4, ← hr]
  intro he
  rw [hxp, hyp] at he
  have he' : ((x^s : ℕ) : ℤ)^4 + ((y^r : ℕ) : ℤ)^4 = (z : ℤ)^2 := by
    exact_mod_cast he
  exact not_fermat_42 (by exact_mod_cast pow_ne_zero s hx.ne')
    (by exact_mod_cast pow_ne_zero r hy.ne') he'

/-- Both bases are divisible by three. -/
def H1 : Prop := ∀ x y : ℕ, 6 ≤ x → x < y → y < 4 * x →
  x % 2 = 0 → y % 2 = 0 → (¬ ∃ a : ℕ, x = 2^a) →
  ¬ (4 ∣ x ∧ 4 ∣ y) → 3 ∣ x → 3 ∣ y → ∀ z : ℕ, x^y + y^x ≠ z^2

/-- Exactly one base is divisible by three. -/
def H2 : Prop := ∀ x y : ℕ, 6 ≤ x → x < y → y < 4 * x →
  x % 2 = 0 → y % 2 = 0 → (¬ ∃ a : ℕ, x = 2^a) →
  ¬ (4 ∣ x ∧ 4 ∣ y) → ((3 ∣ x ∧ ¬ 3 ∣ y) ∨ (¬ 3 ∣ x ∧ 3 ∣ y)) →
  ∀ z : ℕ, x^y + y^x ≠ z^2

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1_H3_R1_H1_R1.H1 := by
  intro h₁ h₂ x y hx hxy hx2 hy2 _ hxp z
  have hx6 : 6 ≤ x := by
    by_contra h
    have hv : x = 2 ∨ x = 4 := by omega
    rcases hv with rfl | rfl
    · exact hxp ⟨1, by decide⟩
    · exact hxp ⟨2, by decide⟩
  by_cases hyx : y < 4 * x
  · by_cases h4 : 4 ∣ x ∧ 4 ∣ y
    · exact square_ne_of_four_dvd (by omega) (by omega) h4.1 h4.2
    by_cases h3x : 3 ∣ x
    · by_cases h3y : 3 ∣ y
      · exact h₁ x y hx6 hxy hyx hx2 hy2 hxp h4 h3x h3y z
      · exact h₂ x y hx6 hxy hyx hx2 hy2 hxp h4 (Or.inl ⟨h3x, h3y⟩) z
    · by_cases h3y : 3 ∣ y
      · exact h₂ x y hx6 hxy hyx hx2 hy2 hxp h4 (Or.inr ⟨h3x, h3y⟩) z
      · exact square_ne_of_three_not_dvd hx2 hy2 h3x h3y
  · exact square_ne_of_four_mul_le hx6 hy2 (by omega)

end OMA.R_oeis_a373867_R1_H3_R1_H1_R1_H1_R1
