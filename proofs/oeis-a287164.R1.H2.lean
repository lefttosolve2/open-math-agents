import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-! A prime `p ≡ 1, 9, 11, 19 (mod 40)` is `x^2 + 10 y^2`. `-10 = (-2) * 5` is a square mod `p`
(quadratic reciprocity), Thue's lemma gives `x^2 + 10 y^2 = k p` with `1 ≤ k ≤ 10`;
`k = 2, 3, 5, 7, 8` are impossible mod 5, `k = 6` mod 3, and `k = 4, 9, 10` descend to `k = 1`. -/

theorem a287164h2_root {p d : ℕ} [Fact p.Prime] (h : IsSquare (-(d : ZMod p))) :
    ∃ r : ℕ, p ∣ r ^ 2 + d := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hc]
  ring

theorem a287164h2_sq_mod_three (a : ℕ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have h := Nat.mod_lt a (show 3 > 0 by norm_num)
  have e : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := Nat.pow_mod a 2 3
  rw [e]
  interval_cases (a % 3) <;> simp

theorem a287164h2_sq_mod_five (a : ℕ) : a ^ 2 % 5 = 0 ∨ a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4 := by
  have h := Nat.mod_lt a (show 5 > 0 by norm_num)
  have e : a ^ 2 % 5 = (a % 5) ^ 2 % 5 := Nat.pow_mod a 2 5
  rw [e]
  interval_cases (a % 5) <;> simp

/-- `-10` is a square mod `p`. -/
theorem a287164h2_neg_ten {p : ℕ} [Fact p.Prime]
    (h40 : p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) :
    IsSquare (-((10 : ℕ) : ZMod p)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
  have hsq5 : IsSquare ((p : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    have h5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
    rcases h5 with h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨2, by push_cast; norm_num⟩
  obtain ⟨b, hb⟩ : IsSquare ((5 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2).1 hsq5
  exact ⟨a * b, by rw [mul_mul_mul_comm, ← ha, ← hb]; push_cast; ring⟩

theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 := by
  intro p hp h40
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := a287164h2_root (a287164h2_neg_ten h40)
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 10 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk11 : k < 11 := by
    have : p * k < p * 11 := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have p5 : Nat.Prime 5 := by norm_num
  have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
  have hodd : p % 2 = 1 := by omega
  clear h40 hxy hx hy hr this
  have x3 := a287164h2_sq_mod_three x
  have y3 := a287164h2_sq_mod_three y
  have x5 := a287164h2_sq_mod_five x
  have x8 := OMA.R_oeis_a287164_R1.sq_mod_eight x
  have y8 := OMA.R_oeis_a287164_R1.sq_mod_eight y
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · -- k = 2
    exfalso
    clear x3 y3 x5 x8 y8
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx2
    have h1 : 2 * x' ^ 2 + 5 * y ^ 2 = p := by nlinarith
    have := a287164h2_sq_mod_five x'
    clear hk
    omega
  · clear x3 y3 x8 y8
    omega
  · -- k = 4
    clear x3 y3 x5
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx2
    obtain ⟨y', rfl⟩ := hy2
    exact ⟨x', y', by nlinarith⟩
  · -- k = 5
    exfalso
    clear x3 y3 x5 x8 y8
    have hx5 : 5 ∣ x := p5.dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx5
    have h1 : 5 * x' ^ 2 + 2 * y ^ 2 = p := by nlinarith
    have := a287164h2_sq_mod_five y
    clear hk
    omega
  · -- k = 6
    exfalso
    clear x5 x8 y8
    have hx3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    have hy3 : 3 ∣ y := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ y ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx3
    obtain ⟨y', rfl⟩ := hy3
    have h1 : 3 * x' ^ 2 + 30 * y' ^ 2 = 2 * p := by nlinarith
    have h3 : p = 3 := OMA.R_oeis_a287164_R1.eq_of_prime_mul hp (m := p / 3) (by norm_num)
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega)))
    omega
  · clear x3 y3 x8 y8
    omega
  · clear x3 y3 x8 y8
    omega
  · -- k = 9
    clear x5 x8 y8
    have hx3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    have hy3 : 3 ∣ y := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ y ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx3
    obtain ⟨y', rfl⟩ := hy3
    exact ⟨x', y', by nlinarith⟩
  · -- k = 10
    clear x3 y3 x5 x8 y8
    have hx5 : 5 ∣ x := p5.dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx5
    have h1 : 5 * x' ^ 2 + 2 * y ^ 2 = 2 * p := by nlinarith
    have hx2 : 2 ∣ x' := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x' ^ 2 by omega)
    obtain ⟨x'', rfl⟩ := hx2
    exact ⟨y, x'', by nlinarith⟩
