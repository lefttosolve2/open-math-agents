import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-! A prime `p ≡ 5, 11 (mod 24)` is `2 x^2 + 3 y^2`. `-6` is a square mod `p` (quadratic
reciprocity), Thue's lemma gives `x^2 + 6 y^2 = k p` with `1 ≤ k ≤ 6`; `k = 1, 4, 6` are
impossible mod 3 and `k = 2, 3, 5` descend to `2 a^2 + 3 b^2 = p`. -/

theorem a287164h3_root {p d : ℕ} [Fact p.Prime] (h : IsSquare (-(d : ZMod p))) :
    ∃ r : ℕ, p ∣ r ^ 2 + d := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hc]
  ring

theorem a287164h3_sq_mod_three (a : ℕ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have h := Nat.mod_lt a (show 3 > 0 by norm_num)
  have e : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := Nat.pow_mod a 2 3
  rw [e]
  interval_cases (a % 3) <;> simp

theorem a287164h3_not_sq (c : ZMod 3) : ¬ (2 : ZMod 3) = c * c := by
  revert c; decide

/-- `-6` is a square mod `p`. -/
theorem a287164h3_neg_six {p : ℕ} [Fact p.Prime] (h24 : p % 24 = 5 ∨ p % 24 = 11) :
    IsSquare (-((6 : ℕ) : ZMod p)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hn3 : ¬ IsSquare ((p : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
    rintro ⟨c, hc⟩
    exact a287164h3_not_sq c (by simpa using hc)
  rcases h24 with h | h
  · -- `-1` is a square, `2` and `3` are not
    obtain ⟨a, ha⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
    have h2n : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp2]; omega
    have h3n : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega)
        (by norm_num)]
      exact hn3
    have l2 : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h2n)
    have l3 : legendreSym p 3 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h3n)
    have l6 : legendreSym p 6 = 1 := by
      have := legendreSym.mul p 2 3
      rw [l2, l3] at this
      norm_num at this
      exact this
    have h6 : IsSquare (((6 : ℤ) : ZMod p)) := by
      by_contra hc
      have := (legendreSym.eq_neg_one_iff p (a := 6)).2 hc
      omega
    obtain ⟨b, hb⟩ := h6
    exact ⟨a * b, by rw [mul_mul_mul_comm, ← ha, ← hb]; push_cast; ring⟩
  · -- `-2` and `3` are squares
    obtain ⟨a, ha⟩ : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
    obtain ⟨b, hb⟩ : IsSquare ((3 : ℕ) : ZMod p) := by
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega)
        (by norm_num) (by rintro rfl; omega)]
      exact hn3
    exact ⟨a * b, by rw [mul_mul_mul_comm, ← ha, ← hb]; push_cast; ring⟩

/-- The descent for `k = 5`, using `5 = 2 + 3`. -/
theorem a287164h3_k5 {p x y : ℕ} (h : x ^ 2 + 6 * y ^ 2 = p * 5) :
    ∃ a b : ℕ, 2 * a ^ 2 + 3 * b ^ 2 = p := by
  have hz : (x : ℤ) ^ 2 + 6 * (y : ℤ) ^ 2 = p * 5 := by exact_mod_cast h
  have h5 : (5 : ℤ) ∣ ((x : ℤ) - 2 * y) * (x + 2 * y) :=
    ⟨p - 2 * (y : ℤ) ^ 2, by linear_combination hz⟩
  have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rcases p5.dvd_or_dvd h5 with ⟨B, hB⟩ | ⟨B, hB⟩
  · have hx : (x : ℤ) = 5 * B + 2 * y := by linarith
    have key : (2 * (B + y) ^ 2 + 3 * B ^ 2 : ℤ) = p := by
      rw [hx] at hz; nlinarith
    have e : ((2 * (B + y).natAbs ^ 2 + 3 * B.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast
      rw [sq_abs, sq_abs]
      exact key
    exact ⟨(B + y).natAbs, B.natAbs, Int.natCast_inj.1 e⟩
  · have hx : (x : ℤ) = 5 * B - 2 * y := by linarith
    have key : (2 * (B - y) ^ 2 + 3 * B ^ 2 : ℤ) = p := by
      rw [hx] at hz; nlinarith
    have e : ((2 * (B - y).natAbs ^ 2 + 3 * B.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast
      rw [sq_abs, sq_abs]
      exact key
    exact ⟨(B - y).natAbs, B.natAbs, Int.natCast_inj.1 e⟩

theorem OMA.solution : OMA.R_oeis_a287164_R1.H3 := by
  intro p hp h24
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := a287164h3_root (a287164h3_neg_six h24)
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 6 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk7 : k < 7 := by
    have : p * k < p * 7 := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have sx := a287164h3_sq_mod_three x
  have sy := a287164h3_sq_mod_three y
  interval_cases k
  · omega
  · omega
  · have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx2
    exact ⟨x', y, by nlinarith⟩
  · have hx3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx3
    exact ⟨y, x', by nlinarith⟩
  · omega
  · exact a287164h3_k5 hk
  · exfalso
    have hx3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx3
    have h1 : 3 * x' ^ 2 + 2 * y ^ 2 = 2 * p := by nlinarith
    omega
