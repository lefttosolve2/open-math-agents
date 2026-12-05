import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-! Euler: a prime `p ≡ 1, 9 (mod 20)` is `x^2 + 5 y^2`. `-5` is a square mod `p` (quadratic
reciprocity), Thue's lemma gives `x^2 + 5 y^2 = k p` with `1 ≤ k ≤ 5`, and each `k` is either
impossible mod 8 or descends to `k = 1`. -/

theorem a287164h1_root {p d : ℕ} [Fact p.Prime] (h : IsSquare (-(d : ZMod p))) :
    ∃ r : ℕ, p ∣ r ^ 2 + d := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hc]
  ring

theorem OMA.solution : OMA.R_oeis_a287164_R1.H1 := by
  intro p hp h20
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hsq5 : IsSquare ((p : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    have h5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
    rcases h5 with h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨2, by push_cast; norm_num⟩
  obtain ⟨b, hb⟩ : IsSquare ((5 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2).1 hsq5
  have hneg : IsSquare (-((5 : ℕ) : ZMod p)) :=
    ⟨a * b, by rw [mul_mul_mul_comm, ← ha, ← hb]; ring⟩
  obtain ⟨r, hr⟩ := a287164h1_root hneg
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 5 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk6 : k < 6 := by
    have : p * k < p * 6 := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have sx := OMA.R_oeis_a287164_R1.sq_mod_eight x
  have sy := OMA.R_oeis_a287164_R1.sq_mod_eight y
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · omega
  · omega
  · have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx2
    obtain ⟨y', rfl⟩ := hy2
    exact ⟨x', y', by nlinarith⟩
  · have hx5 : 5 ∣ x := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx5
    exact ⟨y, x', by nlinarith⟩
