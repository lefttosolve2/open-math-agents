import OMAStatements.S_arxiv_2610_06521
import Mathlib

/-!
Proof for arxiv-2610.06521. (1) Explicit Bezout identities `A F + B H = R x^D` and `R' y^D`
(coefficients found by linear algebra) give `gcd ∣ R R'`, which divides `2^21 7^7` resp. `7^7`;
`F ≡ x^3 (mod y)`. (2), (3) Finite checks of the forms modulo 7, 49, 16 and 2 for pairs that are
not both divisible by the prime; `padicValInt` is then read off from divisibility.
(4) A polynomial identity.
-/

namespace OMA.P_arxiv_2610_06521

open OMA.S_arxiv_2610_06521

theorem nsx (x y : ℤ) :
    ((-3444) * x ^ 6 + 18032 * x ^ 5 * y - 47432 * x ^ 4 * y ^ 2 + 110936 * x ^ 3 * y ^ 3
      - 163268 * x ^ 2 * y ^ 4 - 96040 * x * y ^ 5) * Fns x y +
    (185 * x ^ 2 - 294 * x * y - 245 * y ^ 2) * Hns x y = 256 * x ^ 9 := by
  unfold Fns Hns; ring

theorem nsy (x y : ℤ) :
    (60 * x ^ 6 - 728 * x ^ 5 * y + 3584 * x ^ 4 * y ^ 2 - 10416 * x ^ 3 * y ^ 3
      + 23716 * x ^ 2 * y ^ 4 - 37240 * x * y ^ 5 + 12544 * y ^ 6) * Fns x y +
    ((-3) * x ^ 2 + 28 * x * y - 63 * y ^ 2) * Hns x y = 87808 * y ^ 9 := by
  unfold Fns Hns; ring

theorem spx (x y : ℤ) :
    (298010 * x ^ 9 - 3289747 * x ^ 8 * y + 13398076 * x ^ 7 * y ^ 2 - 24029641 * x ^ 6 * y ^ 3
      + 14673357 * x ^ 5 * y ^ 4 + 4275440 * x ^ 4 * y ^ 5 - 14741952 * x ^ 3 * y ^ 6
      + 30822400 * x ^ 2 * y ^ 7 - 5849088 * x * y ^ 8) * (y * Fsp x y) +
    (343 * x ^ 3 - 293208 * x ^ 2 * y + 350464 * x * y ^ 2 + 104448 * y ^ 3) * (x * Hsp x y) =
      343 * x ^ 13 := by
  unfold Fsp Hsp; ring

theorem spy (x y : ℤ) :
    (x ^ 9 - 15 * x ^ 8 * y + 92 * x ^ 7 * y ^ 2 - 295 * x ^ 6 * y ^ 3 + 505 * x ^ 5 * y ^ 4
      - 393 * x ^ 4 * y ^ 5 - 13 * x ^ 3 * y ^ 6 + 315 * x ^ 2 * y ^ 7 - 581 * x * y ^ 8
      + 343 * y ^ 9) * (y * Fsp x y) +
    ((-1) * x ^ 2 * y + 5 * x * y ^ 2 - 8 * y ^ 3) * (x * Hsp x y) = 343 * y ^ 13 := by
  unfold Fsp Hsp; ring

/-- From two Bezout identities and coprimality. -/
theorem gcd_dvd_of (x y F H A B A' B' : ℤ) (R R' : ℕ) (k : ℕ) (hc : IsCoprime x y)
    (h1 : A * F + B * H = (R : ℤ) * x ^ k) (h2 : A' * F + B' * H = (R' : ℤ) * y ^ k) :
    Int.gcd F H ∣ R * R' := by
  have hF : ((Int.gcd F H : ℕ) : ℤ) ∣ F := Int.gcd_dvd_left F H
  have hH : ((Int.gcd F H : ℕ) : ℤ) ∣ H := Int.gcd_dvd_right F H
  have d1 : ((Int.gcd F H : ℕ) : ℤ) ∣ (R : ℤ) * x ^ k := h1 ▸ dvd_add (dvd_mul_of_dvd_right hF _)
    (dvd_mul_of_dvd_right hH _)
  have d2 : ((Int.gcd F H : ℕ) : ℤ) ∣ (R' : ℤ) * y ^ k := h2 ▸ dvd_add (dvd_mul_of_dvd_right hF _)
    (dvd_mul_of_dvd_right hH _)
  obtain ⟨u, v, huv⟩ := (hc.pow (m := k) (n := k))
  have : ((R * R' : ℕ) : ℤ) = (u * R') * ((R : ℤ) * x ^ k) + (v * R) * ((R' : ℤ) * y ^ k) := by
    push_cast
    linear_combination (-(R : ℤ) * R') * huv
  have h3 : ((Int.gcd F H : ℕ) : ℤ) ∣ ((R * R' : ℕ) : ℤ) := by
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  exact Int.natCast_dvd_natCast.1 h3

theorem mod49ns : ∀ a b : ZMod 49, a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3 = 0 →
    7 * a = 0 ∧ 7 * b = 0 := by decide

theorem mod49sp : ∀ a b : ZMod 49, a ^ 3 - 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 = 0 →
    7 * a = 0 ∧ 7 * b = 0 := by decide

theorem mod16ns : ∀ a b : ZMod 16, ¬ (8 * a = 0 ∧ 8 * b = 0) →
    ((8 * a ≠ 0 ∧ 8 * b ≠ 0) → a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3 = 8) ∧
    (¬ (8 * a ≠ 0 ∧ 8 * b ≠ 0) →
      8 * (a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3) ≠ 0) := by decide

theorem mod2sp : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) →
    a ^ 3 - 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 ≠ 0 := by decide

theorem mod7ns : ∀ a b : ZMod 7, a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3 = 0 ↔ a = 0 := by
  decide

theorem mod7sp : ∀ a b : ZMod 7, a ^ 3 - 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 = 0 ↔ a + b = 0 := by
  decide

theorem castZ (n : ℕ) (z : ℤ) : (z : ZMod n) = 0 ↔ (n : ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z n

end OMA.P_arxiv_2610_06521

open OMA.S_arxiv_2610_06521 OMA.P_arxiv_2610_06521 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨fun x y hg => ?_, fun x y => by unfold Fns Fsp; ring⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hp : ∀ p : ℤ, 1 < p → p ∣ x → p ∣ y → False := by
    intro p hp1 h1 h2
    obtain ⟨u, v, huv⟩ := hc
    have h3 : p ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v)
    have := Int.le_of_dvd one_pos h3
    omega
  have cast : ∀ n : ℕ, ((Fns x y : ℤ) : ZMod n) =
      (x : ZMod n) ^ 3 - 7 * (x : ZMod n) ^ 2 * (y : ZMod n) + 7 * (x : ZMod n) * (y : ZMod n) ^ 2
        + 7 * (y : ZMod n) ^ 3 := by
    intro n; simp [Fns]
  have cast' : ∀ n : ℕ, ((Fsp x y : ℤ) : ZMod n) =
      (x : ZMod n) ^ 3 - 4 * (x : ZMod n) ^ 2 * (y : ZMod n) + 3 * (x : ZMod n) * (y : ZMod n) ^ 2
        + (y : ZMod n) ^ 3 := by
    intro n; simp [Fsp]
  -- multiples in ZMod
  have m49 : ∀ z : ℤ, 7 * (z : ZMod 49) = 0 → (7 : ℤ) ∣ z := by
    intro z hz
    have : ((7 * z : ℤ) : ZMod 49) = 0 := by push_cast; exact hz
    rw [castZ] at this
    push_cast at this
    omega
  have m16 : ∀ z : ℤ, 8 * (z : ZMod 16) = 0 ↔ (2 : ℤ) ∣ z := by
    intro z
    have : ((8 * z : ℤ) : ZMod 16) = 8 * (z : ZMod 16) := by push_cast; ring
    rw [← this, castZ]
    push_cast
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Nat.dvd_trans (gcd_dvd_of x y _ _ _ _ _ _ 256 87808 9 hc (nsx x y) (nsy x y))
      (by norm_num)
  · rw [Int.gcd_comm]
    exact Nat.dvd_trans (gcd_dvd_of x y _ _ _ _ _ _ 343 343 13 hc (spx x y) (spy x y))
      (by norm_num)
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    have : Fns x y = x ^ 3 + y * (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) := by unfold Fns; ring
    rw [this, IsCoprime.add_mul_left_right_iff]
    exact (hc.symm.pow_right (n := 3))
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    have : Fsp x y = x ^ 3 + y * (-4 * x ^ 2 + 3 * x * y + y ^ 2) := by unfold Fsp; ring
    rw [this, IsCoprime.add_mul_left_right_iff]
    exact (hc.symm.pow_right (n := 3))
  · by_contra hv
    push Not at hv
    have h49 : ((7 : ℤ) ^ 2) ∣ Fns x y := (padicValInt_dvd_iff 2 (Fns x y)).2 (Or.inr hv)
    have : ((Fns x y : ℤ) : ZMod 49) = 0 := by rw [castZ]; norm_num at h49 ⊢; exact h49
    rw [cast] at this
    obtain ⟨h1, h2⟩ := mod49ns _ _ this
    exact hp 7 (by norm_num) (m49 x h1) (m49 y h2)
  · by_contra hv
    push Not at hv
    have h49 : ((7 : ℤ) ^ 2) ∣ Fsp x y := (padicValInt_dvd_iff 2 (Fsp x y)).2 (Or.inr hv)
    have : ((Fsp x y : ℤ) : ZMod 49) = 0 := by rw [castZ]; norm_num at h49 ⊢; exact h49
    rw [cast'] at this
    obtain ⟨h1, h2⟩ := mod49sp _ _ this
    exact hp 7 (by norm_num) (m49 x h1) (m49 y h2)
  · have := mod7ns (x : ZMod 7) (y : ZMod 7)
    rw [← cast 7, castZ, castZ] at this
    simpa using this
  · have := mod7sp (x : ZMod 7) (y : ZMod 7)
    rw [← cast' 7, ← Int.cast_add, castZ, castZ] at this
    simpa using this
  · have hnb : ¬ (8 * (x : ZMod 16) = 0 ∧ 8 * (y : ZMod 16) = 0) := by
      rintro ⟨h1, h2⟩
      exact hp 2 (by norm_num) ((m16 x).1 h1) ((m16 y).1 h2)
    obtain ⟨hA, hB⟩ := mod16ns _ _ hnb
    by_cases hboth : 8 * (x : ZMod 16) ≠ 0 ∧ 8 * (y : ZMod 16) ≠ 0
    · right
      have h8 := hA hboth
      rw [← cast 16] at h8
      have hd8 : (16 : ℤ) ∣ Fns x y - 8 := by
        have := (castZ 16 (Fns x y - 8)).1 (by push_cast; rw [h8]; ring)
        exact_mod_cast this
      have e1 : ((2 : ℤ) ^ 3) ∣ Fns x y := by
        have : Fns x y = (Fns x y - 8) + 8 := by ring
        rw [this]; exact dvd_add (dvd_trans (by norm_num) hd8) (by norm_num)
      have e2 : ¬ ((2 : ℤ) ^ 4) ∣ Fns x y := by
        intro h; norm_num at h; omega
      have f1 := (padicValInt_dvd_iff (p := 2) 3 (Fns x y)).1 (by exact_mod_cast e1)
      have f2 : ¬ (Fns x y = 0 ∨ 4 ≤ padicValInt 2 (Fns x y)) :=
        fun h => e2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) 4 (Fns x y)).2 h)
      omega
    · left
      have h1 := hB hboth
      rw [← cast 16] at h1
      apply padicValInt.eq_zero_of_not_dvd
      intro h2
      apply h1
      obtain ⟨k, hk⟩ := h2
      rw [hk]
      push_cast
      have : (8 : ZMod 16) * 2 = 0 := by decide
      rw [← mul_assoc, this, zero_mul]
  · have hnb : ¬ (8 * (x : ZMod 16) = 0 ∧ 8 * (y : ZMod 16) = 0) := by
      rintro ⟨h1, h2⟩
      exact hp 2 (by norm_num) ((m16 x).1 h1) ((m16 y).1 h2)
    obtain ⟨hA, hB⟩ := mod16ns _ _ hnb
    have hox : Odd x ↔ 8 * (x : ZMod 16) ≠ 0 := by
      rw [Ne, m16, ← Int.not_even_iff_odd, even_iff_two_dvd]
    have hoy : Odd y ↔ 8 * (y : ZMod 16) ≠ 0 := by
      rw [Ne, m16, ← Int.not_even_iff_odd, even_iff_two_dvd]
    rw [hox, hoy]
    constructor
    · intro h3
      by_contra hboth
      have h1 := hB hboth
      rw [← cast 16] at h1
      apply h1
      have : (2 : ℤ) ∣ Fns x y := by
        have := (padicValInt_dvd_iff (p := 2) 1 (Fns x y)).2 (Or.inr (by omega))
        simpa using this
      obtain ⟨k, hk⟩ := this
      rw [hk]
      push_cast
      have : (8 : ZMod 16) * 2 = 0 := by decide
      rw [← mul_assoc, this, zero_mul]
    · intro hboth
      have h8 := hA hboth
      rw [← cast 16] at h8
      have hd8 : (16 : ℤ) ∣ Fns x y - 8 := by
        have := (castZ 16 (Fns x y - 8)).1 (by push_cast; rw [h8]; ring)
        exact_mod_cast this
      have e1 : ((2 : ℤ) ^ 3) ∣ Fns x y := by
        have : Fns x y = (Fns x y - 8) + 8 := by ring
        rw [this]; exact dvd_add (dvd_trans (by norm_num) hd8) (by norm_num)
      have e2 : ¬ ((2 : ℤ) ^ 4) ∣ Fns x y := by
        intro h; norm_num at h; omega
      have f1 := (padicValInt_dvd_iff (p := 2) 3 (Fns x y)).1 (by exact_mod_cast e1)
      have f2 : ¬ (Fns x y = 0 ∨ 4 ≤ padicValInt 2 (Fns x y)) :=
        fun h => e2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) 4 (Fns x y)).2 h)
      omega
  · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have : ((Fsp x y : ℤ) : ZMod 2) = 0 := (castZ 2 _).2 (by exact_mod_cast h2)
    rw [cast'] at this
    apply mod2sp _ _ _ this
    rintro ⟨h1, h3⟩
    exact hp 2 (by norm_num) ((castZ 2 x).1 h1) ((castZ 2 y).1 h3)
