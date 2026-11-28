import OMAStatements.S_oeis_a195556

/-! Credit: @unserus

The continued fraction of (1 + sqrt 10)/3 is periodic: its complete quotients cycle through
(1+sqrt 10)/3, (2+sqrt 10)/2, (2+sqrt 10)/3 with partial quotients 1, 2, 1. Hence
conv r (n+3) = L (conv r n) with L(u,v) = (4u+3v, 3u+2v). L negates 3u^2-2uv-3v^2 and preserves
residues, which fixes the gcd (2 if n = 1 mod 3, else 1); a(n) is then a quadratic form of the
orbit of L, which satisfies the stated recurrence, and the g.f. follows coefficientwise. -/

namespace OMAA195556Helpers
open OMA.S_oeis_a195556 PowerSeries

noncomputable def r0 : ℝ := (1 + Real.sqrt 10) / 3
noncomputable def r1 : ℝ := (2 + Real.sqrt 10) / 2
noncomputable def r2 : ℝ := (2 + Real.sqrt 10) / 3

theorem s10 : 3 < Real.sqrt 10 ∧ Real.sqrt 10 < 4 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

theorem sq10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)

theorem f0 : ⌊r0⌋₊ = 1 := by
  obtain ⟨h1, h2⟩ := s10
  rw [Nat.floor_eq_iff (by unfold r0; positivity)]; unfold r0; push_cast
  constructor <;> linarith

theorem f1 : ⌊r1⌋₊ = 2 := by
  obtain ⟨h1, h2⟩ := s10
  rw [Nat.floor_eq_iff (by unfold r1; positivity)]; unfold r1; push_cast
  constructor <;> linarith

theorem f2 : ⌊r2⌋₊ = 1 := by
  obtain ⟨h1, h2⟩ := s10
  rw [Nat.floor_eq_iff (by unfold r2; positivity)]; unfold r2; push_cast
  constructor <;> linarith

theorem i0 : (r0 - 1)⁻¹ = r1 :=
  inv_eq_of_mul_eq_one_right (by unfold r0 r1; linear_combination (1 / 6 : ℝ) * sq10)

theorem i1 : (r1 - 2)⁻¹ = r2 :=
  inv_eq_of_mul_eq_one_right (by unfold r1 r2; linear_combination (1 / 6 : ℝ) * sq10)

theorem i2 : (r2 - 1)⁻¹ = r0 :=
  inv_eq_of_mul_eq_one_right (by unfold r2 r0; linear_combination (1 / 9 : ℝ) * sq10)

theorem c0 (n : ℕ) : conv r0 (n + 1) = ((conv r1 n).1 + (conv r1 n).2, (conv r1 n).1) := by
  rw [conv, f0]; simp only [Nat.cast_one, i0, one_mul]

theorem c1 (n : ℕ) : conv r1 (n + 1) = (2 * (conv r2 n).1 + (conv r2 n).2, (conv r2 n).1) := by
  rw [conv, f1]; simp only [Nat.cast_ofNat, i1]

theorem c2 (n : ℕ) : conv r2 (n + 1) = ((conv r0 n).1 + (conv r0 n).2, (conv r0 n).1) := by
  rw [conv, f2]; simp only [Nat.cast_one, i2, one_mul]

def L (s : ℕ × ℕ) : ℕ × ℕ := (4 * s.1 + 3 * s.2, 3 * s.1 + 2 * s.2)

theorem c3 (n : ℕ) : conv r0 (n + 3) = L (conv r0 n) := by
  rw [show n + 3 = (n + 2) + 1 by ring, c0, show n + 2 = (n + 1) + 1 by ring, c1, c2]
  simp only [L, Prod.mk.injEq]
  constructor <;> ring

def t : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (3, 2)
  | n + 3 => L (t n)

theorem st : ∀ n, conv r0 n = t n
  | 0 => rfl
  | 1 => by rw [c0]; rfl
  | 2 => by rw [c0, c1]; rfl
  | n + 3 => by rw [c3, st n]; rfl

def Iz (s : ℕ × ℕ) : ℤ := 3 * (s.1 : ℤ) ^ 2 - 2 * (s.1 : ℤ) * s.2 - 3 * (s.2 : ℤ) ^ 2

theorem IL (s : ℕ × ℕ) : Iz (L s) = - Iz s := by
  simp only [Iz, L]; push_cast; ring

def Inv (n : ℕ) : Prop :=
  (t n).2 ≤ (t n).1 ∧
  (n % 3 = 0 → (t n).1 % 3 = 1 ∧ (t n).2 % 3 = 0 ∧ Iz (t n) ^ 2 = 9) ∧
  (n % 3 = 1 → (t n).1 % 2 = 1 ∧ (t n).2 % 2 = 1 ∧ Iz (t n) ^ 2 = 4) ∧
  (n % 3 = 2 → (t n).1 % 3 = 0 ∧ (t n).2 % 3 ≠ 0 ∧ Iz (t n) ^ 2 = 9)

theorem inv : ∀ n, Inv n
  | 0 => by unfold Inv; simp [t, Iz]
  | 1 => by unfold Inv; simp [t, Iz]
  | 2 => by unfold Inv; norm_num [t, Iz]
  | n + 3 => by
    have h := inv n
    unfold Inv at h ⊢
    obtain ⟨h0, ha, hb, hc⟩ := h
    have ht : t (n + 3) = L (t n) := rfl
    rw [ht, IL, neg_sq]
    simp only [L]
    refine ⟨by omega, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨x, y, z⟩ := ha (by omega); exact ⟨by omega, by omega, z⟩
    · obtain ⟨x, y, z⟩ := hb (by omega); exact ⟨by omega, by omega, z⟩
    · obtain ⟨x, y, z⟩ := hc (by omega); exact ⟨by omega, by omega, z⟩

theorem cop_of (A B : ℤ) (h3 : ¬ (3 : ℤ) ∣ B) (hI : (3 * B - A) ^ 2 = 9) : IsCoprime A B := by
  have hc : IsCoprime (3 : ℤ) B := (Int.prime_three.irreducible.coprime_iff_not_dvd).mpr h3
  obtain ⟨x, y, hxy⟩ := hc
  have hfac : (3 * B - A - 3) * (3 * B - A + 3) = 0 := by linear_combination hI
  rcases mul_eq_zero.mp hfac with he | he
  · exact ⟨-x, 3 * x + y, by linear_combination hxy + x * he⟩
  · exact ⟨x, -3 * x + y, by linear_combination hxy - x * he⟩

theorem gcd1 (u v : ℕ) (hvu : v ≤ u) (h3 : ¬ (3 : ℤ) ∣ ((u ^ 2 - v ^ 2 : ℕ) : ℤ))
    (hI : Iz (u, v) ^ 2 = 9) : Nat.gcd (2 * (u * v)) (u ^ 2 - v ^ 2) = 1 := by
  have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu 2
  have hB : ((u ^ 2 - v ^ 2 : ℕ) : ℤ) = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by push_cast [hle]; ring
  have hc := cop_of ((2 * (u * v) : ℕ) : ℤ) ((u ^ 2 - v ^ 2 : ℕ) : ℤ) h3
    (by rw [hB]; simp only [Iz] at hI; push_cast; linear_combination hI)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hc
  exact hc

theorem gcd2 (u v : ℕ) (hvu : v ≤ u) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hI : Iz (u, v) ^ 2 = 4) : 2 * (u * v) / Nat.gcd (2 * (u * v)) (u ^ 2 - v ^ 2) = u * v := by
  have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu 2
  have he : Even (u ^ 2 - v ^ 2) :=
    Nat.Odd.sub_odd ((Nat.odd_iff.mpr hu).pow) ((Nat.odd_iff.mpr hv).pow)
  obtain ⟨B, hBB⟩ := he
  have hB : (B : ℤ) * 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
    have : ((u ^ 2 - v ^ 2 : ℕ) : ℤ) = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by push_cast [hle]; ring
    rw [← this, hBB]; push_cast; ring
  have hc : IsCoprime ((u * v : ℕ) : ℤ) (B : ℤ) := by
    simp only [Iz] at hI
    have h4 : 4 * ((3 * (B : ℤ) - u * v) ^ 2 - 1) = 0 := by
      linear_combination hI + 3 * (3 * (u : ℤ) ^ 2 - 2 * u * v - 3 * (v : ℤ) ^ 2 + 6 * B - 2 * u * v) * hB
    have h1 : (3 * (B : ℤ) - u * v - 1) * (3 * (B : ℤ) - u * v + 1) = 0 := by
      have := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      linear_combination this
    push_cast
    rcases mul_eq_zero.mp h1 with he | he
    · exact ⟨-1, 3, by linear_combination he⟩
    · exact ⟨1, -3, by linear_combination -he⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hc
  rw [hBB, ← two_mul, Nat.gcd_mul_left, hc, mul_one, Nat.mul_div_cancel_left _ (by norm_num)]

def g (n : ℕ) : ℤ := if n % 3 = 1 then 1 else 2

theorem aval (n : ℕ) (hn : 1 ≤ n) : a n = g n * (t n).1 * (t n).2 := by
  simp only [a, if_neg (show n ≠ 0 by omega)]
  rw [show (1 + Real.sqrt 10) / 3 = r0 from rfl, st]
  obtain ⟨h0, ha, hb, hc⟩ := inv n
  generalize t n = s at *
  obtain ⟨u, v⟩ := s
  simp only at h0 ha hb hc ⊢
  have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left h0 2
  have hB : ((u ^ 2 - v ^ 2 : ℕ) : ℤ) = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by push_cast [hle]; ring
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm | hm | hm
  · obtain ⟨x, y, z⟩ := ha hm
    have h3 : ¬ (3 : ℤ) ∣ ((u ^ 2 - v ^ 2 : ℕ) : ℤ) := by
      intro hd
      have hv3 : (3 : ℤ) ∣ (v : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero y
      have hu2 : (3 : ℤ) ∣ (u : ℤ) ^ 2 := by
        rw [hB] at hd; have := dvd_add hd (dvd_pow hv3 (by norm_num : 2 ≠ 0)); simpa using this
      have hu3 : (3 : ℤ) ∣ (u : ℤ) := Int.prime_three.dvd_of_dvd_pow hu2
      have : 3 ∣ u := by exact_mod_cast hu3
      omega
    rw [gcd1 u v h0 h3 z, Nat.div_one, g, if_neg (by omega)]; push_cast; ring
  · obtain ⟨x, y, z⟩ := hb hm
    rw [gcd2 u v h0 x y z, g, if_pos hm]; push_cast; ring
  · obtain ⟨x, y, z⟩ := hc hm
    have h3 : ¬ (3 : ℤ) ∣ ((u ^ 2 - v ^ 2 : ℕ) : ℤ) := by
      intro hd
      have hu3 : (3 : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero x
      have hv2 : (3 : ℤ) ∣ (v : ℤ) ^ 2 := by
        rw [hB] at hd
        have := dvd_sub (dvd_pow hu3 (by norm_num : 2 ≠ 0)) hd; simpa using this
      have hv3 : (3 : ℤ) ∣ (v : ℤ) := Int.prime_three.dvd_of_dvd_pow hv2
      have : 3 ∣ v := by exact_mod_cast hv3
      omega
    rw [gcd1 u v h0 h3 z, Nat.div_one, g, if_neg (by omega)]; push_cast; ring

theorem rec (m : ℕ) (hm : 1 ≤ m) : a (m + 9) = 37 * a (m + 6) + 37 * a (m + 3) - a m := by
  rw [aval _ (by omega), aval _ (by omega), aval _ (by omega), aval _ hm]
  have g3 : ∀ k, g (k + 3) = g k := by intro k; simp only [g, show (k + 3) % 3 = k % 3 by omega]
  rw [show m + 9 = (m + 6) + 3 by ring, g3, show m + 6 = (m + 3) + 3 by ring, g3, g3]
  have t3 : ∀ k, t (k + 3) = L (t k) := fun k => rfl
  rw [t3, t3, t3]
  simp only [L]
  push_cast
  ring

theorem small : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 12 ∧ a 3 = 24 ∧ a 4 = 35 ∧ a 5 = 468 ∧ a 6 = 900 ∧
    a 7 = 1333 ∧ a 8 = 17760 ∧ a 9 = 34188 := by
  refine ⟨by simp [a], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [aval _ (by norm_num)] <;> norm_num [g, t, L]

end OMAA195556Helpers

open OMAA195556Helpers OMA.S_oeis_a195556 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195556.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [show m + 9 - 3 = m + 6 by omega, show m + 9 - 6 = m + 3 by omega,
      show m + 9 - 9 = m by omega]
    exact rec m (by omega)
  · dsimp only
    have hL : ((X ^ 9 - 37 * X ^ 6 - 37 * X ^ 3 + 1) * mk a : ℤ⟦X⟧) =
        X ^ 9 * mk a - C (37 : ℤ) * (X ^ 6 * mk a) - C (37 : ℤ) * (X ^ 3 * mk a) + mk a := by
      simp only [map_ofNat]; ring
    have hR : (X * (X ^ 6 + 12 * X ^ 5 + 24 * X ^ 4 - 2 * X ^ 3 + 24 * X ^ 2 + 12 * X + 1) : ℤ⟦X⟧) =
        X ^ 7 + C (12 : ℤ) * X ^ 6 + C (24 : ℤ) * X ^ 5 - C (2 : ℤ) * X ^ 4 + C (24 : ℤ) * X ^ 3
          + C (12 : ℤ) * X ^ 2 + X ^ 1 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases Nat.lt_or_ge k 10 with hk | hk
    · obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := small
      interval_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
      rw [if_pos (by omega : 9 ≤ m + 10), if_pos (by omega : 6 ≤ m + 10),
        if_pos (by omega : 3 ≤ m + 10),
        if_neg (by omega : ¬ m + 10 = 7), if_neg (by omega : ¬ m + 10 = 6),
        if_neg (by omega : ¬ m + 10 = 5), if_neg (by omega : ¬ m + 10 = 4),
        if_neg (by omega : ¬ m + 10 = 3), if_neg (by omega : ¬ m + 10 = 2),
        if_neg (by omega : ¬ m + 10 = 1),
        show m + 10 - 9 = m + 1 by omega, show m + 10 - 6 = m + 1 + 3 by omega,
        show m + 10 - 3 = m + 1 + 6 by omega, show m + 10 = m + 1 + 9 by omega]
      have h := rec (m + 1) (by omega)
      generalize a (m + 1 + 9) = x9 at *
      generalize a (m + 1 + 6) = x6 at *
      generalize a (m + 1 + 3) = x3 at *
      generalize a (m + 1) = x0 at *
      linear_combination h
