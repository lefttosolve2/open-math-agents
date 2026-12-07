import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R2.H3.R1.H3.R1.H2.R1.H1: Semistable Frey-Hellegouarch Elliptic Curves and Descent for (3,3,7) and (7,7,3)

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1.H1` completely from scratch with
zero `sorry`.
-/

namespace OMA.Proof_R2_H3_R1_H3_R1_H2_R1_H1

private lemma not_dvd_432 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 432 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 3 := by simpa [show 2 ^ 4 * 3 ^ 3 = 432 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_6912 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 6912 := by
  intro h
  have h1 : l ∣ 2 ^ 8 * 3 ^ 3 := by simpa [show 2 ^ 8 * 3 ^ 3 = 6912 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso; exact hc (Int.natCast_dvd.mp h1)
  · exact h2

private lemma exists_pow_of_mul_nat {p x y z : ℕ} (hp : Odd p) (hcop : x.Coprime y)
    (h : x * y = z ^ p) : ∃ s t : ℕ, x = s ^ p ∧ y = t ^ p := by
  have hZ : (x : ℤ) * (y : ℤ) = (z : ℤ) ^ p := by exact_mod_cast h
  obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop.isCoprime hp hZ
  obtain ⟨t, ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop.isCoprime hp hZ
  refine ⟨s.natAbs, t.natAbs, ?_, ?_⟩
  · have := congrArg Int.natAbs hs; simpa [Int.natAbs_pow] using this
  · have := congrArg Int.natAbs ht; simpa [Int.natAbs_pow] using this

private lemma cubic_sub_cofactor_mod3 {u v l : ℕ} (huv : u.Coprime v) (hl : l.Prime) (hl3 : l ≠ 3)
    (hdvd : l ∣ u ^ 2 + u * v + v ^ 2) : l % 3 = 1 := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hdvdZ : (l : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2 := by exact_mod_cast hdvd
  have hl_not_sub : ¬ (l : ℤ) ∣ (u : ℤ) - v := by
    intro hsub
    have h3uv : (l : ℤ) ∣ 3 * ((u : ℤ) * v) := by
      have hid : 3 * ((u : ℤ) * v) = ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) - ((u : ℤ) - v) ^ 2 := by ring
      rw [hid]; exact dvd_sub hdvdZ (dvd_pow hsub (by norm_num))
    have huvl : (l : ℤ) ∣ (u : ℤ) * v := by
      rcases hlZ.dvd_or_dvd h3uv with h3 | huv'
      · exfalso
        have : l ∣ 3 := Int.natCast_dvd_natCast.mp h3
        have hle := Nat.le_of_dvd (by norm_num) this; have h2 := hl.two_le
        have h23 : ¬ (2 : ℕ) ∣ 3 := by decide
        interval_cases l <;> simp_all
      · exact huv'
    rcases hlZ.dvd_or_dvd huvl with hlu | hlv
    · have hlv : (l : ℤ) ∣ v := by have := dvd_sub hlu hsub; simpa using this
      exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu hlv)
    · have hlu : (l : ℤ) ∣ u := by have := dvd_add hsub hlv; simpa using this
      exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu hlv)
  have hlv : ¬ l ∣ v := by
    intro hlv'
    have hlu2 : l ∣ u ^ 2 := by
      have h1 : l ∣ u * v + v ^ 2 := dvd_add (dvd_mul_of_dvd_right hlv' u) (dvd_pow hlv' (by norm_num))
      exact (Nat.dvd_add_left h1).mp (by simpa [add_assoc] using hdvd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlu2, hlv'⟩) huv
  have hl_diff3 : (l : ℤ) ∣ (u : ℤ) ^ 3 - (v : ℤ) ^ 3 := by
    have hid : (u : ℤ) ^ 3 - (v : ℤ) ^ 3 = ((u : ℤ) - v) * ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) := by ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvdZ _
  have : Fact l.Prime := ⟨hl⟩
  have hv0 : (v : ZMod l) ≠ 0 := fun h => hlv ((ZMod.natCast_eq_zero_iff v l).mp h)
  have hZ : (u : ZMod l) ^ 3 = (v : ZMod l) ^ 3 := by
    have h0 : (((u : ℤ) ^ 3 - (v : ℤ) ^ 3 : ℤ) : ZMod l) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hl_diff3
    push_cast at h0
    exact sub_eq_zero.mp h0
  let r : ZMod l := (u : ZMod l) * (v : ZMod l)⁻¹
  have hr3 : r ^ 3 = 1 := by
    dsimp [r]; rw [mul_pow, inv_pow, hZ, mul_inv_cancel₀ (pow_ne_zero 3 hv0)]
  have hr0 : r ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hr3; exact zero_ne_one hr3
  have hr1 : r ≠ 1 := fun h1 => by
    have hsub0 : (u : ZMod l) - (v : ZMod l) = 0 := by
      have h2 : ((u : ZMod l) * (v : ZMod l)⁻¹) * (v : ZMod l) = 1 * (v : ZMod l) := by rw [← h1]
      rw [inv_mul_cancel_right₀ hv0, one_mul] at h2; linear_combination h2
    exact hl_not_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - v) l).mp (by push_cast; exact hsub0))
  let ur : (ZMod l)ˣ := Units.mk0 r hr0
  have hord : orderOf ur = 3 :=
    ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one (by ext; simpa [ur] using hr3))).resolve_left
      (fun h => hr1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have h3dvd : 3 ∣ l - 1 := by rw [← ZMod.card_units l, ← hord]; exact orderOf_dvd_card
  have := hl.two_le
  omega

private lemma cofactor_7_sub_super_taylor (u v : ℤ) :
    ∃ φ : ℤ, u ^ 7 - v ^ 7 = (u - v) * φ ∧ (u - v) ∣ φ - 7 * u ^ 6 ∧
      ((7 : ℤ) ∣ u - v → (u - v) * 7 ∣ φ - 7 * u ^ 6) := by
  let φ : ℤ := u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6
  let R : ℤ := -(6 * u ^ 5 + 5 * u ^ 4 * v + 4 * u ^ 3 * v ^ 2 + 3 * u ^ 2 * v ^ 3 + 2 * u * v ^ 4 + v ^ 5)
  refine ⟨φ, by dsimp [φ]; ring, ⟨R, by dsimp [φ, R]; ring⟩, ?_⟩
  intro h7uv
  have hR : R - (-21 * u ^ 5) = (u - v) * (15 * u ^ 4 + 10 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 3 * u * v ^ 3 + v ^ 4) := by
    dsimp [R]; ring
  obtain ⟨m, hm⟩ := h7uv
  have h7R : (7 : ℤ) ∣ R := by
    have h1 : R = -21 * u ^ 5 + (u - v) * (15 * u ^ 4 + 10 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 3 * u * v ^ 3 + v ^ 4) := by
      linear_combination hR
    rw [h1, hm]
    exact ⟨-3 * u ^ 5 + m * (15 * u ^ 4 + 10 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 3 * u * v ^ 3 + v ^ 4), by ring⟩
  obtain ⟨k, hk⟩ := h7R
  refine ⟨k, ?_⟩
  have h1 : φ - 7 * u ^ 6 = (u - v) * R := by dsimp [φ, R]; ring
  rw [h1, hk]; ring

private lemma cofactor_7_sub_prime_mod14 {u v l : ℕ} (huv : u.Coprime v) (hl : l.Prime)
    (hl7 : l ≠ 7)
    (hdvd : l ∣ u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6) :
    14 ∣ l - 1 := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  set φN := u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6
  have hl2 : l ≠ 2 := by
    intro h2; subst h2
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu2, Nat.dvd_of_mod_eq_zero hv2⟩) huv
    · have : φN % 2 = 1 := by
        dsimp [φN]
        have hu : u % 2 = 0 := hu2
        have hv : v % 2 = 1 := hv2
        obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hu
        obtain ⟨b, rfl⟩ := Nat.odd_iff.mpr hv
        have : (2 * a) ^ 6 + (2 * a) ^ 5 * (2 * b + 1) + (2 * a) ^ 4 * (2 * b + 1) ^ 2 +
            (2 * a) ^ 3 * (2 * b + 1) ^ 3 + (2 * a) ^ 2 * (2 * b + 1) ^ 4 +
            (2 * a) * (2 * b + 1) ^ 5 + (2 * b + 1) ^ 6 =
            2 * (32 * a ^ 6 + 16 * a ^ 5 * (2 * b + 1) + 8 * a ^ 4 * (2 * b + 1) ^ 2 +
              4 * a ^ 3 * (2 * b + 1) ^ 3 + 2 * a ^ 2 * (2 * b + 1) ^ 4 +
              a * (2 * b + 1) ^ 5 + (32 * b ^ 6 + 96 * b ^ 5 + 120 * b ^ 4 + 80 * b ^ 3 + 30 * b ^ 2 + 6 * b)) + 1 := by ring
        rw [this]; omega
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
    · have : φN % 2 = 1 := by
        dsimp [φN]
        obtain ⟨a, rfl⟩ := Nat.odd_iff.mpr hu2
        obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hv2
        have : (2 * a + 1) ^ 6 + (2 * a + 1) ^ 5 * (2 * b) + (2 * a + 1) ^ 4 * (2 * b) ^ 2 +
            (2 * a + 1) ^ 3 * (2 * b) ^ 3 + (2 * a + 1) ^ 2 * (2 * b) ^ 4 +
            (2 * a + 1) * (2 * b) ^ 5 + (2 * b) ^ 6 =
            2 * ((32 * a ^ 6 + 96 * a ^ 5 + 120 * a ^ 4 + 80 * a ^ 3 + 30 * a ^ 2 + 6 * a) +
              (2 * a + 1) ^ 5 * b + 2 * (2 * a + 1) ^ 4 * b ^ 2 + 4 * (2 * a + 1) ^ 3 * b ^ 3 +
              8 * (2 * a + 1) ^ 2 * b ^ 4 + 16 * (2 * a + 1) * b ^ 5 + 32 * b ^ 6) + 1 := by ring
        rw [this]; omega
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
    · have : φN % 2 = 1 := by
        dsimp [φN]
        obtain ⟨a, rfl⟩ := Nat.odd_iff.mpr hu2
        obtain ⟨b, rfl⟩ := Nat.odd_iff.mpr hv2
        have hodd_m : ∀ x y : ℕ, (2 * x + 1) ^ y % 2 = 1 := fun x y => by
          rw [Nat.pow_mod, show (2 * x + 1) % 2 = 1 by omega, one_pow]; decide
        have h1 : (2 * a + 1) ^ 6 % 2 = 1 := hodd_m a 6
        have h2 : ((2 * a + 1) ^ 5 * (2 * b + 1)) % 2 = 1 := by rw [Nat.mul_mod, hodd_m a 5, show (2 * b + 1) % 2 = 1 by omega]
        have h3 : ((2 * a + 1) ^ 4 * (2 * b + 1) ^ 2) % 2 = 1 := by rw [Nat.mul_mod, hodd_m a 4, hodd_m b 2]
        have h4 : ((2 * a + 1) ^ 3 * (2 * b + 1) ^ 3) % 2 = 1 := by rw [Nat.mul_mod, hodd_m a 3, hodd_m b 3]
        have h5 : ((2 * a + 1) ^ 2 * (2 * b + 1) ^ 4) % 2 = 1 := by rw [Nat.mul_mod, hodd_m a 2, hodd_m b 4]
        have h6 : ((2 * a + 1) * (2 * b + 1) ^ 5) % 2 = 1 := by rw [Nat.mul_mod, show (2 * a + 1) % 2 = 1 by omega, hodd_m b 5]
        have h7 : (2 * b + 1) ^ 6 % 2 = 1 := hodd_m b 6
        omega
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
  have hdvdZ : (l : ℤ) ∣ (u : ℤ) ^ 6 + (u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 +
      (u : ℤ) ^ 3 * v ^ 3 + (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6 := by
    exact_mod_cast hdvd
  have hl_not_sub : ¬ (l : ℤ) ∣ (u : ℤ) - v := by
    intro hsub
    obtain ⟨φ, hmul, hdiv, _⟩ := cofactor_7_sub_super_taylor (u : ℤ) (v : ℤ)
    have hφ_eq : φ = (u : ℤ) ^ 6 + (u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 +
        (u : ℤ) ^ 3 * v ^ 3 + (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6 := by
      by_cases huv_eq : (u : ℤ) - v = 0
      · have h1 : (u : ℤ) = v := sub_eq_zero.mp huv_eq
        have h0 : (u : ℤ) - v ∣ φ - 7 * (u : ℤ) ^ 6 := hdiv
        rw [huv_eq, zero_dvd_iff, sub_eq_zero] at h0
        rw [h0, h1]; ring
      · apply mul_left_cancel₀ huv_eq
        rw [← hmul]; ring
    have hlφ : (l : ℤ) ∣ φ := hφ_eq.symm ▸ hdvdZ
    have hl7u : (l : ℤ) ∣ 7 * (u : ℤ) ^ 6 := by
      have := dvd_sub hlφ (hsub.trans hdiv); simpa using this
    rcases hlZ.dvd_or_dvd hl7u with h7 | hu6
    · exact hl7 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (Int.natCast_dvd_natCast.mp h7))
    · have hlu : (l : ℤ) ∣ u := hlZ.dvd_of_dvd_pow hu6
      have hlv : (l : ℤ) ∣ v := by have := dvd_sub hlu hsub; simpa using this
      exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu hlv)
  have hlv : ¬ l ∣ v := by
    intro hlv'
    have hlu6 : (l : ℤ) ∣ (u : ℤ) ^ 6 := by
      have hlvZ : (l : ℤ) ∣ v := by exact_mod_cast hlv'
      have hrest : (l : ℤ) ∣ (u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 +
          (u : ℤ) ^ 3 * v ^ 3 + (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6 := by
        have hid : (u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 + (u : ℤ) ^ 3 * v ^ 3 +
            (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6 =
            v * ((u : ℤ) ^ 5 + (u : ℤ) ^ 4 * v + (u : ℤ) ^ 3 * v ^ 2 + (u : ℤ) ^ 2 * v ^ 3 + (u : ℤ) * v ^ 4 + v ^ 5) := by ring
        rw [hid]; exact dvd_mul_of_dvd_left hlvZ _
      have := dvd_sub hdvdZ hrest
      have hid2 : (u : ℤ) ^ 6 + (u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 + (u : ℤ) ^ 3 * v ^ 3 +
          (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6 -
          ((u : ℤ) ^ 5 * v + (u : ℤ) ^ 4 * v ^ 2 + (u : ℤ) ^ 3 * v ^ 3 + (u : ℤ) ^ 2 * v ^ 4 +
            (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6) = (u : ℤ) ^ 6 := by ring
      rwa [hid2] at this
    exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlu6) (by exact_mod_cast hlv'))
  have hl_diff7 : (l : ℤ) ∣ (u : ℤ) ^ 7 - (v : ℤ) ^ 7 := by
    have hid : (u : ℤ) ^ 7 - (v : ℤ) ^ 7 = ((u : ℤ) - v) * ((u : ℤ) ^ 6 + (u : ℤ) ^ 5 * v +
        (u : ℤ) ^ 4 * v ^ 2 + (u : ℤ) ^ 3 * v ^ 3 + (u : ℤ) ^ 2 * v ^ 4 + (u : ℤ) * v ^ 5 + (v : ℤ) ^ 6) := by ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvdZ _
  have : Fact l.Prime := ⟨hl⟩
  have hv0 : (v : ZMod l) ≠ 0 := fun h => hlv ((ZMod.natCast_eq_zero_iff v l).mp h)
  have hZ : (u : ZMod l) ^ 7 = (v : ZMod l) ^ 7 := by
    have h0 : (((u : ℤ) ^ 7 - (v : ℤ) ^ 7 : ℤ) : ZMod l) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hl_diff7
    push_cast at h0; exact sub_eq_zero.mp h0
  let r : ZMod l := (u : ZMod l) * (v : ZMod l)⁻¹
  have hr7 : r ^ 7 = 1 := by
    dsimp [r]; rw [mul_pow, inv_pow, hZ, mul_inv_cancel₀ (pow_ne_zero 7 hv0)]
  have hr0 : r ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hr7; exact zero_ne_one hr7
  have hr1 : r ≠ 1 := fun h1 => by
    have hsub0 : (u : ZMod l) - (v : ZMod l) = 0 := by
      have h2 : ((u : ZMod l) * (v : ZMod l)⁻¹) * (v : ZMod l) = 1 * (v : ZMod l) := by rw [← h1]
      rw [inv_mul_cancel_right₀ hv0, one_mul] at h2; linear_combination h2
    exact hl_not_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - v) l).mp (by push_cast; exact hsub0))
  let ur : (ZMod l)ˣ := Units.mk0 r hr0
  have hord : orderOf ur = 7 :=
    ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one (by ext; simpa [ur] using hr7))).resolve_left
      (fun h => hr1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have h7dvd : 7 ∣ l - 1 := by rw [← ZMod.card_units l, ← hord]; exact orderOf_dvd_card
  have h2dvd : 2 ∣ l - 1 := by have := Nat.odd_iff.mp (hl.odd_of_ne_two hl2); have := hl.two_le; omega
  exact (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2dvd h7dvd

lemma part_3_3_7 {u v w : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u.Coprime v) (heq : u ^ 3 = v ^ 3 + w ^ 7) :
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (u : ℤ) * v ∧
      E.Δ = -432 * (w : ℤ) ^ 14 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 14 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ 3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = t ^ 7 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1) ∨
     (3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 3 * (u - v) = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = 3 * t ^ 7 ∧
        ¬ 3 ∣ t ∧ ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1)) := by
  have heqZ : (u : ℤ) ^ 3 - (v : ℤ) ^ 3 = (w : ℤ) ^ 7 := by
    have : (u : ℤ) ^ 3 = (v : ℤ) ^ 3 + (w : ℤ) ^ 7 := by exact_mod_cast heq
    linarith
  have hv_lt_u : v < u := by
    by_contra h; push Not at h
    have : u ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left h 3
    have : 0 < w ^ 7 := pow_pos (Nat.pos_of_ne_zero hw) 7
    omega
  refine ⟨?_, ?_⟩
  · let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * (u : ℤ) * v, a₆ := (u : ℤ) ^ 3 + (v : ℤ) ^ 3 }
    have hc4 : E.c₄ = 144 * (u : ℤ) * v := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hΔ : E.Δ = -432 * (w : ℤ) ^ 14 := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -432 * ((u : ℤ) ^ 3 - (v : ℤ) ^ 3 + (w : ℤ) ^ 7) * heqZ
    have hΔ0 : E.Δ ≠ 0 := by rw [hΔ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 14 (by positivity))
    refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
    · intro l hl h5 hlΔ hlc4
      have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      rw [hΔ] at hlΔ; rw [hc4] at hlc4
      have hlw : (l : ℤ) ∣ w := hlZ.dvd_of_dvd_pow
        (int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_432 hl h5) hlΔ)
      have hluv : (l : ℤ) ∣ (u : ℤ) * v :=
        int_dvd_of_prime_dvd_mul_const (c := 144) hl (by simpa using not_dvd_144 hl h5)
          (by simpa [mul_assoc] using hlc4)
      have hldiff : (l : ℤ) ∣ (u : ℤ) ^ 3 - (v : ℤ) ^ 3 := by rw [heqZ]; exact dvd_pow hlw (n := 7) (by norm_num)
      rcases hlZ.dvd_or_dvd hluv with hlu | hlv
      · have hlv3 : (l : ℤ) ∣ (v : ℤ) ^ 3 := by
          have := dvd_sub (dvd_pow hlu (n := 3) (by norm_num)) hldiff; simpa using this
        exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (hlZ.dvd_of_dvd_pow hlv3))
      · have hlu3 : (l : ℤ) ∣ (u : ℤ) ^ 3 := by
          have := dvd_add hldiff (dvd_pow hlv (n := 3) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlu3) hlv)
    · intro l hl h5
      have hnat : E.Δ.natAbs = 432 * w ^ 14 := by
        rw [hΔ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num
      rw [hnat, Nat.factorization_mul (by norm_num) (pow_ne_zero 14 hw), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_432 hl h5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right 14 _
  · have hprodN : (u - v) * (u ^ 2 + u * v + v ^ 2) = w ^ 7 := by
      have : (((u - v) * (u ^ 2 + u * v + v ^ 2) : ℕ) : ℤ) = ((w ^ 7 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hv_lt_u.le]; linear_combination heqZ
      exact_mod_cast this
    have hodd7 : Odd 7 := by decide
    by_cases h3w : 3 ∣ w
    · right
      refine ⟨h3w, ?_⟩
      have h3subZ : (3 : ℤ) ∣ (u : ℤ) - v := by
        have h3d : (3 : ℤ) ∣ (u : ℤ) ^ 3 - (v : ℤ) ^ 3 := by rw [heqZ]; exact dvd_pow (by exact_mod_cast h3w) (by norm_num)
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        have h0 : (((u : ℤ) ^ 3 - (v : ℤ) ^ 3 : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3d
        rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - v) 3).mp (by push_cast; exact h0)
      have h3sub : 3 ∣ u - v := by
        have : ((u - v : ℕ) : ℤ) = (u : ℤ) - v := Nat.cast_sub hv_lt_u.le
        exact_mod_cast (this ▸ h3subZ)
      have h3cof : 3 ∣ u ^ 2 + u * v + v ^ 2 := by
        have hZ : (3 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2 := by
          have hid : (u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2 = ((u : ℤ) - v) ^ 2 + 3 * ((u : ℤ) * v) := by ring
          rw [hid]; exact dvd_add (dvd_pow h3subZ (by norm_num)) ⟨(u : ℤ) * v, rfl⟩
        exact_mod_cast hZ
      obtain ⟨B, hB⟩ := h3cof
      have hB_not3 : ¬ 3 ∣ B := by
        intro h3B
        have h9cof : (9 : ℤ) ∣ (u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2 := by
          obtain ⟨k, rfl⟩ := h3B; exact ⟨(k : ℤ), by exact_mod_cast (by rw [hB]; ring : u ^ 2 + u * v + v ^ 2 = 9 * k)⟩
        have h9sub : (9 : ℤ) ∣ ((u : ℤ) - v) ^ 2 := by
          obtain ⟨m, hm⟩ := h3subZ; rw [hm]; exact ⟨m ^ 2, by ring⟩
        have h9uv : (9 : ℤ) ∣ 3 * ((u : ℤ) * v) := by
          have hid : 3 * ((u : ℤ) * v) = ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) - ((u : ℤ) - v) ^ 2 := by ring
          rw [hid]; exact dvd_sub h9cof h9sub
        obtain ⟨k, hk⟩ := h9uv
        have h3uv : (3 : ℤ) ∣ (u : ℤ) * v := ⟨k, by linarith⟩
        rcases Int.prime_three.dvd_or_dvd h3uv with h3u | h3v
        · exact Int.prime_three.not_isUnit (huv.isCoprime.isUnit_of_dvd' h3u (by have := dvd_sub h3u h3subZ; simpa using this))
        · exact Int.prime_three.not_isUnit (huv.isCoprime.isUnit_of_dvd' (by have := dvd_add h3subZ h3v; simpa using this) h3v)
      have hmul' : (3 * (u - v)) * B = w ^ 7 := by rw [hB] at hprodN; linarith
      have hcop' : (3 * (u - v)).Coprime B := by
        apply Nat.coprime_of_dvd
        intro l hl hl1 hlB
        have hl3 : l ≠ 3 := by intro h; subst h; exact hB_not3 hlB
        have hlsub : l ∣ u - v := (hl.dvd_mul.mp hl1).resolve_left
          (fun h => hl3 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3)).mp h))
        have hlcof : l ∣ u ^ 2 + u * v + v ^ 2 := by rw [hB]; exact dvd_mul_of_dvd_right hlB 3
        have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
        have hlsubZ : (l : ℤ) ∣ (u : ℤ) - v := by rw [← Nat.cast_sub hv_lt_u.le]; exact_mod_cast hlsub
        have hl3uv : (l : ℤ) ∣ 3 * ((u : ℤ) * v) := by
          have hid : 3 * ((u : ℤ) * v) = ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) - ((u : ℤ) - v) ^ 2 := by ring
          rw [hid]; exact dvd_sub (by exact_mod_cast hlcof) (dvd_pow hlsubZ (by norm_num))
        have hluv : (l : ℤ) ∣ (u : ℤ) * v := (hlZ.dvd_or_dvd hl3uv).resolve_left
          (fun h => hl3 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3)).mp (Int.natCast_dvd_natCast.mp h)))
        rcases hlZ.dvd_or_dvd hluv with hlu | hlv
        · exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (by have := dvd_sub hlu hlsubZ; simpa using this))
        · exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' (by have := dvd_add hlsubZ hlv; simpa using this) hlv)
      obtain ⟨s, t, hs, ht⟩ := exists_pow_of_mul_nat hodd7 hcop' hmul'
      have hs0 : 0 < s := by
        by_contra h
        have hs' : s = 0 := by omega
        rw [hs'] at hs; norm_num at hs; omega
      have ht0 : 0 < t := by
        by_contra h; have : t = 0 := by omega
        rw [this, zero_pow (by norm_num)] at ht; rw [ht] at hB; nlinarith [Nat.pos_of_ne_zero hu]
      have ht_not3 : ¬ 3 ∣ t := fun h => hB_not3 (by rw [ht]; exact dvd_pow h (by norm_num))
      refine ⟨s, t, hs0, ht0, hs, by rw [hB, ht], ht_not3, ?_⟩
      intro l hl hlt
      have hl3 : l ≠ 3 := by intro h; subst h; exact ht_not3 hlt
      exact cubic_sub_cofactor_mod3 huv hl hl3 (by rw [hB, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) 3)
    · left
      refine ⟨h3w, ?_⟩
      have hcop : (u - v).Coprime (u ^ 2 + u * v + v ^ 2) := by
        apply Nat.coprime_of_dvd
        intro l hl hlsub hlcof
        have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
        have hlsubZ : (l : ℤ) ∣ (u : ℤ) - v := by rw [← Nat.cast_sub hv_lt_u.le]; exact_mod_cast hlsub
        have hl3uv : (l : ℤ) ∣ 3 * ((u : ℤ) * v) := by
          have hid : 3 * ((u : ℤ) * v) = ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) - ((u : ℤ) - v) ^ 2 := by ring
          rw [hid]; exact dvd_sub (by exact_mod_cast hlcof) (dvd_pow hlsubZ (by norm_num))
        rcases hlZ.dvd_or_dvd hl3uv with hl3 | hluv
        · have hl3' : l = 3 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3)).mp (Int.natCast_dvd_natCast.mp hl3)
          subst hl3'
          exact h3w ((by decide : Nat.Prime 3).dvd_of_dvd_pow (by rw [← hprodN]; exact dvd_mul_of_dvd_left hlsub _))
        · rcases hlZ.dvd_or_dvd hluv with hlu | hlv
          · exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (by have := dvd_sub hlu hlsubZ; simpa using this))
          · exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' (by have := dvd_add hlsubZ hlv; simpa using this) hlv)
      obtain ⟨s, t, hs, ht⟩ := exists_pow_of_mul_nat hodd7 hcop hprodN
      have hs0 : 0 < s := by
        by_contra h
        have hs' : s = 0 := by omega
        rw [hs'] at hs; norm_num at hs; omega
      have ht0 : 0 < t := by
        by_contra h; have : t = 0 := by omega
        rw [this, zero_pow (by norm_num)] at ht; nlinarith [Nat.pos_of_ne_zero hu]
      refine ⟨s, t, hs0, ht0, hs, ht, ?_⟩
      intro l hl hlt
      have hl3 : l ≠ 3 := by
        intro h; subst h
        exact h3w ((by decide : Nat.Prime 3).dvd_of_dvd_pow (by rw [← hprodN, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) _))
      exact cubic_sub_cofactor_mod3 huv hl hl3 (by rw [ht]; exact dvd_pow hlt (by norm_num))

lemma part_7_7_3 {u v w : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u.Coprime v) (heq : u ^ 7 = v ^ 7 + w ^ 3) :
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (w : ℤ) ^ 2 ∧
      E.Δ = -6912 * (u : ℤ) ^ 7 * (v : ℤ) ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ 7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 3 ∧ (u - v) * t ^ 3 = w ^ 3 ∧
        ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - 7 * (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) ∨
     (7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 7 * (u - v) = s ^ 3 ∧ (u - v) * (7 * t ^ 3) = w ^ 3 ∧
        ¬ 7 ∣ t ∧ ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1)) := by
  have heqZ : (u : ℤ) ^ 7 - (v : ℤ) ^ 7 = (w : ℤ) ^ 3 := by
    have : (u : ℤ) ^ 7 = (v : ℤ) ^ 7 + (w : ℤ) ^ 3 := by exact_mod_cast heq
    linarith
  have hv_lt_u : v < u := by
    by_contra h; push Not at h
    have : u ^ 7 ≤ v ^ 7 := Nat.pow_le_pow_left h 7
    have : 0 < w ^ 3 := pow_pos (Nat.pos_of_ne_zero hw) 3
    omega
  refine ⟨?_, ?_⟩
  · let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * (w : ℤ) ^ 2, a₆ := 2 * ((u : ℤ) ^ 7 + (v : ℤ) ^ 7) }
    have hc4 : E.c₄ = 144 * (w : ℤ) ^ 2 := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hΔ : E.Δ = -6912 * (u : ℤ) ^ 7 * (v : ℤ) ^ 7 := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination 1728 * ((w : ℤ) ^ 3 + (u : ℤ) ^ 7 - (v : ℤ) ^ 7) * heqZ.symm
    have hΔ0 : E.Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 (by positivity))) (pow_ne_zero 7 (by positivity))
    refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
    · intro l hl h5 hlΔ hlc4
      have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      rw [hΔ] at hlΔ; rw [hc4] at hlc4
      have hlw : (l : ℤ) ∣ w := hlZ.dvd_of_dvd_pow
        (int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_144 hl h5) hlc4)
      have hluv7 : (l : ℤ) ∣ (u : ℤ) ^ 7 * (v : ℤ) ^ 7 :=
        int_dvd_of_prime_dvd_mul_const (c := -6912) hl (by simpa using not_dvd_6912 hl h5)
          (by simpa [mul_assoc] using hlΔ)
      have hldiff : (l : ℤ) ∣ (u : ℤ) ^ 7 - (v : ℤ) ^ 7 := by rw [heqZ]; exact dvd_pow hlw (n := 3) (by norm_num)
      rcases hlZ.dvd_or_dvd hluv7 with hlu7 | hlv7
      · have hlu : (l : ℤ) ∣ u := hlZ.dvd_of_dvd_pow hlu7
        have hlv7' : (l : ℤ) ∣ (v : ℤ) ^ 7 := by
          have := dvd_sub (dvd_pow hlu (n := 7) (by norm_num)) hldiff; simpa using this
        exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (hlZ.dvd_of_dvd_pow hlv7'))
      · have hlv : (l : ℤ) ∣ v := hlZ.dvd_of_dvd_pow hlv7
        have hlu7' : (l : ℤ) ∣ (u : ℤ) ^ 7 := by
          have := dvd_add hldiff (dvd_pow hlv (n := 7) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlu7') hlv)
    · intro l hl h5
      have hnat : E.Δ.natAbs = 6912 * (u * v) ^ 7 := by
        rw [hΔ, mul_assoc, ← mul_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        norm_num
      have hne : (u * v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero hu hv)
      rw [hnat, Nat.factorization_mul (by norm_num) hne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_6912 hl h5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right 7 _
  · set φN := u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6
    have hprodN : (u - v) * φN = w ^ 3 := by
      have : (((u - v) * φN : ℕ) : ℤ) = ((w ^ 3 : ℕ) : ℤ) := by
        dsimp [φN]; push_cast [Nat.cast_sub hv_lt_u.le]; linear_combination heqZ
      exact_mod_cast this
    obtain ⟨φ, hmulZ, hdiv1, hdiv2⟩ := cofactor_7_sub_super_taylor (u : ℤ) (v : ℤ)
    have hφ_eq : φ = (φN : ℤ) := by
      have hne : (u : ℤ) - v ≠ 0 := by omega
      apply mul_left_cancel₀ hne
      rw [← hmulZ]; dsimp [φN]; push_cast; ring
    have hodd3 : Odd 3 := by decide
    have h7Z_prime : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
    by_cases h7w : 7 ∣ w
    · right
      refine ⟨h7w, ?_⟩
      have h7subZ : (7 : ℤ) ∣ (u : ℤ) - v := by
        have h7d : (7 : ℤ) ∣ (u : ℤ) ^ 7 - (v : ℤ) ^ 7 := by rw [heqZ]; exact dvd_pow (by exact_mod_cast h7w) (by norm_num)
        have : Fact (Nat.Prime 7) := ⟨by decide⟩
        have h0 : (((u : ℤ) ^ 7 - (v : ℤ) ^ 7 : ℤ) : ZMod 7) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7d
        rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - v) 7).mp (by push_cast; exact h0)
      have h7_not_u : ¬ (7 : ℤ) ∣ u := fun h7u =>
        h7Z_prime.not_isUnit (huv.isCoprime.isUnit_of_dvd' h7u (by have := dvd_sub h7u h7subZ; simpa using this))
      have h7φZ : (7 : ℤ) ∣ φ := by
        have := dvd_add (h7subZ.trans hdiv1) ⟨(u : ℤ) ^ 6, rfl⟩; simpa using this
      have h7φN : 7 ∣ φN := by rw [hφ_eq] at h7φZ; exact_mod_cast h7φZ
      obtain ⟨B, hB⟩ := h7φN
      have hB_not7 : ¬ 7 ∣ B := by
        intro h7B
        have h49φ : (7 : ℤ) ^ 2 ∣ φ := by
          obtain ⟨k, rfl⟩ := h7B
          rw [hφ_eq]; exact ⟨(k : ℤ), by exact_mod_cast (by rw [hB]; ring : φN = 49 * k)⟩
        have h49sub : (7 : ℤ) ^ 2 ∣ φ - 7 * (u : ℤ) ^ 6 := by
          have ⟨m, hm⟩ := h7subZ
          exact (show (7 : ℤ) ^ 2 ∣ ((u : ℤ) - v) * 7 from ⟨m, by rw [hm]; ring⟩).trans (hdiv2 h7subZ)
        obtain ⟨k, hk⟩ : (7 : ℤ) ^ 2 ∣ 7 * (u : ℤ) ^ 6 := by
          have := dvd_sub h49φ h49sub; simpa using this
        have h7u6 : (7 : ℤ) ∣ (u : ℤ) ^ 6 := ⟨k, by linarith⟩
        exact h7_not_u (h7Z_prime.dvd_of_dvd_pow h7u6)
      have hmul' : (7 * (u - v)) * B = w ^ 3 := by rw [hB] at hprodN; linarith
      have hcop' : (7 * (u - v)).Coprime B := by
        apply Nat.coprime_of_dvd
        intro l hl hl1 hlB
        have hl7 : l ≠ 7 := by intro h; subst h; exact hB_not7 hlB
        have hlsub : l ∣ u - v := (hl.dvd_mul.mp hl1).resolve_left
          (fun h => hl7 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp h))
        have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
        have hlsubZ : (l : ℤ) ∣ (u : ℤ) - v := by rw [← Nat.cast_sub hv_lt_u.le]; exact_mod_cast hlsub
        have hlφ : (l : ℤ) ∣ φ := by rw [hφ_eq, hB]; exact_mod_cast (dvd_mul_of_dvd_right hlB 7)
        have hl7u6 : (l : ℤ) ∣ 7 * (u : ℤ) ^ 6 := by
          have := dvd_sub hlφ (hlsubZ.trans hdiv1); simpa using this
        have hlu6 : (l : ℤ) ∣ (u : ℤ) ^ 6 := (hlZ.dvd_or_dvd hl7u6).resolve_left
          (fun h => hl7 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (Int.natCast_dvd_natCast.mp h)))
        have hlu : (l : ℤ) ∣ u := hlZ.dvd_of_dvd_pow hlu6
        exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (by have := dvd_sub hlu hlsubZ; simpa using this))
      obtain ⟨s, t, hs, ht⟩ := exists_pow_of_mul_nat hodd3 hcop' hmul'
      have hs0 : 0 < s := by
        by_contra h
        have hs' : s = 0 := by omega
        rw [hs'] at hs; norm_num at hs; omega
      have ht0 : 0 < t := by
        by_contra h; have : t = 0 := by omega
        rw [this, zero_pow (by norm_num)] at ht; rw [ht] at hB
        have : 0 < φN := by dsimp [φN]; positivity
        omega
      have ht_not7 : ¬ 7 ∣ t := fun h => hB_not7 (by rw [ht]; exact dvd_pow h (by norm_num))
      have hsuper : ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - (u : ℤ) ^ 6 := by
        obtain ⟨k, hk⟩ := hdiv2 h7subZ
        have hφ_t : φ = 7 * (t : ℤ) ^ 3 := by rw [hφ_eq, hB, ht]; push_cast; ring
        rw [hφ_t] at hk
        exact ⟨k, by linarith⟩
      refine ⟨s, t, hs0, ht0, hs, by rw [← hprodN, hB, ht], ht_not7, hsuper, ?_⟩
      intro l hl hlt
      have hl7 : l ≠ 7 := by intro h; subst h; exact ht_not7 hlt
      exact cofactor_7_sub_prime_mod14 huv hl hl7 (by change l ∣ φN; rw [hB, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) 7)
    · left
      refine ⟨h7w, ?_⟩
      have hcop : (u - v).Coprime φN := by
        apply Nat.coprime_of_dvd
        intro l hl hlsub hlφN
        have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
        have hlsubZ : (l : ℤ) ∣ (u : ℤ) - v := by rw [← Nat.cast_sub hv_lt_u.le]; exact_mod_cast hlsub
        have hlφ : (l : ℤ) ∣ φ := by rw [hφ_eq]; exact_mod_cast hlφN
        have hl7u6 : (l : ℤ) ∣ 7 * (u : ℤ) ^ 6 := by
          have := dvd_sub hlφ (hlsubZ.trans hdiv1); simpa using this
        rcases hlZ.dvd_or_dvd hl7u6 with hl7 | hlu6
        · have hl7' : l = 7 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (Int.natCast_dvd_natCast.mp hl7)
          subst hl7'
          exact h7w ((by decide : Nat.Prime 7).dvd_of_dvd_pow (by rw [← hprodN]; exact dvd_mul_of_dvd_left hlsub _))
        · have hlu : (l : ℤ) ∣ u := hlZ.dvd_of_dvd_pow hlu6
          exact hlZ.not_isUnit (huv.isCoprime.isUnit_of_dvd' hlu (by have := dvd_sub hlu hlsubZ; simpa using this))
      obtain ⟨s, t, hs, ht⟩ := exists_pow_of_mul_nat hodd3 hcop hprodN
      have hs0 : 0 < s := by
        by_contra h
        have hs' : s = 0 := by omega
        rw [hs'] at hs; norm_num at hs; omega
      have ht0 : 0 < t := by
        by_contra h; have : t = 0 := by omega
        rw [this, zero_pow (by norm_num)] at ht
        have : 0 < φN := by dsimp [φN]; positivity
        omega
      have htay : ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - 7 * (u : ℤ) ^ 6 := by
        have hφ_t : φ = (t : ℤ) ^ 3 := by rw [hφ_eq, ht]; push_cast; rfl
        rwa [← hφ_t]
      refine ⟨s, t, hs0, ht0, hs, by rw [← ht]; exact hprodN, htay, ?_⟩
      intro l hl hlt
      have hl7 : l ≠ 7 := by
        intro h; subst h
        exact h7w ((by decide : Nat.Prime 7).dvd_of_dvd_pow (by rw [← hprodN, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) _))
      exact cofactor_7_sub_prime_mod14 huv hl hl7 (by change l ∣ φN; rw [ht]; exact dvd_pow hlt (by norm_num))

end OMA.Proof_R2_H3_R1_H3_R1_H2_R1_H1

open OMA.Proof_R2_H3_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1.H1 :=
  ⟨fun hu hv hw huv heq => part_3_3_7 hu hv hw huv heq,
   fun hu hv hw huv heq => part_7_7_3 hu hv hw huv heq⟩
