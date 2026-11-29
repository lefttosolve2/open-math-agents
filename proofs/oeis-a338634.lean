import OMAStatements.S_oeis_a338634
import Mathlib

/-!
# Proof of Hanna's parity conjecture for A338634

Reduce modulo 2. Since `2^4 ≡ 0`, the first tail relation gives `R(0) A ≡ 1`, and with
`A - 1 = x R(0)` this yields `A(A - 1) ≡ x`. Writing `A = 1 + t`, in characteristic 2 this is
`t = x + t²`, whose unique root with zero constant term is `T = Σ_k x^(2^k)` (Frobenius).
Hence `a(n)` is odd for `n > 0` iff `n` is a power of 2.
-/

namespace OMA.A338634Proof

open PowerSeries
open Classical

abbrev R2 := PowerSeries (ZMod 2)

lemma two_eq_zero_R : (2 : R2) = 0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2]
  have : (OfNat.ofNat 2 : ZMod 2) = 0 := rfl
  rw [this, map_zero]

lemma sub_sq_char2 (a b : R2) : (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
  linear_combination (b ^ 2 - a * b) * two_eq_zero_R

lemma sq_eq_expand (f : R2) : f ^ 2 = expand 2 two_ne_zero f := by
  ext n
  rw [coeff_expand, sq, coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self n),
    ← Polynomial.coe_mul, ← sq, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand two_pos]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

def IsPow2 (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

lemma isPow2_iff (n : ℕ) : IsPow2 n ↔ n = 1 ∨ (2 ∣ n ∧ 2 ≤ n ∧ IsPow2 (n / 2)) := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => left; rfl
    | succ k =>
      right
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      refine ⟨⟨2 ^ k, by rw [pow_succ]; ring⟩, by rw [pow_succ]; omega, ⟨k, ?_⟩⟩
      rw [pow_succ]; omega
  · rintro (rfl | ⟨⟨m, rfl⟩, -, ⟨k, hk⟩⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨k + 1, ?_⟩
      rw [pow_succ]; omega

lemma not_isPow2_zero : ¬ IsPow2 0 := by
  rintro ⟨k, hk⟩; have := @Nat.one_le_two_pow k; omega

noncomputable def T : R2 := mk fun n => if IsPow2 n then 1 else 0

lemma coeff_T (n : ℕ) : coeff n T = if IsPow2 n then 1 else 0 := by simp [T]

lemma T_constantCoeff : constantCoeff T = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_T, if_neg not_isPow2_zero]

lemma T_eq : T = X + T ^ 2 := by
  ext n
  rw [sq_eq_expand T, map_add, coeff_X, coeff_expand, coeff_T]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [not_isPow2_zero, T_constantCoeff]
    · have : IsPow2 1 := ⟨0, rfl⟩
      simp [this]
  · have h1 : n ≠ 1 := by omega
    simp only [h1, if_false, zero_add]
    by_cases he : 2 ∣ n
    · rw [if_pos he, coeff_T]
      have key : IsPow2 n ↔ IsPow2 (n / 2) := by
        rw [isPow2_iff]
        constructor
        · rintro (h | ⟨-, -, h⟩)
          · omega
          · exact h
        · intro h; exact Or.inr ⟨he, hn, h⟩
      by_cases h : IsPow2 n
      · rw [if_pos h, if_pos (key.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
    · rw [if_neg he]
      have : ¬ IsPow2 n := by
        rw [isPow2_iff]
        rintro (h | ⟨h, -, -⟩) <;> omega
      rw [if_neg this]

lemma exists_X_pow_mul {d : R2} (hd : d ≠ 0) : ∃ n e, d = X ^ n * e ∧ constantCoeff e ≠ 0 :=
  ⟨_, _, X_pow_order_mul_divXPowOrder.symm, by rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff]⟩

/-- If `d = c d²` with `c(0) = 0`, then `d = 0`. -/
lemma eq_zero_of_eq_mul_sq (d c : R2) (hc : constantCoeff c = 0) (h : d = c * d ^ 2) :
    d = 0 := by
  by_contra hd
  obtain ⟨c', rfl⟩ : X ∣ c := X_dvd_iff.mpr hc
  obtain ⟨n, e, rfl, he⟩ := exists_X_pow_mul hd
  have := congrArg (coeff n) h
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    show X * c' * (X ^ n * e) ^ 2 = X ^ (2 * n + 1) * (c' * e ^ 2) by ring,
    coeff_X_pow_mul', if_neg (by omega)] at this
  exact he this

/-- If `d = d²` with `d(0) = 0`, then `d = 0`. -/
lemma eq_zero_of_eq_sq (d : R2) (hd0 : constantCoeff d = 0) (h : d = d ^ 2) : d = 0 := by
  by_contra hd
  obtain ⟨n, e, rfl, he⟩ := exists_X_pow_mul hd
  have hn : n ≠ 0 := by
    rintro rfl
    apply he
    simpa using hd0
  have := congrArg (coeff n) h
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    show (X ^ n * e) ^ 2 = X ^ (2 * n) * e ^ 2 by ring,
    coeff_X_pow_mul', if_neg (by omega)] at this
  exact he this

lemma subst_eq_alg {c : R2} (hs : HasSubst c) (f : R2) : f.subst c = substAlgHom hs f := by
  rw [coe_substAlgHom]

end OMA.A338634Proof

open OMA.A338634Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a338634.main := by
  intro A hA0 ⟨R, hR0, hRk⟩ n hn
  have h0 := hRk 0
  have e : (C ((((0 : ℕ) : ℤ) + 2) ^ 4) : ℤ⟦X⟧) = 16 := by
    rw [show (((0 : ℕ) : ℤ) + 2) ^ 4 = 16 by norm_num]
    exact map_ofNat C 16
  rw [e] at h0
  have hZ : A ^ 2 - A - X = 16 * X ^ 2 * R 0 * R 1 := by
    linear_combination A * hR0 + X * h0
  set h := Int.castRingHom (ZMod 2)
  set a : R2 := map h A with ha_def
  have hZ' : a ^ 2 - a - X = 16 * X ^ 2 * map h (R 0) * map h (R 1) := by
    have := congrArg (map h) hZ
    simpa [map_sub, map_mul, map_pow, map_X, ha_def, map_ofNat] using this
  have ht : a - 1 = X + (a - 1) ^ 2 := by
    linear_combination (-1 : R2) * hZ' +
      (a - 1 - 8 * X ^ 2 * map h (R 0) * map h (R 1) - X) * two_eq_zero_R
  have ha0 : constantCoeff a = 1 := by
    rw [ha_def, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hA0, map_one]
  have htT : a - 1 = T := by
    have : a - 1 - T = (a - 1 - T) ^ 2 := by
      rw [sub_sq_char2]; linear_combination ht - T_eq
    exact sub_eq_zero.mp (eq_zero_of_eq_sq _ (by simp [ha0, T_constantCoeff]) this)
  have hcoeff : coeff n a = ((coeff n A : ℤ) : ZMod 2) := by
    rw [ha_def, coeff_map]; rfl
  have haT : a = 1 + T := by rw [← htT]; ring
  have hn0 : n ≠ 0 := by omega
  rw [← ZMod.intCast_eq_one_iff_odd, ← hcoeff, haT, map_add, coeff_T, coeff_one, if_neg hn0,
    zero_add]
  by_cases hp : IsPow2 n
  · rw [if_pos hp]; exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [if_neg hp]; exact ⟨fun h01 => absurd h01 (by decide), fun h' => absurd h' hp⟩
