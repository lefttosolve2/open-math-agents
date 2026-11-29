import OMAStatements.S_oeis_a363308
import Mathlib

/-!
# Proof of Hanna's parity conjecture for A363308

Reduce modulo 2. Over `𝔽₂` the Catalan series `c` satisfies `c = 1 + x c²`, and
`T = Σ_k x^(2^k)` satisfies `T = x + T²` (Frobenius); both `x c` and `T` are the unique root of
`z = x + z²` with zero constant term, so `x c = T`. The series `W = c(x c³)` satisfies
`W = 1 + (x c³) W²`, and so does `1 + T` (a short computation in characteristic 2 using
`c = 1 + x c²`); roots of `w = 1 + D w²` are unique when `D(0) = 0`. Hence `W = 1 + T`, i.e.
`a(n)` is odd iff `n = 0` or `n` is a power of 2.
-/

namespace OMA.A363308Proof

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

theorem key (c : R2) (hc : c = 1 + X * c ^ 2) : c.subst (X * c ^ 3) = 1 + T := by
  -- `X * c = T`
  have hXc : X * c = T := by
    have h1 : X * c = X + (X * c) ^ 2 := by linear_combination X * hc
    have h0 : constantCoeff (X * c) = 0 := by simp
    have : X * c - T = (X * c - T) ^ 2 := by
      rw [sub_sq_char2]; linear_combination h1 - T_eq
    exact sub_eq_zero.mp (eq_zero_of_eq_sq _ (by simp [h0, T_constantCoeff]) this)
  have hD0 : constantCoeff (X * c ^ 3) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hD0
  -- `W = 1 + D W²`
  have hW : c.subst (X * c ^ 3) = 1 + X * c ^ 3 * (c.subst (X * c ^ 3)) ^ 2 := by
    have h := congrArg (substAlgHom hs) hc
    simp only [map_add, map_mul, map_pow, map_one, substAlgHom_X] at h
    rw [subst_eq_alg hs]
    conv_lhs => rw [h]
  -- `1 + T` satisfies the same equation
  have hT : (1 + T) = 1 + X * c ^ 3 * (1 + T) ^ 2 := by
    rw [← hXc]
    linear_combination (-X * c * (c - 1 - X * c ^ 2)) * hc +
      (X * c * (-X * c ^ 3 - c ^ 2 + c + (c - 1) * (c - 1 - X * c ^ 2))) * two_eq_zero_R
  have : c.subst (X * c ^ 3) - (1 + T) = X * c ^ 3 * (c.subst (X * c ^ 3) - (1 + T)) ^ 2 := by
    rw [sub_sq_char2]; linear_combination hW - hT
  exact sub_eq_zero.mp (eq_zero_of_eq_mul_sq _ _ hD0 this)

end OMA.A363308Proof

open OMA.A363308Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a363308.main := by
  intro C hC n
  set h := Int.castRingHom (ZMod 2)
  set c : R2 := map h C with hc_def
  have hc : c = 1 + X * c ^ 2 := by
    have := congrArg (map h) hC
    simpa [map_add, map_mul, map_pow, map_one, map_X, hc_def] using this
  have hD : constantCoeff (X * C ^ 3) = 0 := by simp
  have hsA := HasSubst.of_constantCoeff_zero' hD
  have hm : map h (C.subst (X * C ^ 3)) = c.subst (map h (X * C ^ 3)) := map_subst hsA C
  rw [map_mul, map_pow, map_X] at hm
  have hW := key c hc
  have hcoeff : coeff n (c.subst (X * c ^ 3)) =
      ((coeff n (C.subst (X * C ^ 3)) : ℤ) : ZMod 2) := by
    rw [← hm, coeff_map]; rfl
  rw [← ZMod.intCast_eq_one_iff_odd, ← hcoeff, hW, map_add, coeff_T, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [not_isPow2_zero]
  · have hn0 : n ≠ 0 := by omega
    by_cases hp : IsPow2 n
    · simp only [hn0, if_false, if_pos hp, zero_add, true_iff]
      exact Or.inr hp
    · simp only [hn0, if_false, if_neg hp, add_zero, false_or]
      exact ⟨fun h01 => absurd h01 (by decide), fun h' => absurd h' hp⟩
