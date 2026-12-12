import OMAStatements.S_oeis_a382122
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

namespace OMA.P_oeis_a382122

open OMA.S_oeis_a382122

private lemma z2_add (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  have h : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [← two_mul, h, zero_mul]

private lemma coeff_sq_z2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
      MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f)
  rw [← h, coeff_expand]; simp only [even_iff_two_dvd]

theorem solution : type_of% @OMA.S_oeis_a382122.main := by
  intro A C hA0 hC hSum
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  let B := Ring.inverse A
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A (isUnit_iff_constantCoeff.mpr (by simp [hA0]))
  let a2 := φ A; let b2 := φ B; let c2 := φ C
  have ha2b2 : a2 * b2 = 1 := by simp [a2, b2, ← map_mul, hAB]
  have hc2_eq : c2 = 1 + X * c2 ^ 2 := by
    simpa [c2, φ] using congrArg φ hC
  have hc2_sum (n : ℕ) : coeff n c2 = ∑ k ∈ Finset.range (n + 1), coeff k (b2 ^ (n - k)) := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (hSum n)
    rw [map_sum] at h
    rw [show coeff n c2 = Int.castRingHom (ZMod 2) (coeff n C) by simp [c2, φ], ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((|coeff k (B ^ (n - k))| : ℤ) : ZMod 2) = _
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    have habs : ((|coeff k (B ^ (n - k))| : ℤ) : ZMod 2) = ((coeff k (B ^ (n - k)) : ℤ) : ZMod 2) := by
      rcases abs_choice (coeff k (B ^ (n - k))) with h | h <;> simp [h, hneg]
    rw [habs]; change Int.castRingHom (ZMod 2) (coeff k (B ^ (n - k))) = _
    dsimp only [b2, φ]; rw [← coeff_map, map_pow]
  have hgeom : (1 + X * b2) * c2 = 1 := by
    ext n
    let P := ∑ j ∈ Finset.range (n + 1), (X * b2) ^ j
    have hP (k : ℕ) (hk : k ≤ n) : coeff k c2 = coeff k P := by
      rw [hc2_sum, map_sum, ← Finset.sum_range_reflect (fun j => coeff j (b2 ^ (k - j))) (k + 1)]
      symm
      rw [Finset.sum_congr rfl fun j _ => by rw [mul_pow, coeff_X_pow_mul'],
        ← Finset.sum_filter,
        show (Finset.range (n + 1)).filter (· ≤ k) = Finset.range (k + 1) by
          ext j; simp; omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : k + 1 - 1 - j = k - j := by omega
      rw [this, show k - (k - j) = j by omega]
    have hmul : coeff n ((1 + X * b2) * c2) = coeff n ((1 + X * b2) * P) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hP p.2 (by rw [Finset.mem_antidiagonal] at hp; omega)]
    have hneg : -(X * b2) = X * b2 := by
      rw [neg_eq_iff_add_eq_zero]; exact z2_add _
    have hPmul : (1 + X * b2) * P = 1 - (X * b2) ^ (n + 1) := by
      have h1 : (1 - X * b2) * P = 1 - (X * b2) ^ (n + 1) := by rw [mul_comm, geom_sum_mul_neg]
      rwa [sub_eq_add_neg, hneg] at h1
    rw [hmul, hPmul, map_sub, mul_pow, coeff_X_pow_mul', if_neg (by omega), sub_zero]
  have hc2_inv : (1 + X * c2) * c2 = 1 := by
    calc (1 + X * c2) * c2 = c2 + X * c2 ^ 2 := by ring
      _ = (1 + X * c2 ^ 2) + X * c2 ^ 2 := by nth_rw 1 [hc2_eq]
      _ = 1 + (X * c2 ^ 2 + X * c2 ^ 2) := by ring
      _ = 1 := by rw [z2_add, add_zero]
  have h1 : 1 + X * b2 = 1 + X * c2 := by
    calc 1 + X * b2 = (1 + X * b2) * (c2 * (1 + X * c2)) := by rw [mul_comm c2, hc2_inv, mul_one]
      _ = ((1 + X * b2) * c2) * (1 + X * c2) := by ring
      _ = 1 + X * c2 := by rw [hgeom, one_mul]
  have hb2_eq_c2 : b2 = c2 := by
    have hXb : X * b2 = X * c2 := add_left_cancel h1
    ext n
    simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hXb
  have ha2_eq : a2 = 1 + X * c2 := by
    calc a2 = a2 * (c2 * (1 + X * c2)) := by rw [mul_comm c2, hc2_inv, mul_one]
      _ = (a2 * b2) * (1 + X * c2) := by rw [hb2_eq_c2]; ring
      _ = 1 + X * c2 := by rw [ha2b2, one_mul]
  let u := X * c2
  have hu_eq : u = X + u ^ 2 := by
    calc u = X * (1 + X * c2 ^ 2) := by rw [← hc2_eq]
      _ = X + u ^ 2 := by ring
  have hu_coeff : ∀ n, 0 < n → (coeff n u = 1 ↔ ∃ k, n = 2 ^ k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hcu : coeff n u = (if n = 1 then 1 else 0) + (if Even n then coeff (n / 2) u else 0) := by
        conv_lhs => rw [hu_eq]
        rw [map_add, coeff_X, coeff_sq_z2]
      rw [hcu]
      by_cases hn1 : n = 1
      · subst hn1; simp [show ¬ Even 1 by decide]; exact ⟨0, rfl⟩
      · rw [if_neg hn1, zero_add]
        by_cases hev : Even n
        · rw [if_pos hev, ih (n / 2) (by omega) (by obtain ⟨m, rfl⟩ := hev; omega)]
          constructor
          · rintro ⟨k, hk⟩; obtain ⟨m, rfl⟩ := hev; exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk; omega
            | succ k' => exact ⟨k', by rw [hk, pow_succ']; omega⟩
        · rw [if_neg hev]
          refine iff_of_false (by decide) ?_
          rintro ⟨k, rfl⟩
          cases k with
          | zero => exact hn1 rfl
          | succ k' => exact hev ⟨2 ^ k', by rw [pow_succ']; omega⟩
  intro n hn
  have hodd : Odd (coeff n A) ↔ ((coeff n A : ℤ) : ZMod 2) = 1 := by
    rw [Int.odd_iff, ← ZMod.intCast_mod]
    have : coeff n A % 2 = 0 ∨ coeff n A % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [hodd, show ((coeff n A : ℤ) : ZMod 2) = coeff n u by
    have h1 := congrArg (coeff n) ha2_eq
    simp only [a2, φ, coeff_map, map_add, coeff_one, if_neg hn.ne', zero_add] at h1
    exact h1]
  exact hu_coeff n hn

end OMA.P_oeis_a382122

theorem OMA.solution : type_of% @OMA.S_oeis_a382122.main := OMA.P_oeis_a382122.solution
