import OMAStatements.S_oeis_a363560
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

namespace OeisA363560Proof

open OMA.S_oeis_a363560

private lemma cancel_unit (U F G : PowerSeries (ZMod 3))
    (hU0 : coeff 0 U = 1) (h : U * F = U * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (coeff n) h
    rw [coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j F),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j G)] at hn
    simp only [Finset.sum_range_succ', Nat.sub_zero, hU0, one_mul] at hn
    have ht : ∑ k ∈ Finset.range n, coeff (k + 1) U * coeff (n - (k + 1)) F =
        ∑ k ∈ Finset.range n, coeff (k + 1) U * coeff (n - (k + 1)) G :=
      Finset.sum_congr rfl fun k hk => by rw [ih _ (by rw [Finset.mem_range] at hk; omega)]
    rw [ht] at hn
    exact add_left_cancel hn

private lemma main_proof {A : PowerSeries ℤ} (hA : IsA363560 A)
    {n : ℕ} (hn : 0 < n) (hmod7 : n % 7 ≠ 1) : coeff n A ≡ 0 [ZMOD 3] := by
  let B : PowerSeries ℤ := mk fun k => coeff (k + 1) A
  have hAB : A = 1 + X * B := by ext k; cases k <;> simp [B, hA.1]
  have hB0 : coeff 0 B = 1 := by
    have h1 := congrArg (coeff 1) hA.2
    have hL : A ^ 3 = 1 + X * (3 * B + 3 * X * B ^ 2 + X ^ 2 * B ^ 3) := by rw [hAB]; ring
    rw [hL] at h1
    have hA0 : constantCoeff A = 1 := by simpa [coeff_zero_eq_constantCoeff] using hA.1
    simp only [map_add, coeff_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add,
      coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_ofNat,
      constantCoeff_X, zero_mul, mul_zero, add_zero, hA0] at h1
    rw [coeff_zero_eq_constantCoeff]; omega
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 3) := map (Int.castRingHom (ZMod 3))
  let Z : PowerSeries (ZMod 3) := φ B
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    change C (3 : ZMod 3) = 0; simp [show (3 : ZMod 3) = 0 by decide]
  have hZeq : Z = 1 + X ^ 7 * Z ^ 7 := by
    have hφ : (1 + X * Z) ^ 3 = 1 + X * ((1 + X * Z) + (1 + X * Z) ^ 2 + (1 + X * Z) ^ 9) := by
      have h := congrArg φ hA.2
      simp only [map_pow, map_add, map_one, map_mul] at h
      simpa [φ, Z, hAB, map_X] using h
    have hcube : ∀ f : PowerSeries (ZMod 3), (1 + f) ^ 3 = 1 + f ^ 3 := fun f => by
      calc (1 + f) ^ 3 = 1 + f ^ 3 + 3 * (f + f ^ 2) := by ring
        _ = 1 + f ^ 3 := by rw [h3, zero_mul, add_zero]
    have hpow9 : (1 + X * Z) ^ 9 = 1 + (X * Z) ^ 9 := by
      rw [show (1 + X * Z) ^ 9 = ((1 + X * Z) ^ 3) ^ 3 by ring, hcube, hcube]; ring
    rw [hcube, hpow9] at hφ
    have hsum : (1 + X * Z) + (1 + X * Z) ^ 2 + (1 + (X * Z) ^ 9) = (X * Z) ^ 2 + (X * Z) ^ 9 := by
      calc _ = (X * Z) ^ 2 + (X * Z) ^ 9 + 3 * (1 + X * Z) := by ring
        _ = _ := by rw [h3, zero_mul, add_zero]
    rw [hsum] at hφ
    have hX3 : X ^ 3 * (Z ^ 2 * Z) = X ^ 3 * (Z ^ 2 * (1 + X ^ 7 * Z ^ 7)) := by
      calc X ^ 3 * (Z ^ 2 * Z) = (X * Z) ^ 3 := by ring
        _ = X * ((X * Z) ^ 2 + (X * Z) ^ 9) := add_left_cancel hφ
        _ = _ := by ring
    refine cancel_unit (Z ^ 2) _ _ ?_ (by ext k; simpa [coeff_X_pow_mul] using congrArg (coeff (k + 3)) hX3)
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff]; simp [Z, φ, hB0]
  have hpow : ∀ {N}, (∀ j < N, ¬7 ∣ j → coeff j Z = 0) →
      ∀ r m, m < N → ¬7 ∣ m → coeff m (Z ^ r) = 0 := by
    intro N hZ r; induction r with
    | zero => intro m _ hm; simp [coeff_one, show m ≠ 0 by rintro rfl; exact hm (dvd_zero 7)]
    | succ r ih =>
      intro m hm hnd
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
      have hij' : i + j = m := Finset.mem_antidiagonal.mp hij
      by_cases hi : 7 ∣ i
      · rw [hZ j (by omega) fun hj => hnd (hij' ▸ dvd_add hi hj), mul_zero]
      · rw [ih i (by omega) hi, zero_mul]
  have hZ0 : ∀ m, ¬7 ∣ m → coeff m Z = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hnd
      rw [hZeq, map_add, coeff_one, if_neg (by rintro rfl; exact hnd (dvd_zero 7)), zero_add,
        coeff_X_pow_mul']
      split_ifs with h7
      · exact hpow ih 7 (m - 7) (by omega) (by omega)
      · rfl
  change coeff n A ≡ 0 [ZMOD ((3 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  simpa [Z, φ, B, show n - 1 + 1 = n by omega] using hZ0 (n - 1) (by omega)

end OeisA363560Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363560.main :=
  fun _ hA _ hn hmod7 => OeisA363560Proof.main_proof hA hn hmod7
