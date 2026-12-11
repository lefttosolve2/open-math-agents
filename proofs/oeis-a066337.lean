import OMAStatements.S_oeis_a066337

-- The recurrence follows by extracting coefficients from the generating function.
-- Credit: @Chengrui2022

namespace A066337Proof

open OMA.S_oeis_a066337 PowerSeries

private def offset (r : ℕ) : ℕ := if r = 15 then 1 else 0

private def representative : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 2
  | 2 => some 5
  | 3 => some 4
  | 4 => some 6
  | 5 => some 9
  | 6 => some 8
  | 7 => some 10
  | 8 => some 13
  | 9 => some 12
  | 10 => some 14
  | 15 => some 1
  | _ => none

private def target (r : ℕ) : ℤ := (r : ℤ) - 16 * (offset r : ℤ)

private theorem low_range : ∀ s : Fin 16, -1 ≤ low s.val ∧ low s.val ≤ 10 := by
  decide

private theorem representative_spec :
    ∀ r s : Fin 16, representative r.val = some s.val → low s.val = target r.val := by
  decide

private theorem representative_min :
    ∀ r s : Fin 16, low s.val = target r.val →
      (representative r.val).getD 16 ≤ s.val := by
  decide

private theorem representative_lt :
    ∀ r : Fin 16, (representative r.val).getD 0 < 16 := by
  decide

private def closedForm (n : ℕ) : ℤ :=
  match representative (n % 16) with
  | some s => (16 * (n / 16 + offset (n % 16)) + s : ℕ)
  | none => -1

private theorem preimage_parts {m n : ℕ} (h : value m = n) :
    m / 16 = n / 16 + offset (n % 16) ∧ low (m % 16) = target (n % 16) := by
  have hm := low_range ⟨m % 16, Nat.mod_lt _ (by decide)⟩
  change -1 ≤ low (m % 16) ∧ low (m % 16) ≤ 10 at hm
  unfold value at h
  unfold target offset
  split <;> omega

private theorem a_eq (n : ℕ) : a n = closedForm n := by
  classical
  let r : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
  unfold closedForm
  change a n = match representative r.val with
    | some s => (16 * (n / 16 + offset r.val) + s : ℕ)
    | none => -1
  cases hr : representative r.val with
  | none =>
    have hn : ¬ ∃ m, value m = (n : ℤ) := by
      rintro ⟨m, hm⟩
      have hmin := representative_min r ⟨m % 16, Nat.mod_lt _ (by decide)⟩ (preimage_parts hm).2
      simp only [hr, Option.getD_none] at hmin
      change 16 ≤ m % 16 at hmin
      omega
    simp [a, hn]
  | some s =>
    have hslt : s < 16 := by simpa [hr] using representative_lt r
    have hslow : low s = target r.val := representative_spec r ⟨s, hslt⟩ hr
    let m := 16 * (n / 16 + offset r.val) + s
    have hd : m / 16 = n / 16 + offset r.val := by dsimp [m]; omega
    have hmod : m % 16 = s := by dsimp [m]; omega
    have hm : value m = n := by
      rw [value, hd, hmod, hslow]
      dsimp [target, r]
      omega
    have he : ∃ k, value k = (n : ℤ) := ⟨m, hm⟩
    have hfind : Nat.find he = m := by
      apply le_antisymm (Nat.find_min' he hm)
      have hk := preimage_parts (Nat.find_spec he)
      have hmin := representative_min r
        ⟨Nat.find he % 16, Nat.mod_lt _ (by decide)⟩ hk.2
      simp only [hr, Option.getD_some] at hmin
      obtain ⟨hkq, _⟩ := hk
      dsimp [m, r] at *
      omega
    simp [a, he, hfind, m]

private theorem secondDifference {n : ℕ} (hn : 32 ≤ n) :
    closedForm n - 2 * closedForm (n - 16) + closedForm (n - 32) = 0 := by
  have hm₁ : (n - 16) % 16 = n % 16 := by omega
  have hm₂ : (n - 32) % 16 = n % 16 := by omega
  unfold closedForm
  rw [hm₁, hm₂]
  cases representative (n % 16) with
  | none => norm_num
  | some s => simp; omega

private theorem expandedNumerator :
    ((1 + X) * (1 + X ^ 2) : PowerSeries ℤ) * numerator =
      2 * X + 5 * X^2 + 4 * X^3 + 6 * X^4 + 9 * X^5 + 8 * X^6 +
      10 * X^7 + 13 * X^8 + 12 * X^9 + 14 * X^10 -
      X^11 - X^12 - X^13 - X^14 + 17 * X^15 + 16 * X^16 +
      14 * X^17 + 11 * X^18 + 12 * X^19 + 10 * X^20 + 7 * X^21 +
      8 * X^22 + 6 * X^23 + 3 * X^24 + 4 * X^25 + 2 * X^26 +
      X^27 + X^28 + X^29 + X^30 - X^31 := by
  unfold numerator
  ring

private theorem coeff_numeral_mul (n k : ℕ) [k.AtLeastTwo] (s : PowerSeries ℤ) :
    coeff n ((ofNat(k) : PowerSeries ℤ) * s) = (ofNat(k) : ℤ) * coeff n s := by
  rw [← map_ofNat (PowerSeries.C (R := ℤ)) k, coeff_C_mul]

private theorem proveGF : generatingFunction := by
  change denominator * PowerSeries.mk a = numerator
  have hfactor : ((1 + X) * (1 + X ^ 2) : PowerSeries ℤ) * denominator =
      1 - 2 * X ^ 16 + X ^ 32 := by
    unfold denominator
    ring
  have hne : ((1 + X) * (1 + X ^ 2) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff (R := ℤ) 0) h
    norm_num [map_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_X] at h0
  apply mul_left_cancel₀ hne
  rw [← mul_assoc, hfactor, expandedNumerator]
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_mk,
    coeff_numeral_mul, coeff_X_pow_mul']
  by_cases hn : 32 ≤ n
  · have h (k : ℕ) (hk : k < 32) : n ≠ k := by omega
    simp [coeff_X_pow, coeff_X, h, show 16 ≤ n by omega, hn, a_eq]
    exact secondDifference hn
  · interval_cases n <;> norm_num [coeff_X_pow, coeff_X, a_eq, closedForm, representative, offset]

private theorem proveRec : recurrence := by
  intro n hn
  have hden : denominator =
      1 + X^4 + X^8 + X^12 + X^17 + X^21 + X^25 + X^29 -
      (X^1 + X^5 + X^9 + X^13 + X^16 + X^20 + X^24 + X^28) := by
    unfold denominator
    ring
  have hnum : coeff n numerator = 0 := by
    unfold numerator
    nth_rw 1 [← pow_one (X : PowerSeries ℤ)]
    rw [coeff_X_pow_mul', if_pos (by omega : 1 ≤ n)]
    have h (k : ℕ) (hk : k ≤ 27) : n - 1 ≠ k := by omega
    simp [map_neg, coeff_X_pow, coeff_numeral_mul, coeff_X, h]
    rw [← map_ofNat (C (R := ℤ)) 2, coeff_C_of_ne_zero (show n - 1 ≠ 0 by omega)]
  have hc := congrArg (coeff (R := ℤ) n) proveGF
  change coeff n (denominator * PowerSeries.mk a) = coeff n numerator at hc
  rw [hden, hnum] at hc
  have h (k : ℕ) (hk : k ≤ 29) : k ≤ n := by omega
  have hshift : coeff n (X * PowerSeries.mk a) = a (n - 1) := by
    simpa [h] using (coeff_X_pow_mul' (PowerSeries.mk a) 1 n)
  simp [add_mul, sub_mul, coeff_X_pow_mul', h, coeff_mk, hshift] at hc
  omega

end A066337Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a066337.main :=
  ⟨A066337Proof.proveRec, A066337Proof.proveGF⟩

