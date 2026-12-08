import OMAReductions.R_oeis_a289111_R1

/-! `m = 444813635232` is even, and for every `k ≥ 1` both `|m - 2^k + 1|` and `|m - 2^k - 1|`
are composite. Covering argument modulo `2^48 - 1 = 3^2 * 5 * 7 * 13 * 17 * 97 * 241 * 257 * 673`:
for each residue `r = k % 48` some prime `p` from `{3, 5, 7, 13, 17, 97, 257}` divides
`m + 1 - 2^r`, and some prime from `{3, 5, 13, 17, 241, 257, 673}` divides `m - 1 - 2^r`
(both tables are checked by `decide`). Since `2^48 - 1` divides `2^k - 2^r`, the same prime
divides `m + 1 - 2^k` (resp. `m - 1 - 2^k`). Both absolute values are at least `674` (compare
`2^k` with `2^38` and `2^39`), so the prime is a proper divisor greater than `1`. -/

namespace OMA.Sol_oeis_a289111
open OMA.S_oeis_a289111

/-- Covering table for `m + 1 - 2^r`. -/
theorem table1 : ∀ r < 48, ∃ p ∈ ([3, 5, 7, 13, 17, 97, 257] : List ℕ),
    3 ≤ p ∧ p ≤ 673 ∧ 1 % p = 2 ^ 48 % p ∧ 2 ^ r % p = 444813635233 % p := by
  decide

/-- Covering table for `m - 1 - 2^r`. -/
theorem table2 : ∀ r < 48, ∃ p ∈ ([3, 5, 13, 17, 241, 257, 673] : List ℕ),
    3 ≤ p ∧ p ≤ 673 ∧ 1 % p = 2 ^ 48 % p ∧ 2 ^ r % p = 444813635231 % p := by
  decide

theorem pow_dvd (k : ℕ) : ((2 : ℤ) ^ 48 - 1) ∣ (2 : ℤ) ^ k - 2 ^ (k % 48) := by
  have h2 : (2 : ℤ) ^ k = 2 ^ (k % 48) * ((2 : ℤ) ^ 48) ^ (k / 48) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have e : (2 : ℤ) ^ k - 2 ^ (k % 48) = 2 ^ (k % 48) * (((2 : ℤ) ^ 48) ^ (k / 48) - 1) := by
    rw [h2]; ring
  rw [e]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ _) _

theorem dvd_of_table {p c k : ℕ} (h48 : 1 % p = 2 ^ 48 % p) (hr : 2 ^ (k % 48) % p = c % p) :
    (p : ℤ) ∣ (c : ℤ) - 2 ^ k := by
  have hA : (p : ℤ) ∣ (2 : ℤ) ^ 48 - 1 := by
    have h := Nat.modEq_iff_dvd.mp h48
    exact_mod_cast h
  have hB : (p : ℤ) ∣ (c : ℤ) - 2 ^ (k % 48) := by
    have h := Nat.modEq_iff_dvd.mp hr
    exact_mod_cast h
  have hC := dvd_sub hB (hA.trans (pow_dvd k))
  have e : (c : ℤ) - 2 ^ k = (c : ℤ) - 2 ^ (k % 48) - ((2 : ℤ) ^ k - 2 ^ (k % 48)) := by ring
  rw [e]
  exact hC

theorem composite_of_dvd {x : ℤ} {p : ℕ} (hp3 : 3 ≤ p) (hp : p ≤ 673) (hdvd : (p : ℤ) ∣ x)
    (hx : 674 ≤ x.natAbs) : Composite x.natAbs := by
  refine ⟨by omega, fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd p (Int.ofNat_dvd_left.mp hdvd) with h | h <;> omega

theorem size1 (k : ℕ) : 674 ≤ Int.natAbs (((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k + 1) := by
  rcases lt_or_ge k 39 with hk | hk
  · have h : (2 : ℤ) ^ k ≤ 274877906944 :=
      calc (2 : ℤ) ^ k ≤ 2 ^ 38 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 274877906944 := by norm_num
    omega
  · have h : (549755813888 : ℤ) ≤ 2 ^ k :=
      calc (549755813888 : ℤ) = 2 ^ 39 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    omega

theorem size2 (k : ℕ) : 674 ≤ Int.natAbs (((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k - 1) := by
  rcases lt_or_ge k 39 with hk | hk
  · have h : (2 : ℤ) ^ k ≤ 274877906944 :=
      calc (2 : ℤ) ^ k ≤ 2 ^ 38 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 274877906944 := by norm_num
    omega
  · have h : (549755813888 : ℤ) ≤ 2 ^ k :=
      calc (549755813888 : ℤ) = 2 ^ 39 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    omega

theorem comp1 (k : ℕ) : Composite (Int.natAbs (((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k + 1)) := by
  obtain ⟨p, -, hp3, hp673, h48, hr⟩ := table1 (k % 48) (Nat.mod_lt _ (by norm_num))
  refine composite_of_dvd hp3 hp673 ?_ (size1 k)
  have h := dvd_of_table (c := 444813635233) h48 hr
  have e : ((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k + 1 = ((444813635233 : ℕ) : ℤ) - 2 ^ k := by
    omega
  rw [e]
  exact h

theorem comp2 (k : ℕ) : Composite (Int.natAbs (((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k - 1)) := by
  obtain ⟨p, -, hp3, hp673, h48, hr⟩ := table2 (k % 48) (Nat.mod_lt _ (by norm_num))
  refine composite_of_dvd hp3 hp673 ?_ (size2 k)
  have h := dvd_of_table (c := 444813635231) h48 hr
  have e : ((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k - 1 = ((444813635231 : ℕ) : ℤ) - 2 ^ k := by
    omega
  rw [e]
  exact h

end OMA.Sol_oeis_a289111

open OMA.S_oeis_a289111 OMA.Sol_oeis_a289111 in
theorem OMA.solution : OMA.R_oeis_a289111_R1.H1 := by
  show goodEven 444813635232
  exact ⟨⟨222406817616, by norm_num⟩, fun k _ => ⟨comp1 k, comp2 k⟩⟩
