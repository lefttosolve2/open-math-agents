import OMAStatements.S_oeis_a390380

-- Reduction oeis-a390380.R1 of A390380: Integers k which cannot be written in the form x^2 + y^2 - z^2, where x, y, z are integers and x^2, y^2, z^2 <= k.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A390380 via square-root residue classes

For every integer `k > 6563` with `a = Nat.sqrt k.toNat` (so `a ≥ 81` and `a^2 ≤ k < (a + 1)^2`),
we prove directly that `k ∉ exceptions` in 5/6 of all cases:
* If `k - a^2` is odd, then `k - a^2 = 2b + 1 = (b + 1)^2 - b^2` with `b + 1 ≤ a`.
* If `4 ∣ (k - a^2)`, then either `k = a^2` or `k - a^2 = 4(b + 1) = (b + 2)^2 - b^2` with
  `b + 2 ≤ a`.
* If `k - a^2 ≡ 2 (mod 4)` and `3 ∣ (k - (a - 1)^2)`, then `k - (a - 1)^2 = 3q` with `q` odd and
  `q ≥ 3`, giving `(a - 1)^2 + ((q + 3)/2)^2 - ((q - 3)/2)^2 = k` with `(q + 3)/2 ≤ a`.

This reduces the conjecture to:
* `H1`: the finite verification `(6563 : ℤ) ∈ exceptions`.
* `H2`: remaining `k > 6563` with `Nat.sqrt k` even, `k - a^2 ≡ 2 (mod 4)`, and `¬ 3 ∣ (k - (a - 1)^2)`.
* `H3`: remaining `k > 6563` with `Nat.sqrt k` odd, `k - a^2 ≡ 2 (mod 4)`, and `¬ 3 ∣ (k - (a - 1)^2)`.
-/

namespace OMA.R_oeis_a390380_R1

open OMA.S_oeis_a390380

/-- The finite verification that `6563` has no bounded representation `x^2 + y^2 - z^2 = 6563`. -/
def H1 : Prop := (6563 : ℤ) ∈ exceptions

/-- Remaining `k > 6563` with `a = Nat.sqrt k` even, `k - a^2 ≡ 2 (mod 4)`, and `¬ 3 ∣ (k - (a - 1)^2)`. -/
def H2 : Prop := ∀ k : ℕ, 6563 < k →
    Even (Nat.sqrt k) → (k - (Nat.sqrt k) ^ 2) % 4 = 2 →
    (k - (Nat.sqrt k - 1) ^ 2) % 3 ≠ 0 →
    (k : ℤ) ∉ exceptions

/-- Remaining `k > 6563` with `a = Nat.sqrt k` odd, `k - a^2 ≡ 2 (mod 4)`, and `¬ 3 ∣ (k - (a - 1)^2)`. -/
def H3 : Prop := ∀ k : ℕ, 6563 < k →
    Odd (Nat.sqrt k) → (k - (Nat.sqrt k) ^ 2) % 4 = 2 →
    (k - (Nat.sqrt k - 1) ^ 2) % 3 ≠ 0 →
    (k : ℤ) ∉ exceptions

lemma not_mem_of_nat_rep {k x y z : ℕ}
    (hx : x ^ 2 ≤ k) (hy : y ^ 2 ≤ k) (hz : z ^ 2 ≤ k)
    (heq : x ^ 2 + y ^ 2 = k + z ^ 2) : (k : ℤ) ∉ exceptions := by
  intro hmem
  apply hmem
  refine ⟨(x : ℤ), (y : ℤ), (z : ℤ), ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hx
  · exact_mod_cast hy
  · exact_mod_cast hz
  · have h1 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (k : ℤ) + (z : ℤ) ^ 2 := by exact_mod_cast heq
    linarith

lemma not_mem_of_odd_rem {k : ℕ} (hodd : (k - (Nat.sqrt k) ^ 2) % 2 = 1) :
    (k : ℤ) ∉ exceptions := by
  set a := Nat.sqrt k
  have ha_le : a ^ 2 ≤ k := Nat.sqrt_le' k
  have ha_lt : k < (a + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  set b := (k - a ^ 2 - 1) / 2
  have hb_eq : k - a ^ 2 = 2 * b + 1 := by omega
  have hba : b + 1 ≤ a := by omega
  apply not_mem_of_nat_rep (x := a) (y := b + 1) (z := b) ha_le
  · exact le_trans (Nat.pow_le_pow_left hba 2) ha_le
  · exact le_trans (Nat.pow_le_pow_left (by omega : b ≤ a) 2) ha_le
  · zify [ha_le] at hb_eq ⊢
    nlinarith

lemma not_mem_of_four_dvd_rem {k : ℕ}
    (h4 : (k - (Nat.sqrt k) ^ 2) % 4 = 0) : (k : ℤ) ∉ exceptions := by
  set a := Nat.sqrt k
  have ha_le : a ^ 2 ≤ k := Nat.sqrt_le' k
  have ha_lt : k < (a + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  by_cases h0 : k = a ^ 2
  · exact not_mem_of_nat_rep (x := a) (y := 0) (z := 0) ha_le (by omega) (by omega) (by omega)
  · set b := (k - a ^ 2) / 4 - 1
    have hb_eq : k - a ^ 2 = 4 * b + 4 := by omega
    have hba : b + 2 ≤ a := by omega
    apply not_mem_of_nat_rep (x := a) (y := b + 2) (z := b) ha_le
    · exact le_trans (Nat.pow_le_pow_left hba 2) ha_le
    · exact le_trans (Nat.pow_le_pow_left (by omega : b ≤ a) 2) ha_le
    · zify [ha_le] at hb_eq ⊢
      nlinarith

lemma not_mem_of_three_dvd_prev {k : ℕ} (ha5 : 5 ≤ Nat.sqrt k)
    (h2 : (k - (Nat.sqrt k) ^ 2) % 4 = 2)
    (h3 : (k - (Nat.sqrt k - 1) ^ 2) % 3 = 0) : (k : ℤ) ∉ exceptions := by
  set a := Nat.sqrt k
  have ha_le : a ^ 2 ≤ k := Nat.sqrt_le' k
  have ha_lt : k < (a + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  have hprev_le : (a - 1) ^ 2 ≤ k := le_trans (Nat.pow_le_pow_left (by omega) 2) ha_le
  set m := k - (a - 1) ^ 2
  have hm_eq : m = k - a ^ 2 + (2 * a - 1) := by
    have : (a - 1) ^ 2 + (2 * a - 1) = a ^ 2 := by
      zify [show 1 ≤ a by omega, show 1 ≤ 2 * a by omega]
      ring
    omega
  have hm_odd : m % 2 = 1 := by omega
  set q := m / 3
  have hmq : m = 3 * q := by omega
  have hq_odd : q % 2 = 1 := by omega
  have hq_ge3 : 3 ≤ q := by omega
  set y := (q + 3) / 2
  set z := (q - 3) / 2
  have hy_eq : 2 * y = q + 3 := by omega
  have hz_eq : 2 * z = q - 3 := by omega
  have hya : y ≤ a := by omega
  apply not_mem_of_nat_rep (x := a - 1) (y := y) (z := z) hprev_le
  · exact le_trans (Nat.pow_le_pow_left hya 2) ha_le
  · exact le_trans (Nat.pow_le_pow_left (by omega : z ≤ a) 2) ha_le
  · have hdiff : y ^ 2 = z ^ 2 + 3 * q := by
      zify [hq_ge3] at hy_eq hz_eq ⊢
      nlinarith
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390380.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  intro k hk
  by_contra hgt
  push Not at hgt
  have hkpos : 0 ≤ k := by omega
  lift k to ℕ using hkpos
  have hk6563 : 6563 < k := by exact_mod_cast hgt
  have ha81 : 81 ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt]
    omega
  by_cases hodd : (k - (Nat.sqrt k) ^ 2) % 2 = 1
  · exact not_mem_of_odd_rem hodd hk
  · by_cases h4 : (k - (Nat.sqrt k) ^ 2) % 4 = 0
    · exact not_mem_of_four_dvd_rem h4 hk
    · have h2mod : (k - (Nat.sqrt k) ^ 2) % 4 = 2 := by omega
      by_cases h3m : (k - (Nat.sqrt k - 1) ^ 2) % 3 = 0
      · exact not_mem_of_three_dvd_prev (by omega) h2mod h3m hk
      · rcases Nat.even_or_odd (Nat.sqrt k) with hev | hod
        · exact h2 k hk6563 hev h2mod h3m hk
        · exact h3 k hk6563 hod h2mod h3m hk

end OMA.R_oeis_a390380_R1
