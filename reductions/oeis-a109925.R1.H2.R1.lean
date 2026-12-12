import OMAReductions.R_oeis_a109925_R1

-- Reduction oeis-a109925.R1.H2.R1 of step oeis-a109925.R1.H2
-- Credit: @para1lel
-- Power-of-two residue coverage forces divisibility by several small primes.
-- For the finite ranges, check only the remaining odd multipliers.

namespace OMA.R_oeis_a109925_R1_H2_R1

open OMA.S_oeis_a109925

private def mask (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mask p k ||| (1 <<< (2 ^ (k + 1) % p))

private theorem mask_spec (p k r : ℕ) : (mask p k).testBit r = true ↔
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ 2 ^ i % p = r := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    rw [mask, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, hik, he⟩ | he)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨k + 1, by omega, le_rfl, he⟩
    · rintro ⟨i, hi, hik, he⟩
      by_cases h : i = k + 1
      · exact Or.inr (h ▸ he)
      · exact Or.inl ⟨i, hi, by omega, he⟩

private theorem rejected {n p k : ℕ} (hp : p.Prime) (hb : 2 ^ k + p < n)
    (hm : (mask p k).testBit (n % p) = true) : n ∉ erdosSet := by
  intro hn
  obtain ⟨i, hi, hik, he⟩ := (mask_spec p k (n % p)).mp hm
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hik
  have hdiv : p ∣ n - 2 ^ i := (Nat.modEq_iff_dvd' (by omega)).mp he
  exact Nat.not_prime_of_dvd_of_lt hdiv hp.two_le (by omega) (hn.2 i hi (by omega))

private theorem forced {n p k : ℕ} (hn : n ∈ erdosSet) (hp : p.Prime)
    (hb : 2 ^ k + p < n)
    (cover : ∀ r : Fin p, r.val = 0 ∨ (mask p k).testBit r.val = true) : p ∣ n := by
  rcases cover ⟨n % p, Nat.mod_lt _ hp.pos⟩ with hz | hh
  · exact Nat.dvd_of_mod_eq_zero hz
  · exact (rejected hp hb hh hn).elim

private theorem prefixDivides {n : ℕ} (h : 4200 < n) (hn : n ∈ erdosSet) : 2145 ∣ n := by
  have h₃ := forced hn (show Nat.Prime 3 by decide) (k := 2) (by omega) (by decide +kernel)
  have h₅ := forced hn (show Nat.Prime 5 by decide) (k := 4) (by omega) (by decide +kernel)
  have h₁₁ := forced hn (show Nat.Prime 11 by decide) (k := 10) (by omega) (by decide +kernel)
  have h₁₃ := forced hn (show Nat.Prime 13 by decide) (k := 12) (by omega) (by decide +kernel)
  have h₁₅ := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h₃ h₅
  have h₁₆₅ := (show Nat.Coprime 15 11 by decide).mul_dvd_of_dvd_of_dvd h₁₅ h₁₁
  exact (show Nat.Coprime 165 13 by decide).mul_dvd_of_dvd_of_dvd h₁₆₅ h₁₃

private theorem middleDivides {n : ℕ} (h : 262163 < n) (hn : n ∈ erdosSet) : 40755 ∣ n := by
  have h₁₉ := forced hn (show Nat.Prime 19 by decide) (k := 18) (by omega) (by decide +kernel)
  exact (show Nat.Coprime 2145 19 by decide).mul_dvd_of_dvd_of_dvd (prefixDivides (by omega) hn) h₁₉

private theorem tailDivides {n : ℕ} (h : 268435485 < n) (hn : n ∈ erdosSet) : 1181895 ∣ n := by
  have h₂₉ := forced hn (show Nat.Prime 29 by decide) (k := 28) (by omega) (by decide +kernel)
  exact (show Nat.Coprime 40755 29 by decide).mul_dvd_of_dvd_of_dvd (middleDivides (by omega) hn) h₂₉

private def primes : List ℕ := [7, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 89]

private theorem primes_spec : primes.all (fun p => decide (p.Prime ∧ p ≤ 100)) = true := by
  decide +kernel

private def check (k modulus start count : ℕ) : Bool :=
  let rows := primes.map (fun p => (p, mask p k))
  (List.range count).all fun offset =>
    let n := modulus * (2 * (start + offset) + 1)
    rows.any fun (p, table) => table.testBit (n % p)

private theorem check_spec {k modulus start count n : ℕ} (hcheck : check k modulus start count = true)
    (hd : modulus ∣ n) (he : n % 2 = 1)
    (hlo : modulus * (2 * start + 1) ≤ n) (hhi : n < modulus * (2 * (start + count) + 1))
    (hk : 2 ^ k + 100 < n) : n ∉ erdosSet := by
  obtain ⟨t, ht⟩ := hd
  have hm : 0 < modulus := by
    by_contra! h0
    have h0' : modulus = 0 := by omega
    simp [h0'] at ht
    omega
  have htodd : t % 2 = 1 := by
    rw [ht, Nat.mul_mod] at he
    have hmod : modulus % 2 = 0 ∨ modulus % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] at he
    exact he
  let i := (t - 1) / 2
  have hti : t = 2 * i + 1 := by omega
  have hstart : start ≤ i := by
    have hh : 2 * start + 1 ≤ t := (Nat.le_of_mul_le_mul_left (ht ▸ hlo) hm)
    omega
  have hcount : i - start < count := by
    have hh : t < 2 * (start + count) + 1 := (Nat.lt_of_mul_lt_mul_left (ht ▸ hhi))
    omega
  have hn : n = modulus * (2 * (start + (i - start)) + 1) := by
    rw [ht, show start + (i - start) = i by omega, ← hti]
  have hrow := List.all_eq_true.mp hcheck (i - start) (List.mem_range.mpr hcount)
  obtain ⟨⟨p, table⟩, hmem, hhit⟩ := List.any_eq_true.mp hrow
  obtain ⟨p', hp, hrow⟩ := List.mem_map.mp hmem
  cases hrow
  have hpp : p.Prime ∧ p ≤ 100 := of_decide_eq_true (List.all_eq_true.mp primes_spec _ hp)
  exact rejected hpp.1 (by omega) (hn.symm ▸ hhit)

private theorem check_small : check 12 2145 1 60 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check_middle : check 17 40755 3 3290 = true := by decide +kernel

/-- Every odd integer in the checked interval has a composite power-of-two difference. -/
theorem bounded_exclusion {n : ℕ} (hn : 4200 < n) (he : n % 2 = 1)
    (hb : n ≤ 268435485) : n ∉ erdosSet := by
  intro hgood
  by_cases h : n ≤ 262163
  · have hd := prefixDivides hn hgood
    have hlo : 6435 ≤ n := by
      obtain ⟨t, htn⟩ := hd
      have ht : t ≠ 2 := by rintro rfl; omega
      omega
    exact check_spec (k := 12) (start := 1) (count := 60) check_small hd he hlo (by omega)
      (by omega) hgood
  · have hd := middleDivides (by omega) hgood
    have hlo : 285285 ≤ n := by
      obtain ⟨t, htn⟩ := hd
      have ht : 7 ≤ t := by
        by_contra! ht
        have hnle : n ≤ 244530 := htn.symm ▸ Nat.mul_le_mul_left 40755 (Nat.le_of_lt_succ ht)
        exact h (hnle.trans (by decide))
      exact htn.symm ▸ Nat.mul_le_mul_left 40755 ht
    exact check_spec (k := 17) (start := 3) (count := 3290) check_middle hd he hlo
      (hb.trans_lt (by decide)) ((by decide : 2 ^ 17 + 100 ≤ 262163).trans_lt (Nat.lt_of_not_ge h)) hgood

/-- The remaining multiples of the forced modulus that are divisible by seven. -/
def H1 : Prop := ∀ n : ℕ, 268435485 < n → n % 2 = 1 → 1181895 ∣ n → n % 7 = 0 →
  n ∉ erdosSet

/-- The remaining nonzero residues modulo seven that the powers of two miss. -/
def H2 : Prop := ∀ n : ℕ, 268435485 < n → n % 2 = 1 → 1181895 ∣ n →
  (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) → n ∉ erdosSet

theorem main : H1 → H2 → OMA.R_oeis_a109925_R1.H2 := by
  intro h₁ h₂ n hn he _ hgood
  by_cases hb : n ≤ 268435485
  · exact bounded_exclusion hn he hb hgood
  have htail : 268435485 < n := Nat.lt_of_not_ge hb
  have hd := tailDivides htail hgood
  have cases7 : ∀ r : Fin 7, r.val = 0 ∨ (r.val = 3 ∨ r.val = 5 ∨ r.val = 6) ∨
      (mask 7 3).testBit r.val = true := by decide +kernel
  rcases cases7 ⟨n % 7, Nat.mod_lt _ (by decide)⟩ with h0 | hr | hhit
  · exact h₁ n htail he hd h0 hgood
  · exact h₂ n htail he hd hr hgood
  · exact rejected (show Nat.Prime 7 by decide)
      ((by decide : 2 ^ 3 + 7 ≤ 268435485).trans_lt htail) hhit hgood

end OMA.R_oeis_a109925_R1_H2_R1
