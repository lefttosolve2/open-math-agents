import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1

-- Reduction OeisA215926.conjecture_2.R1.H1.R1.H2.R1 of step OeisA215926.conjecture_2.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H2_R1

open Finset ArithmeticFunction

private def fastSigmaSquare (b : ℕ) : ℕ :=
  let ps := b.primeFactorsList
  (ps.dedup.map fun p => ∑ i ∈ Finset.range (2 * ps.count p + 1), p ^ i).prod

private theorem sigmaSquare_eq {b : ℕ} (hb : b ≠ 0) : sigma 1 (b ^ 2) = fastSigmaSquare b := by
  have hps : b.primeFactors = b.primeFactorsList.dedup.toFinset := by
    ext p
    change p ∈ b.primeFactorsList.toFinset ↔ p ∈ b.primeFactorsList.dedup.toFinset
    simp only [List.mem_toFinset, List.mem_dedup]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hb),
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0), hps, List.prod_toFinset _ (List.nodup_dedup _)]
  simp only [Nat.mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    fastSigmaSquare, Nat.primeFactorsList_count_eq]

private def extra (b : ℕ) : ℕ := sigma 1 (b ^ 2) - b ^ 2

private def quotient (b : ℕ) : ℕ := (sigma 1 (b ^ 2) - 1) / extra b

private def ExactQuotient (b : ℕ) : Prop :=
  extra b ∣ sigma 1 (b ^ 2) - 1 ∧ 4 ≤ quotient b ∧
    quotient b < b ∧ quotient b = 2 ^ (quotient b).log2

private def checkRoot (b : ℕ) : Prop :=
  let s := fastSigmaSquare b
  let d := s - b ^ 2
  let N := (s - 1) / d
  (s - 1) % d ≠ 0 ∨ N < 4 ∨ N ≠ 2 ^ N.log2

private instance (b : ℕ) : Decidable (checkRoot b) := by
  unfold checkRoot
  infer_instance

private def checkBlock (j : ℕ) : Prop :=
  ∀ i : Fin 128, checkRoot (257 + 2 * (128 * j + i.val))

private instance (j : ℕ) : Decidable (checkBlock j) := by
  unfold checkBlock
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem checkedBlocks : ∀ j : Fin 127, checkBlock j.val := by
  decide +kernel

private theorem noSmallRoot {b : ℕ} (ho : Odd b) (hlo : 257 ≤ b) (hhi : b ≤ 32767) :
    ¬ ExactQuotient b := by
  intro he
  obtain ⟨t, ht⟩ := ho
  let index := (b - 257) / 2
  have hindex : index < 16256 := by dsimp [index]; omega
  let j : Fin 127 := ⟨index / 128, by omega⟩
  let i : Fin 128 := ⟨index % 128, by omega⟩
  have hval : 257 + 2 * (128 * j.val + i.val) = b := by dsimp [j, i, index]; omega
  have hc := checkedBlocks j i
  rw [hval] at hc
  have hs := sigmaSquare_eq (by omega : b ≠ 0)
  rcases hc with hm | hl | hp
  · apply hm
    simpa only [extra, hs] using Nat.mod_eq_zero_of_dvd he.1
  · exact (Nat.not_lt_of_ge he.2.1) (by simpa only [quotient, extra, hs] using hl)
  · apply hp
    simpa only [quotient, extra, hs] using he.2.2.2

private theorem properDivisor_extra {b t : ℕ} (hb : 0 < b) (ht : t < b ^ 2)
    (hdiv : t ∣ b ^ 2) : t ≤ extra b := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
  have hsub : ({t, b ^ 2} : Finset ℕ) ⊆ (b ^ 2).divisors := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hdiv, hb2⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hb2⟩
  have hsum := Finset.sum_le_sum_of_subset (f := fun n : ℕ => n) hsub
  rw [sum_pair ht.ne, ← sigma_one_apply] at hsum
  unfold extra
  omega

private theorem primeAboveQuotient {b : ℕ} (ho : Odd b) (he : ExactQuotient b) :
    ∀ p : ℕ, p.Prime → p ∣ b → quotient b < p := by
  intro p hp hpb
  obtain ⟨k, hbk⟩ := hpb
  have hb := ho.pos
  have hk : 0 < k := by
    by_contra! hz
    have hzero : k = 0 := by omega
    simp [hzero] at hbk
    omega
  have hb2 : p * (p * k ^ 2) = b ^ 2 := by rw [hbk]; ring
  have hpd : p * k ^ 2 ∣ b ^ 2 := ⟨p, by rw [← hb2]; ring⟩
  have hpkn : p * k ^ 2 < b ^ 2 := by
    have hm := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hp.pos (pow_pos hk 2))
    simpa only [one_mul, hb2] using hm
  have hsmall := properDivisor_extra hb hpkn hpd
  let N := quotient b
  let d := extra b
  have hdiv : N * d = sigma 1 (b ^ 2) - 1 := Nat.div_mul_cancel he.1
  have hs : b ^ 2 ≤ sigma 1 (b ^ 2) := by
    unfold extra at hsmall
    have hpos : 0 < p * k ^ 2 := Nat.mul_pos hp.pos (pow_pos hk 2)
    omega
  have hN : 4 ≤ N := he.2.1
  have hdecomp : (N - 1) * d + d = N * d := by
    calc
      (N - 1) * d + d = (N - 1 + 1) * d := by ring
      _ = N * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hresult : (N - 1) * d + 1 = b ^ 2 := by
    have hs' : d + b ^ 2 = sigma 1 (b ^ 2) := Nat.sub_add_cancel hs
    omega
  have hNp : N ≤ p := by
    by_contra! hlt
    change p * k ^ 2 ≤ d at hsmall
    have hm := Nat.mul_le_mul (show p ≤ N - 1 by omega) hsmall
    rw [hb2] at hm
    omega
  have hlog : N = 2 ^ N.log2 := he.2.2.2
  have hlog0 : N.log2 ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hlog
    omega
  have hnEven : Even N := hlog.symm ▸ Nat.even_pow.mpr ⟨even_two, hlog0⟩
  have hpOdd := ho.of_dvd_nat (show p ∣ b from ⟨k, hbk⟩)
  exact lt_of_le_of_ne hNp (by intro heq; exact (Nat.not_even_iff_odd.mpr hpOdd) (heq ▸ hnEven))

private def GapExcluded (b : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 2 ^ (((quotient b / 2) * b ^ 2).log2 + 1) < q → quotient b * b ^ 2 ≤ q

/-- An even binary exponent in the exact quotient, with all prime factors exceeding it. -/
def H1 : Prop := ∀ b : ℕ, Odd b → 32767 < b →
  (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p ^ e) → ExactQuotient b →
  (∀ p : ℕ, p.Prime → p ∣ b → quotient b < p) → Even (quotient b).log2 → GapExcluded b

/-- An odd binary exponent in the exact quotient, with all prime factors exceeding it. -/
def H2 : Prop := ∀ b : ℕ, Odd b → 32767 < b →
  (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p ^ e) → ExactQuotient b →
  (∀ p : ℕ, p.Prime → p ∣ b → quotient b < p) → Odd (quotient b).log2 → GapExcluded b

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1.H2 := by
  intro h₁ h₂ b ho hlo hn
  dsimp only
  intro hd h4 hlt hpow
  change GapExcluded b
  have he : ExactQuotient b := ⟨hd, h4, hlt, hpow⟩
  have hlarge : 32767 < b := by
    by_contra! h
    exact noSmallRoot ho hlo h he
  rcases Nat.even_or_odd (quotient b).log2 with hev | hod
  · exact h₁ b ho hlarge hn he (primeAboveQuotient ho he) hev
  · exact h₂ b ho hlarge hn he (primeAboveQuotient ho he) hod

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H2_R1
