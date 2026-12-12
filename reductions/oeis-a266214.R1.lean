import OMAStatements.S_oeis_a266214

-- Reduction oeis-a266214.R1 of A266214: Numbers n that are not coprime to the numerator of zeta(2*n)/(Pi^(2*n)).
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a266214_R1
open Finset OMA.S_oeis_a266214

-- Isolating a single term of the von Staudt-Clausen correction sum.
private lemma bern_val (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p-1 ∣ 2*n) :
    padicValRat p (bernoulli (2*n)) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := (range (2*n+2)).filter fun q => q.Prime ∧ q-1 ∣ 2*n
  have hmem : p ∈ F := mem_filter.mpr ⟨mem_range.mpr (by
    have := Nat.le_of_dvd (by omega : 0 < 2*n) hd
    omega), hp, hd⟩
  let R := ∑ q ∈ F.erase p, (1:ℚ)/q
  have hR : R.den.Coprime p := by
    apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _)
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hprime := (mem_filter.mp hq).2.1
    rw [show ((1:ℚ)/q).den = q by simp [hprime.ne_zero]]
    exact (Nat.coprime_primes hprime hp).mpr hne
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
  have he : bernoulli (2*n) + 1/(p:ℚ) = (z:ℚ) + -R := by
    change (z:ℚ) = bernoulli (2*n) + ∑ q ∈ F, (1:ℚ)/q at hz
    rw [← add_sum_erase _ _ hmem] at hz
    unfold R
    linarith
  have hden : ¬ p ∣ (bernoulli (2*n) + 1/(p:ℚ)).den := by
    rw [he, ← hp.coprime_iff_not_dvd, Nat.coprime_comm]
    apply Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _)
    simpa using hR
  have hv : 0 ≤ padicValRat p (bernoulli (2*n) + 1/(p:ℚ)) := by
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden]
    simp
  have hpq : (1:ℚ)/p ≠ 0 := by have := hp.pos; positivity
  have hvp : padicValRat p (1/(p:ℚ)) = -1 := by
    rw [one_div, padicValRat.inv, padicValRat.self hp.one_lt]
  have hb : bernoulli (2*n) ≠ 0 := by
    intro h
    rw [h,zero_add,hvp] at hv
    omega
  have h1 := padicValRat.min_le_padicValRat_add (p:=p)
    (show bernoulli (2*n) + 1/(p:ℚ) + -(1/(p:ℚ)) ≠ 0 by simpa using hb)
  have h2 := padicValRat.min_le_padicValRat_add (p:=p)
    (show bernoulli (2*n) + 1/(p:ℚ) + -bernoulli (2*n) ≠ 0 by rw [show bernoulli (2*n) + 1/(p:ℚ) + -bernoulli (2*n) = 1/(p:ℚ) by ring];exact hpq)
  rw [add_neg_cancel_right, padicValRat.neg,hvp] at h1
  rw [show bernoulli (2*n) + 1/(p:ℚ) + -bernoulli (2*n) = 1/(p:ℚ) by ring, padicValRat.neg,hvp] at h2
  omega

private lemma bern_ne (n : ℕ) (hn : 0 < n) : bernoulli (2*n) ≠ 0 := by
  have h := bern_val n 2 hn Nat.prime_two (by simp)
  intro e
  simp [e] at h

private lemma val_r (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    padicValRat p (r n) = ((2*n-1:ℕ):ℤ) * padicValRat p 2 +
      padicValRat p (bernoulli (2*n)) - padicValNat p (2*n).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hb := bern_ne n hn
  have hf : ((2*n).factorial:ℚ) ≠ 0 := by positivity
  rw [r, padicValRat.div (mul_ne_zero (by positivity) hb) hf,
    padicValRat.mul (by positivity) hb, padicValRat.pow, padicValRat.of_nat]

private lemma dvd_num (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    p ∣ (r n).num.natAbs ↔ 0 < padicValRat p (r n) := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : r n ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (bern_ne n hn)) (by positivity)
  have hnum : (r n).num.natAbs ≠ 0 := by simpa using hr
  rw [padicValRat_def,padicValInt]
  constructor
  · intro h
    have hd := ((r n).reduced.symm.of_dvd_right h).symm
    rw [padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hd)]
    have := (dvd_iff_padicValNat_ne_zero hnum).mp h
    omega
  · intro h
    exact (dvd_iff_padicValNat_ne_zero hnum).mpr (by omega)

private lemma sum_even (m : ℕ) :
    IsSumTwoPow2 (2*m) ↔ m = 1 ∨ IsSumTwoPow2 m := by
  constructor
  · rintro ⟨i,j,h⟩
    cases i <;> cases j <;> simp only [pow_zero,pow_succ] at h
    · left; omega
    · omega
    · omega
    · rename_i i j
      exact Or.inr ⟨i,j,by omega⟩
  · rintro (rfl|⟨i,j,h⟩)
    · exact ⟨0,0,rfl⟩
    exact ⟨i+1,j+1,by rw [pow_succ,pow_succ,h];ring⟩

private lemma sum_odd (m : ℕ) :
    IsSumTwoPow2 (2*m+1) ↔ ∃ i : ℕ, m = 2^i := by
  constructor
  · rintro ⟨i,j,h⟩
    cases i <;> cases j <;> simp only [pow_zero,pow_succ] at h
    · omega
    · rename_i j; exact ⟨j,by omega⟩
    · rename_i i; exact ⟨i,by omega⟩
    · omega
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,0,by ring⟩

private lemma binary (m : ℕ) (hm : 0 < m) :
    padicValNat 2 m.factorial < m ∧
    (m ≤ padicValNat 2 m.factorial + 1 ↔ ∃ i : ℕ, m = 2^i) ∧
    (m ≤ padicValNat 2 m.factorial + 2 ↔ m = 1 ∨ IsSumTwoPow2 m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      simp
      exact ⟨0,rfl⟩
    let t := m/2
    have ht : 0 < t := by unfold t;omega
    obtain ⟨ha,hb,hc⟩ := ih t (by unfold t;omega) ht
    rcases (show m = 2*t ∨ m = 2*t+1 by unfold t;omega) with h|h
    · rw [h, padicValNat_factorial_mul, sum_even, ← hc]
      have he : (∃ i : ℕ, 2*t = 2^i) ↔ ∃ i : ℕ, t = 2^i := by
        constructor
        · rintro ⟨_|i,hi⟩
          · simp at hi
          rw [pow_succ] at hi
          exact ⟨i,by omega⟩
        · rintro ⟨i,hi⟩
          exact ⟨i+1,by rw [pow_succ,hi];ring⟩
      rw [he,← hb]
      omega
    · rw [h, padicValNat_factorial_mul_add t (by decide : 1 < 2),
        padicValNat_factorial_mul, sum_odd, ← hb]
      have he : ¬ ∃ i : ℕ, 2*t+1 = 2^i := by
        rintro ⟨_|i,hi⟩ <;> simp only [pow_zero,pow_succ] at hi <;> omega
      refine ⟨by omega, iff_of_false (by omega) he, by omega⟩

private lemma two_part (m : ℕ) (hm : 0 < m) :
    2 ∣ (r (2*m)).num.natAbs ↔ m ≠ 1 ∧ ¬ IsSumTwoPow2 m := by
  have hn : 0 < 2*m := by omega
  have htwo : padicValRat 2 2 = 1 := by simpa using (padicValRat.self (p:=2) (by decide))
  rw [dvd_num _ _ hn Nat.prime_two, val_r _ _ hn Nat.prime_two, htwo,
    bern_val _ _ hn Nat.prime_two (by simp), padicValNat_factorial_mul,
    padicValNat_factorial_mul]
  rw [← not_or, ← (binary m hm).2.2]
  omega

/-- Regular branches: only the first Kummer congruence for the divided Bernoulli
number is needed, and only at multiples of the prime. -/
def H1 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → 2 < p → p ∣ n → ¬ p-1 ∣ 2*n →
    ¬ p ∣ (bernoulli (2*n % (p-1))).num.natAbs →
    padicValRat p (bernoulli (2*n)) ≤ padicValNat p (2*n)

/-- Irregular branches: bound the multiplicity in the Bernoulli numerator. -/
def H2 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → 2 < p → p ∣ n → ¬ p-1 ∣ 2*n →
    p ∣ (bernoulli (2*n % (p-1))).num.natAbs →
    padicValNat p (bernoulli (2*n)).num.natAbs ≤ padicValNat p (2*n).factorial

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266214.main := by
  intro h1 h2
  have power (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, g n = 2^k := by
    refine ⟨(g n).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd
      (show g n ≠ 0 from (Nat.gcd_pos_of_pos_left _ hn).ne') ?_⟩
    intro p hp hpg
    by_contra hp2
    let : Fact p.Prime := ⟨hp⟩
    have hpl : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hd := dvd_trans hpg (Nat.gcd_dvd_left n (r n).num.natAbs)
    have hnum := dvd_trans hpg (Nat.gcd_dvd_right n (r n).num.natAbs)
    have ht : padicValRat p 2 = 0 := by
      have h : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (by decide) hpl)
      simpa [h] using (padicValRat.of_nat (p:=p) (n:=2))
    rw [dvd_num _ _ hn hp, val_r _ _ hn hp, ht,mul_zero,zero_add] at hnum
    by_cases he : p-1 ∣ 2*n
    · rw [bern_val _ _ hn hp he] at hnum
      omega
    by_cases hi : p ∣ (bernoulli (2*n % (p-1))).num.natAbs
    · have := h2 n p hn hp hpl hd he hi
      rw [padicValRat_def,padicValInt] at hnum
      omega
    · have hv := h1 n p hn hp hpl hd he hi
      have hf : padicValNat p (2*n) ≤ padicValNat p (2*n).factorial := by
        rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
        exact dvd_trans pow_padicValNat_dvd (Nat.dvd_factorial (by omega) le_rfl)
      omega
  refine ⟨?_,power⟩
  intro n hn
  obtain ⟨k,hk⟩ := power n hn
  have he : g n ≠ 1 ↔ 2 ∣ g n := by
    rw [hk]
    cases k with
    | zero => decide
    | succ k =>
      rw [pow_succ]
      exact iff_of_true (by omega) (dvd_mul_left _ _)
  rw [he,g,Nat.dvd_gcd_iff,← even_iff_two_dvd]
  constructor
  · rintro ⟨hev,hnum⟩
    refine ⟨hev,?_⟩
    obtain ⟨m,hm⟩ := hev
    rw [← two_mul] at hm
    rw [hm] at hn hnum ⊢
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact (two_part m (by omega)).mp hnum
  · rintro ⟨hev,hrest⟩
    refine ⟨hev,?_⟩
    obtain ⟨m,hm⟩ := hev
    rw [← two_mul] at hm
    rw [hm] at hn hrest ⊢
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hrest
    exact (two_part m (by omega)).mpr hrest

end OMA.R_oeis_a266214_R1

