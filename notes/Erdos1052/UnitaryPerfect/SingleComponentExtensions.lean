import OMAReductions.R_Erdos1052_erdos_1052_R4

/-!
The definitions and lemmas up to rank_drops are taken from the contribution by @wesleyfei1 at
https://github.com/wesleyfei1/open-math-agents/blob/47594f366a2b80b42c328c0161d69d14fc18237a/research/Erdos1052/Extensions.lean

Can one generate infinitely many examples by raising the binary exponent and
adjoining just one new coprime odd prime power, preserving the old odd part?
The unitary sum identities below are those of the registered reduction R4.
-/

namespace Erdos1052Extension

open OMA.R_Erdos1052_erdos_1052_R4

private def sigmaU (n : ℕ) := ∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0

/-- One proposed step, preserving every old odd prime power. -/
structure Step (a m b t : ℕ) : Prop where
  pos : 0 < a
  inc : a < b
  odd : Odd m
  old : Erdos1052.IsUnitaryPerfect (2^a * m)
  new : Erdos1052.IsUnitaryPerfect (2^b * t)
  adjoin : ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < e ∧ m.Coprime q ∧ t = m * q^e

private theorem two_balance {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*m)) :
    (1+2^a)*sigmaU m = 2*(2^a*m) := by
  have h := usig_of_perfect hn
  rw [usig_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left _),
    usig_prime_pow Nat.prime_two ha.ne'] at h
  exact h

/-- Cancellation of the common odd part fixes the entire new component. -/
theorem extension_equation {a m k q e : ℕ} (ha : 0 < a) (hk : 0 < k) (hm : Odd m)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e) (hc : m.Coprime q)
    (ho : Erdos1052.IsUnitaryPerfect (2^a*m))
    (hn : Erdos1052.IsUnitaryPerfect (2^(a+k)*(m*q^e))) :
    (2^k - 1) * q^e = 2^(a+k) + 1 := by
  have h₁ := two_balance ha hm ho
  have h₂ := two_balance (by omega : 0 < a+k) (hm.mul ((hq.odd_of_ne_two hq2).pow)) hn
  have hs : sigmaU (m*q^e) = sigmaU m * (1+q^e) := by
    unfold sigmaU
    rw [usig_mul_of_coprime (hc.pow_right e), usig_prime_pow hq he.ne']
  rw [hs] at h₂
  have heq : (2*(2^a*m))*((1+2^(a+k))*(1+q^e)) =
      (2*(2^a*m))*(2^k*q^e*(1+2^a)) := by
    calc
      _ = ((1+2^(a+k))*(sigmaU m*(1+q^e)))*(1+2^a) := by rw [← h₁]; ring
      _ = _ := by rw [h₂, pow_add]; ring
  have hmpos : 0 < m := hm.pos
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*(2^a*m)) heq
  rw [pow_add] at h ⊢
  have z := Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))
  nlinarith [congrArg (fun v : ℕ => v * q^e) z]

/-- No Mersenne divisor of a binary plus-one value has exponent ≥ 3. -/
theorem jump_le_two {b k : ℕ} (hd : 2^k-1 ∣ 2^b+1) : k ≤ 2 := by
  by_contra! h
  let M := 2^k-1
  have h1 : 1 ≡ 2^k [MOD M] := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := k))).2 dvd_rfl
  have hpow : 2^(b%k) ≡ 2^b [MOD M] := by
    have hx := (h1.pow (b/k)).mul_left (2^(b%k))
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx
  have hdiv : M ∣ 2^(b%k)+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hpow.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hr : b % k ≤ k-1 := by have := Nat.mod_lt b (by omega : 0 < k); omega
  have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k-1 by omega)
  have hk : 2^k = 2^(k-1)*2 := by rw [← pow_succ]; congr 1; omega
  have lower := Nat.le_of_dvd (by positivity : 0 < 2^(b%k)+1) hdiv
  dsimp [M] at lower
  omega

private theorem power_period {u N t : ℕ} (h : 1 ≡ u^t [MOD N]) (b : ℕ) :
    u^(b%t) ≡ u^b [MOD N] := by
  have hx := (h.pow (b/t)).mul_left (u^(b%t))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx

private theorem three_in_odd_part {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*m)) (ho : a%2 = 1) : 3 ∣ m := by
  have h := power_period (by decide : 1 ≡ 2^2 [MOD 3]) a
  rw [ho] at h
  have hs : 3 ∣ 1+2^a := Nat.modEq_zero_iff_dvd.mp
    ((h.symm.add_left 1).trans (by decide))
  have hd : 3 ∣ 2*(2^a*m) := (two_balance ha hm hn) ▸ (dvd_mul_of_dvd_left hs _)
  rcases Nat.prime_three.dvd_mul.mp hd with h2 | h₂
  · exact (by decide : ¬ 3 ∣ 2) h2 |>.elim
  rcases Nat.prime_three.dvd_mul.mp h₂ with h2 | h₃
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2) |>.elim
  · exact h₃

/-- An integer between zero and four measuring the remaining length of this construction. -/
def extensionRank (a m : ℕ) : ℕ :=
  if 3 ∣ m then
    if a%2 = 0 then 0 else if a%6 = 3 then 3 else if a%6 = 5 then 2 else 1
  else 4

theorem rank_drops {a m b t : ℕ} (h : Step a m b t) :
    extensionRank b t < extensionRank a m := by
  obtain ⟨ha, hab, hm, ho, hn, q, e, hq, hq2, he, hcop, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hk : 0 < k := by omega
  have heq := extension_equation ha hk hm hq hq2 he hcop ho hn
  have hsmall := jump_le_two (show 2^k-1 ∣ 2^(a+k)+1 from ⟨q^e, heq.symm⟩)
  have h₂ : k = 2 → (a+k)%2 = 1 := by
    rintro rfl
    by_contra h
    have hz : (a+2)%2 = 0 := by omega
    have hp := power_period (by decide : 1 ≡ 2^2 [MOD 3]) (a+2)
    rw [hz] at hp
    change 1 % 3 = 2^(a+2) % 3 at hp
    norm_num at heq hp
    omega
  have hnewodd : (a+k)%2 = 1 → 3 ∣ m*q^e :=
    three_in_odd_part (by omega) (hm.mul (hq.odd_of_ne_two hq2).pow) hn
  by_cases h3 : 3 ∣ m
  · have h3' := dvd_mul_of_dvd_left (c := q^e) h3
    have hnx : ¬ 3 ∣ q^e := fun hd =>
      (by decide : ¬ 3 ∣ 1) (((hcop.pow_right e).gcd_eq_one) ▸ Nat.dvd_gcd h3 hd)
    have h₁ : k = 1 → (a+k)%2 = 0 := by
      rintro rfl
      by_contra h
      have hz : (a+1)%2 = 1 := by omega
      have hp := power_period (by decide : 1 ≡ 2^2 [MOD 3]) (a+1)
      rw [hz] at hp
      have hd := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right 1).trans (by decide))
      norm_num at heq
      exact hnx (heq ▸ hd)
    have h₃ : k = 2 → (a+k)%6 ≠ 3 := by
      rintro rfl hz
      have hp := power_period (by decide : 1 ≡ 2^6 [MOD 9]) (a+2)
      rw [hz] at hp
      have hd := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right 1).trans (by decide))
      norm_num at heq
      omega
    simp only [extensionRank, if_pos h3, if_pos h3']
    split_ifs <;> omega
  · have hae : a%2=0 := by
      by_contra h
      exact h3 (three_in_odd_part ha hm ho (by omega))
    have hbo : (a+k)%2 = 1 := by omega
    simp only [extensionRank, if_neg h3, if_pos (hnewodd hbo)]
    split_ifs <;> omega

end Erdos1052Extension


/- No four consecutive single-component extensions preserve unitary perfection. -/

namespace Erdos1052Extension

open OMA.R_Erdos1052_erdos_1052_R4

private theorem binary_balance {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*m)) :
    (1 + 2^a) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2*(2^a*m) := by
  have h := usig_of_perfect hn
  rwa [usig_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left _),
    usig_prime_pow Nat.prime_two ha.ne', usig_eq_prod hm.pos.ne'] at h

/-- The old odd part of a unitary-perfect number with binary exponent two contains 3. -/
private theorem three_at_two {m : ℕ} (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^2*m)) : 3 ∣ m := by
  by_contra h3
  let f := fun p => p ^ m.factorization p
  let S := m.primeFactors
  have B : 5 * (∏ p ∈ S, (1+f p)) = 8*m := by
    simpa [S, f, ← Nat.mul_assoc] using binary_balance (by decide : 0 < 2) hm hn
  have P : ∏ p ∈ S, f p = m := prod_ppow_eq hm.pos.ne'
  have oddp (p) (hp : p ∈ S) : Odd (f p) := by
    have hpm := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : p ≠ 2 := by rintro rfl; exact hm.not_two_dvd_nat hpm
    exact ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
  have evenp (p) (hp : p ∈ S) : 2 ∣ 1+f p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (oddp p hp).add_one
  have power : 2^S.card ∣ 8*m := by
    rw [← B, ← Finset.prod_const]
    exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_dvd _ _ evenp) 5
  have hc : S.card ≤ 3 := by
    by_contra! h
    have hd := (pow_dvd_pow 2 (show 4 ≤ S.card by omega)).trans power
    norm_num at hd
    obtain ⟨z,hz⟩ := hm
    omega
  have hbound (p) (hp : p ∈ S) : 7 ≤ f p := by
    have hshift : 1+f p ∣ 8*m := by
      rw [← B]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    have hcomp : f p ∣ m := by rw [← P]; exact Finset.dvd_prod_of_mem _ hp
    have hexp := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.pos.ne'
      (Nat.mem_primeFactors.mp hp).2.1
    have hgt : 1 < f p := Nat.one_lt_pow hexp.ne' (Nat.prime_of_mem_primeFactors hp).one_lt
    obtain ⟨v,hv⟩ := oddp p hp
    by_contra! hn
    have hc : f p = 3 ∨ f p = 5 := by omega
    rcases hc with h | h
    · exact h3 (h ▸ hcomp)
    · rw [h] at hshift
      omega
  have H : (∏ p ∈ S, 7 * (1+f p)) ≤ ∏ p ∈ S, 8 * f p :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := hbound p hp; omega)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, P] at H
  have hmpos := hm.pos
  generalize S.card = k at H hc
  interval_cases k <;> norm_num at H <;> omega

private theorem power_period' {u N t : ℕ} (h : 1 ≡ u^t [MOD N]) (b : ℕ) :
    u^(b%t) ≡ u^b [MOD N] := by
  have hx := (h.pow (b/t)).mul_left (u^(b%t))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx

private theorem no_large_three_power {e b : ℕ} (heq : 3^e = 2^b+1) : b ≤ 3 := by
  by_contra! h
  have hd : 16 ∣ 2^b := pow_dvd_pow 2 (show 4 ≤ b by omega)
  have h16 : 3^e ≡ 1 [MOD 16] := by
    rw [heq]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  have hper := (power_period' (by decide : 1 ≡ 3^4 [MOD 16]) e).trans h16
  have he : e%4 = 0 := by
    have hr : e%4 < 4 := Nat.mod_lt _ (by decide)
    generalize e%4 = r at hper hr ⊢
    interval_cases r <;> first | rfl | exact absurd hper (by decide)
  have h5 := power_period' (by decide : 1 ≡ 3^4 [MOD 5]) e
  rw [he, pow_zero, heq] at h5
  have h5d : 5 ∣ 2^b := by change 1%5 = (2^b+1)%5 at h5; omega
  have hprime : Nat.Prime 5 := by decide
  exact (by decide : ¬ 5 ∣ 2) (hprime.dvd_of_dvd_pow h5d)

/-- Every one-component extension starts from an odd part divisible by three. -/
theorem three_dvd_before_extension {a m b t : ℕ} (hs : Step a m b t) : 3 ∣ m := by
  by_contra h3
  obtain ⟨ha, hab, hm, ho, hn, q, e, hq, hq2, he, hcop, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hk : 0 < k := by omega
  have hEq := extension_equation ha hk hm hq hq2 he hcop ho hn
  have hsmall := jump_le_two (show 2^k-1 ∣ 2^(a+k)+1 from ⟨q^e, hEq.symm⟩)
  have Bal := binary_balance ha hm ho
  have hae : a%2 = 0 := by
    by_contra h
    have hp := power_period' (by decide : 1 ≡ 2^2 [MOD 3]) a
    rw [show a%2=1 by omega] at hp
    have hd : 3 ∣ 1+2^a := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_left 1).trans (by decide))
    have hd' : 3 ∣ 2*(2^a*m) := Bal ▸ dvd_mul_of_dvd_left hd _
    rcases Nat.prime_three.dvd_mul.mp hd' with hd2|hd'
    · exact (by decide : ¬ 3 ∣ 2) hd2
    rcases Nat.prime_three.dvd_mul.mp hd' with hd2|hdm
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd2)
    · exact h3 hdm
  have hk1 : k=1 := by
    by_contra h
    have : k=2 := by omega
    subst k
    have hp := power_period' (by decide : 1 ≡ 2^2 [MOD 3]) (a+2)
    rw [show (a+2)%2=0 by omega] at hp
    change 1%3 = 2^(a+2)%3 at hp
    norm_num at hEq
    omega
  subst k
  norm_num at hEq
  have hp := power_period' (by decide : 1 ≡ 2^2 [MOD 3]) (a+1)
  rw [show (a+1)%2=1 by omega] at hp
  have hd : 3 ∣ 2^(a+1)+1 := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right 1).trans (by decide))
  rw [← hEq] at hd
  have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow hd)
  subst q
  have hsmall := no_large_three_power hEq
  have := (show a=2 by omega)
  subst a
  exact h3 (three_at_two hm ho)

/-- Four consecutive one-component extensions are impossible. -/
theorem no_four_extensions (a m : ℕ → ℕ) :
    ¬ ∀ j < 4, Step (a j) (m j) (a (j+1)) (m (j+1)) := by
  intro h
  have h3 := three_dvd_before_extension (h 0 (by decide))
  have d0 := rank_drops (h 0 (by decide))
  have d1 := rank_drops (h 1 (by decide))
  have d2 := rank_drops (h 2 (by decide))
  have d3 := rank_drops (h 3 (by decide))
  have first : extensionRank (a 0) (m 0) ≤ 3 := by simp only [extensionRank, if_pos h3]; split_ifs <;> decide
  norm_num at d0 d1 d2 d3
  omega

end Erdos1052Extension


namespace Erdos1052Extension

/-- A new component equal to one more than an even power of two is a Fermat prime. -/
theorem fermat_of_prime_power {q e b : ℕ} (hprime : q.Prime) (hq : Odd q) (he : 0<e)
    (hb : 0<b) (hbe : Even b) (heq : q^e = 2^b + 1) :
    e=1 ∧ ∃ t : ℕ, b=2^t ∧ (Nat.fermatNumber t).Prime := by
  have hone : e = 1 := by
    rcases Nat.even_or_odd e with hev|hod
    · obtain ⟨d,hd⟩ := hev
      obtain ⟨f,hf⟩ := hbe
      rw [hd, pow_add, hf, pow_add] at heq
      rcases le_or_gt (q^d) (2^f) with h|h
      · nlinarith [Nat.mul_self_le_mul_self h]
      · nlinarith [Nat.mul_self_le_mul_self (show 2^f+1 ≤ q^d by omega), Nat.one_le_two_pow (n := f)]
    · let G := ∑ i ∈ Finset.range e, q^i
      have hoG : Odd G := by
        apply (Finset.odd_sum_iff_odd_card_odd _).mpr
        simpa [hq.pow] using hod
      have hdiv : G ∣ 2^b := by
        have hz := geom_sum_mul_of_one_le (show 1≤q from hprime.one_lt.le) e
        exact ⟨q-1, by simpa [G,heq] using hz.symm⟩
      have hG1 : G=1 := Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr hoG).pow_right b) dvd_rfl hdiv
      have heG : e ≤ G := calc
        e = ∑ i ∈ Finset.range e, 1 := by simp
        _ ≤ G := Finset.sum_le_sum (fun i _ => Nat.one_le_pow i q hprime.pos)
      omega
  refine ⟨hone,?_⟩
  subst e
  simp only [pow_one] at heq
  have hP : (2^b+1).Prime := heq ▸ hprime
  obtain ⟨t,ht⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) hb.ne' hP
  exact ⟨t,ht,by simpa [Nat.fermatNumber,ht] using hP⟩

end Erdos1052Extension


/- Three successive extensions imply the existence of a Fermat prime larger than 65537. -/

namespace Erdos1052Extension
open OMA.R_Erdos1052_erdos_1052_R4

private theorem no_unitary_at_three {m : ℕ} (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^3*m)) : False := by
  let f := fun p => p ^ m.factorization p
  let S := m.primeFactors
  have B : 9 * (∏ p ∈ S, (1+f p)) = 16*m := by
    have h := usig_of_perfect hn
    rw [usig_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left _),
      usig_prime_pow Nat.prime_two (by decide : 3 ≠ 0), usig_eq_prod hm.pos.ne'] at h
    simpa [S, f, ← Nat.mul_assoc] using h
  have P : ∏ p ∈ S, f p = m := prod_ppow_eq hm.pos.ne'
  have oddp (p) (hp : p ∈ S) : Odd p := by
    have hpm := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : p ≠ 2 := by rintro rfl; exact hm.not_two_dvd_nat hpm
    exact (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have power : 2^S.card ∣ 16*m := by
    rw [← B, ← Finset.prod_const]
    apply dvd_mul_of_dvd_right _ 9
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [add_comm, ← even_iff_two_dvd]
    exact (oddp p hp).pow.add_one
  have hc : S.card ≤ 4 := by
    by_contra! h
    have hd := (pow_dvd_pow 2 (show 5 ≤ S.card by omega)).trans power
    norm_num at hd
    obtain ⟨z,hz⟩ := hm
    omega
  have hd9 : 9 ∣ m := by omega
  have hf3 : 9 ≤ f 3 := Nat.pow_le_pow_right (by decide : 0<3)
    ((Nat.prime_three.pow_dvd_iff_le_factorization hm.pos.ne').mp (show 3^2 ∣ m from hd9))
  let c (p : ℕ) : ℚ := if p = 5 then 27/25 else 1
  let d (p : ℕ) : ℚ := if p = 7 then 36/35 else 1
  have hb (p) (hp : p ∈ S) :
      (1+(f p : ℚ)) ≤ 10/9 * (f p : ℚ) * c p * d p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ f p := Nat.le_self_pow (Nat.Prime.factorization_pos_of_dvd hpp
      hm.pos.ne' (Nat.mem_primeFactors.mp hp).2.1).ne' _
    by_cases h5 : p=5
    · subst p
      norm_num [c,d]
      linarith [show (5 : ℚ) ≤ f 5 by exact_mod_cast hle]
    by_cases h7 : p=7
    · subst p
      norm_num [c,d]
      linarith [show (7 : ℚ) ≤ f 7 by exact_mod_cast hle]
    have low : 9 ≤ f p := by
      by_cases h3 : p=3
      · simpa [h3] using hf3
      have := hpp.two_le
      obtain ⟨v,hv⟩ := oddp p hp
      omega
    norm_num [c,d,h5,h7]
    linarith [show (9 : ℚ) ≤ f p by exact_mod_cast low]
  have H := Finset.prod_le_prod (s := S) (f := fun p => 1+(f p : ℚ)) (fun p hp => by positivity) hb
  have Pr : ∏ p ∈ S, (f p : ℚ) = m := by exact_mod_cast P
  have Br : 9*(∏ p ∈ S, (1+(f p : ℚ))) = 16*m := by exact_mod_cast B
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Pr, c, d, Finset.prod_ite_eq'] at H
  have cap : (10/9 : ℚ)^S.card ≤ (10/9)^4 := pow_le_pow_right₀ (by norm_num) hc
  have hmpos : (0:ℚ) < m := by exact_mod_cast hm.pos
  have hi := mul_le_mul_of_nonneg_right cap hmpos.le
  split_ifs at H <;> norm_num at H hi <;> nlinarith

private theorem jump_bound {a m b n : ℕ} (s : Step a m b n) : b ≤ a+2 := by
  obtain ⟨ha,hab,hm,ho,hn,q,e,hq,hq2,he,hcop,rfl⟩ := s
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have eqn := extension_equation ha (show 0<k by omega) hm hq hq2 he hcop ho hn
  have h := jump_le_two (show 2^k-1 ∣ 2^(a+k)+1 from ⟨q^e,eqn.symm⟩)
  omega

theorem three_extensions_force_fermat_prime {a m b n c u d v : ℕ}
    (s₁ : Step a m b n) (s₂ : Step b n c u) (s₃ : Step c u d v) :
    ∃ t : ℕ, 5 ≤ t ∧ d=2^t ∧ (Nat.fermatNumber t).Prime := by
  have h1 := three_dvd_before_extension s₁
  have h2 := three_dvd_before_extension s₂
  have h3 := three_dvd_before_extension s₃
  have h4 : 3 ∣ v := by obtain ⟨q,e,_,_,_,_,rfl⟩ := s₃.adjoin; exact dvd_mul_of_dvd_left h3 _
  have r1 := rank_drops s₁
  have r2 := rank_drops s₂
  have r3 := rank_drops s₃
  simp only [extensionRank,if_pos h1,if_pos h2,if_pos h3,if_pos h4] at r1 r2 r3
  have b1:=jump_bound s₁
  have b2:=jump_bound s₂
  have b3:=jump_bound s₃
  have a1:=s₁.inc
  have a2:=s₂.inc
  have a3:=s₃.inc
  have arithmetic : d=c+1 ∧ d=a+5 ∧ d%6=2 := by
    split_ifs at r1 r2 r3 <;> omega
  have hd : Even d := Nat.even_iff.mpr (by omega)
  obtain ⟨hc,_,hu,ho,hn,q,e,hq,hq2,he,hcop,rfl⟩ := s₃
  rw [arithmetic.1] at hn
  have eqn := extension_equation hc (by decide : 0<1) hu hq hq2 he hcop ho hn
  norm_num at eqn
  rw [← arithmetic.1] at eqn
  obtain ⟨_,t,ht,hP⟩ := fermat_of_prime_power hq (hq.odd_of_ne_two hq2) he (by omega) hd eqn
  refine ⟨t,?_,ht,hP⟩
  by_contra! h
  have ha := s₁.pos
  have bad : a ≠ 3 := by rintro rfl; exact no_unitary_at_three s₁.odd s₁.old
  interval_cases t <;> norm_num at ht <;> omega

end Erdos1052Extension
