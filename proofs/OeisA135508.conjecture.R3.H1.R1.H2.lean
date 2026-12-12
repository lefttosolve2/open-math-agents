import OMAReductions.R_OeisA135508_conjecture_R3_H1_R1

namespace PrimeDeadline

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have htwo : p % 2 ≠ 0 := by
    intro hz
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hthree : p % 3 ≠ 0 := by
    intro hz
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  rw [← Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] at htwo
  rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] at hthree
  omega

theorem prime_progression_iff_multiplier {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ s < q ^ 4 ∧ q ∣ s + 2) ↔
      ∃ k : ℕ, let m := 6 * k + q % 6; let s := m * q - 2
        5 < s ∧ m ≤ q ^ 3 ∧ s.Prime := by
  have hq6 := prime_mod_six hq hq5
  have hq4 : q ^ 4 = q ^ 3 * q := pow_succ q 3
  constructor
  · rintro ⟨s, hsprime, hs, hs3, hsbound, m, hsm⟩
    have hprod : m * q = s + 2 := by simpa [Nat.mul_comm] using hsm.symm
    have hm : m ≤ q ^ 3 := by
      by_contra! h
      have hstep := Nat.mul_le_mul_right q (show q ^ 3 + 1 ≤ m by omega)
      rw [Nat.add_mul, one_mul, ← hq4, hprod] at hstep
      omega
    have hsmod := Nat.mod_mod_of_dvd s (by decide : 3 ∣ 6)
    have hs6 : s % 6 = 5 := by
      rcases prime_mod_six hsprime (by omega) with h | h <;> omega
    have hprod6 : (m * q) % 6 = 1 := by
      rw [hprod, Nat.add_mod, hs6]
    have hm6 : m % 6 = q % 6 := by
      rw [Nat.mul_mod] at hprod6
      rcases hq6 with h | h <;> rw [h] at hprod6 ⊢ <;> omega
    have hmform : 6 * (m / 6) + q % 6 = m := by omega
    refine ⟨m / 6, ?_⟩
    dsimp only
    rw [hmform, hprod]
    simpa using (show 5 < s ∧ m ≤ q ^ 3 ∧ s.Prime from ⟨hs, hm, hsprime⟩)
  · rintro ⟨k, hk⟩
    let m := 6 * k + q % 6
    let s := m * q - 2
    change 5 < s ∧ m ≤ q ^ 3 ∧ s.Prime at hk
    obtain ⟨hs, hm, hsprime⟩ := hk
    have hprod : m * q = s + 2 := by
      dsimp only [s] at hs ⊢
      omega
    have hm6 : m % 6 = q % 6 := by
      dsimp only [m]
      omega
    have hprod6 : (m * q) % 6 = 1 := by
      rw [Nat.mul_mod, hm6]
      rcases hq6 with h | h <;> rw [h]
    have hsum3 : (s + 2) % 3 = 1 := by
      rw [← hprod, ← Nat.mod_mod_of_dvd (m * q) (by decide : 3 ∣ 6), hprod6]
    have hs3 : s % 3 = 2 := by
      rw [Nat.add_mod] at hsum3
      omega
    have hbound := Nat.mul_le_mul_right q hm
    rw [← hq4, hprod] at hbound
    exact ⟨s, hsprime, hs, hs3, by omega, m, by rw [← hprod, Nat.mul_comm]⟩

end PrimeDeadline
namespace PrimeDeadline

private theorem sieve_equiv : OMA.R_OeisA135508_conjecture_R3_H1_R1.H2 := by
  intro q hq hlarge
  rw [prime_progression_iff_multiplier hq (by omega)]
  have hq6 := prime_mod_six hq (by omega)
  have fixed (k : ℕ) : let m := 6*k+q%6; let s := m*q-2
      5<s ∧ s+2=6*q*k+(q%6)*q ∧ s+2=m*q ∧ s%6=5 := by
    dsimp only
    have hpos : 1 ≤ 6*k+q%6 := by omega
    have hprod : q ≤ (6*k+q%6)*q := by simpa using Nat.mul_le_mul_right q hpos
    have hmod : ((6*k+q%6)*q)%6=1 := by
      rw [Nat.mul_mod]
      rcases hq6 with h|h <;> simp [h,Nat.add_mod]
    refine ⟨by omega,?_,by omega,by omega⟩
    rw [Nat.sub_add_cancel (by omega)]
    ring
  constructor
  · rintro ⟨k,_,hm,hp⟩
    obtain ⟨_,hlin,_,_⟩ := fixed k
    refine ⟨k,hm,?_⟩
    intro p hprime _ _ _ hsq hmod
    rw [← hlin] at hmod
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 2 (show _+2 ≡ 0+2 [MOD p] from hmod))
    have he := (Nat.dvd_prime_two_le hp hprime.two_le).mp hd
    rw [← he] at hsq
    nlinarith [hprime.two_le]
  · rintro ⟨k,hm,hsieve⟩
    let m := 6*k+q%6
    let s := m*q-2
    obtain ⟨hs,hlin,hmq,hs6⟩ := fixed k
    change 5<s at hs
    change s+2=6*q*k+(q%6)*q at hlin
    change s+2=m*q at hmq
    change s%6=5 at hs6
    refine ⟨k,hs,hm,?_⟩
    change s.Prime
    by_contra hcomp
    let p := s.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : s≠1)
    have hd : p ∣ s := Nat.minFac_dvd s
    have hsq : p^2 ≤ s := Nat.minFac_sq_le_self (by omega) hcomp
    have h5 : 5 ≤ p := by
      have h2 := hp.two_le
      by_contra! hsmall
      interval_cases p <;> first | omega | norm_num at hp
    have hn : p ≠ q := by
      intro he
      have hdq : q ∣ s := he ▸ hd
      have hall : q ∣ s+2 := hmq ▸ dvd_mul_left q m
      have hd2 : q ∣ 2 := (Nat.dvd_add_iff_right hdq).mpr hall
      have := Nat.le_of_dvd (by decide : 0<2) hd2
      omega
    have hlim : p < q^2 := by
      have hb := Nat.mul_le_mul_right q hm
      change m*q ≤ q^3*q at hb
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      nlinarith
    apply hsieve p hp h5 hn hlim hsq
    rw [← hlin]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).add_right 2

end PrimeDeadline

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H1_R1.H2 := PrimeDeadline.sieve_equiv
