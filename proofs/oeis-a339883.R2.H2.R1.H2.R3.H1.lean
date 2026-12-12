import OMAReductions.R_oeis_a339883_R2_H2_R1_H2_R3

namespace A339883RepeatedFactor

private theorem totient_supplies {a b p : ℕ} (hp : p.Prime) (hpa : p^2 ∣ a)
    (hpb : ¬ p ∣ b) (he : a.totient = b.totient) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ p ∣ q-1 := by
  have hz : (p^2).totient = p*(p-1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hpt : p ∣ a.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hpa)
    rw [hz]
    exact dvd_mul_right p _
  have hprod : p ∣ b * ∏ q ∈ b.primeFactors, (q-1) := by
    rw [← Nat.totient_mul_prod_primeFactors, ← he]
    exact dvd_mul_of_dvd_left hpt _
  have hd := (hp.dvd_mul.mp hprod).resolve_left hpb
  obtain ⟨q,hq,hqdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q-1)).mp hd
  exact ⟨q,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,hqdiv⟩

private theorem progression {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : p%3=2) (hq3 : q%3=2) (hd : p ∣ q-1) :
    ∃ t : ℕ, q = 6*p*t+2*p+1 := by
  obtain ⟨k,hk⟩ := hd
  have hqeq : q = p*k+1 := by
    have := hq.pos
    omega
  have hp2 := Nat.odd_iff.mp hp
  have hq2 := Nat.odd_iff.mp hq
  have hk2 : k%2=0 := by
    have hm := congrArg (fun n : ℕ => n%2) hqeq
    change q%2 = (p*k+1)%2 at hm
    rw [Nat.add_mod (p*k) 1 2, Nat.mul_mod p k 2, hp2, hq2] at hm
    omega
  have hk3 : k%3=2 := by
    have hm := congrArg (fun n : ℕ => n%3) hqeq
    change q%3 = (p*k+1)%3 at hm
    rw [Nat.add_mod (p*k) 1 3, Nat.mul_mod p k 3, hp3, hq3] at hm
    omega
  refine ⟨k/6, ?_⟩
  have hsplit : k = 6*(k/6)+2 := by omega
  have h := congrArg (fun t : ℕ => p*t+1) hsplit
  change p*k+1 = p*(6*(k/6)+2)+1 at h
  rw [hqeq,h]
  ring

theorem solution : OMA.R_oeis_a339883_R2_H2_R1_H2_R3.H1 := by
  intro m ho hleft hright he
  have hor : Odd (m+6) := ho.add_even (by decide : Even 6)
  have separated {p : ℕ} (hp : p.Prime) (hl : p ∣ m) (hr : p ∣ m+6) : False := by
    have hd : p ∣ 6 := by simpa using Nat.dvd_sub hr hl
    have hmod := hleft p hp hl
    have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hl)
    have hl := hp.two_le
    have hu := Nat.le_of_dvd (by decide : 0 < 6) hd
    have eq : p = 5 := by omega
    exact (by decide : ¬ 5 ∣ 6) (eq ▸ hd)
  constructor
  · intro p hp hSq
    have hpd : p ∣ m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hSq
    obtain ⟨q,hq,hqd,hqone⟩ := totient_supplies hp hSq (separated hp hpd) he
    obtain ⟨t,ht⟩ := progression (Odd.of_dvd_nat ho hpd) (Odd.of_dvd_nat hor hqd)
      (hleft p hp hpd) (hright q hq hqd) hqone
    exact ⟨q,t,hq,hqd,ht⟩
  · intro p hp hSq
    have hpd : p ∣ m+6 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hSq
    obtain ⟨q,hq,hqd,hqone⟩ := totient_supplies hp hSq (fun h => separated hp h hpd) he.symm
    obtain ⟨t,ht⟩ := progression (Odd.of_dvd_nat hor hpd) (Odd.of_dvd_nat ho hqd)
      (hright p hp hpd) (hleft q hq hqd) hqone
    exact ⟨q,t,hq,hqd,ht⟩

end A339883RepeatedFactor

theorem OMA.solution : OMA.R_oeis_a339883_R2_H2_R1_H2_R3.H1 :=
  A339883RepeatedFactor.solution
