import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Shared odd primes below twelve times the totient
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

The earlier branches already cover shared primes 5 and larger.
Write m=3x and φ(m)=3t to isolate the remaining prime 3. The
six-shift lemma applies since the large ratio m/φ(m) forces at
least six distinct odd prime factors and therefore 64 divides t.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ x t : ℕ, Odd x → 64 ∣ t → 8*t ≤ x → x < 12*t →
    ∃ n : ℕ, 0 < n ∧ (3*x+n) ∣ 3*t*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    8*m.totient ≤ m → (m < 16*m.totient → 15 ∣ m → ¬ 15 ∣ m.totient) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 3*p ∣ m → 3*p ∣ m.totient → 4*(p-1)*m.totient ≤ m) →
    (∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q → p*q ∣ m → p*q ∣ m.totient →
      2*((p-1)*(q-1))*m.totient ≤ m) →
    (∀ d x y r : ℕ, ∀ S : Finset ℕ,
      m=d*x → d*y=d.totient*m.totient → Odd x → 2 ∣ y →
      r ∣ 3*y → 1%r ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, (a*b)%r ∈ S ∧ ¬ r ∣ a+b) →
      (∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ y → p%r ∈ S) → 2*y ≤ x) →
    (∀ d x t : ℕ,
      m=d*x → d*(2*t)=d.totient*m.totient → Odd x → 8 ∣ t → (3 ∣ d ∨ 3 ∣ t) →
      d.totient ∣ t → (d.primeFactors.filter (fun p => ¬ p ∣ t)).card ≤ 2 → 4*t ≤ x) →
    (5 ∣ m → 5 ∣ m.totient → 12*m.totient ≤ m) →
    (m < 12*m.totient → m.Coprime m.totient) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1
open Finset

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private theorem size {m : ℕ} (pos : 0 < m) (ho : Odd m) (lo : 8*m.totient ≤ m) :
    64 ∣ m.totient := by
  apply two_power (k:=6) ho
  by_contra! few
  let S := m.primeFactors
  have each (p : ℕ) (hp : p ∈ S) : 2*p ≤ 3*(p-1) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have := pr.two_le
    have ne : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have ratio := Finset.prod_le_prod' each
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at ratio
  have test : 3^S.card < 8*2^S.card :=
    (by decide : ∀ i : Fin 6, 3^i.val < 8*2^i.val) ⟨S.card,few⟩
  have low := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (2^S.card),mul_assoc,← mul_assoc m,mul_comm m (3^S.card),
    mul_assoc,← Nat.totient_mul_prod_primeFactors] at low
  have positive := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) pos
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using low :
    2^S.card*m*(∏ p ∈ S,p) ≤ 3^S.card*m.totient*(∏ p ∈ S,p)) positive
  have high := Nat.mul_lt_mul_of_pos_right test (Nat.totient_pos.mpr pos)
  rw [mul_comm 8 _,mul_assoc] at high
  exact high.not_ge ((Nat.mul_le_mul_left _ lo).trans rel)

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro good rest m hm ho many lo fifteen triple pairs modular support five limit first second hd hs
  by_contra none
  apply none
  refine rest m hm ho many lo fifteen triple pairs modular support five ?_ limit first second hd hs
  intro lt
  by_contra no
  obtain ⟨p,pr,dm,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have ne : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat dm
  by_cases p3 : p=3
  · subst p
    have full := size (by omega) ho lo
    obtain ⟨x,ex⟩ := dm
    obtain ⟨t,et⟩ := df
    have ox : Odd x := ho.of_dvd_nat ⟨3,by rw [ex,mul_comm]⟩
    obtain ⟨n,hn,test⟩ := good x t ox (by omega) (by omega) (by omega)
    rw [← ex,← et] at test
    apply none
    refine ⟨n,hn,?_,test⟩
    intro prime
    have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp test
    exact hs (m+n) raw (by omega) (by simpa using prime)
  by_cases p5 : p=5
  · subst p
    exact lt.not_ge (five dm df)
  have low := pr.two_le
  have op := (pr.odd_of_ne_two ne).not_two_dvd_nat
  have small := limit p 0 pr ne (by simpa using dm) df
  rw [pow_one,Nat.totient_prime pr] at small
  exact lt.not_ge ((Nat.mul_le_mul_right _ (by omega : 12 ≤ 2*(p-1))).trans small)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
