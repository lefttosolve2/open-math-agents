import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# The shared prime 5 below twelve times the totient
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

If 5 divides both m and φ(m), write m=5x and φ(m)=5t.
The earlier branches dispose of any repeated factor 5 and
any additional shared odd prime. Thus x and t are coprime.
The new range 8t ≤ x < 12t corresponds to the part not
covered by the single-prime bound for 5.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ x t : ℕ, Odd x → 4 ∣ t → x.Coprime t → 8*t ≤ x → x < 12*t →
    ∃ n : ℕ, 0 < n ∧ (5*x+n) ∣ (5*t)*n.totient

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
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro good rest m hm ho many lo fifteen triple pairs modular support limit first second hd hs
  by_contra none
  apply none
  refine rest m hm ho many lo fifteen triple pairs modular support ?_ limit first second hd hs
  intro dm df
  by_contra! lt
  have four := Nat.totient_dvd_of_dvd dm
  rw [show Nat.totient 5=4 by decide] at four
  obtain ⟨x,ex⟩ := dm
  obtain ⟨t,et⟩ := df
  have ox : Odd x := ho.of_dvd_nat ⟨5,by rw [ex,mul_comm]⟩
  have cop : x.Coprime t := by
    by_contra no
    obtain ⟨p,pr,px,pt⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have ne : p≠2 := by rintro rfl;exact ox.not_two_dvd_nat px
    have pf : p ∣ m.totient := by rw [et];exact dvd_mul_of_dvd_right pt _
    by_cases h3 : p=3
    · subst p
      exact fifteen (by omega) (by omega) (by omega)
    by_cases h5 : p=5
    · subst p
      have small := limit 5 1 pr ne (by change 25 ∣ m;omega) pf
      rw [show Nat.totient (5^(1+1))=20 by decide] at small
      omega
    have low := pr.two_le
    have op := (pr.odd_of_ne_two ne).not_two_dvd_nat
    have pm : p ∣ m := by rw [ex];exact dvd_mul_of_dvd_right px _
    have small := limit p 0 pr ne (by simpa using pm) pf
    rw [pow_one,Nat.totient_prime pr] at small
    exact lt.not_ge ((Nat.mul_le_mul_right _ (by omega : 12 ≤ 2*(p-1))).trans small)
  obtain ⟨n,hn,test⟩ := good x t ox (by omega) cop (by omega) (by omega)
  rw [← ex,← et] at test
  apply none
  refine ⟨n,hn,?_,test⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp test
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
