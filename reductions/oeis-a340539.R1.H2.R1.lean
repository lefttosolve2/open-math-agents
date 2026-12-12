import OMAReductions.R_oeis_a340539_R1

/-!
# Prime pairs in either order

Verify the small degrees separately. The remaining problem asks for a
prime triple in a specified interval. We check admissibility explicitly:
no prime divides the product of the three linear forms for all inputs.
For B = 10^n, the three test inputs 1, P, 2P already suffice.
-/

namespace OMA.R_oeis_a340539_R1_H2_R1

open OMA.S_oeis_a340539

def H1 : Prop := ∀ n P : ℕ, 2 ≤ n → n ≤ 16 →
    IsLeast {p : ℕ | p.Prime ∧ 10^(n-1) ≤ p} P → ∃ q : ℕ, Good n P q

def H2 : Prop := ∀ n P : ℕ, 17 ≤ n → n ≤ 28 →
    IsLeast {p : ℕ | p.Prime ∧ 10^(n-1) ≤ p} P → ∃ q : ℕ, Good n P q

def H3 : Prop := ∀ n P : ℕ, 29 ≤ n →
    IsLeast {p : ℕ | p.Prime ∧ 10^(n-1) ≤ p} P →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, ¬ r ∣ t * (P * 10^n + t) * (t * 10^n + P)) →
    ∃ q : ℕ, Good n P q

private theorem admissible (B P : ℕ) (hB : 2 ∣ B) (hp : P.Prime) (hc : ¬ P ∣ B) :
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ¬ r ∣ t * (P*B+t) * (t*B+P) := by
  intro r hr
  by_cases h : r ∣ P
  · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    subst r
    refine ⟨1, ?_⟩
    rw [one_mul, one_mul, hp.dvd_mul]
    rintro (h|h)
    · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right P B)).mp h)
    · exact hc ((Nat.dvd_add_left (dvd_refl P)).mp h)
  by_cases hb : r ∣ B + 1
  · have h2 : ¬r ∣ 2 := by
      intro hr2
      have e := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      subst r
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hB).mp hb)
    have h1 : r ∣ P*B + P := by
      simpa only [mul_add, mul_one] using dvd_mul_of_dvd_right hb P
    refine ⟨2*P, ?_⟩
    rw [hr.dvd_mul, hr.dvd_mul, hr.dvd_mul]
    rintro (((h'|h')|h')|h')
    · exact h2 h'
    · exact h h'
    · rw [two_mul, ← add_assoc] at h'
      exact h ((Nat.dvd_add_right h1).mp h')
    · have hv := dvd_mul_of_dvd_right h1 2
      rw [show 2*(P*B+P) = (2*P*B+P)+P by ring] at hv
      exact h ((Nat.dvd_add_right h').mp hv)
  · refine ⟨P, ?_⟩
    have h' : ¬ r ∣ P*B + P := by
      rw [show P*B + P = P*(B+1) by ring, hr.dvd_mul]
      exact not_or.mpr ⟨h,hb⟩
    simp only [hr.dvd_mul, h, h', or_self, not_false_eq_true]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340539_R1.H2 := by
  intro small middle large n P hn hP
  by_cases hs : n ≤ 16
  · exact small n P hn hs hP
  by_cases hm : n ≤ 28
  · exact middle n P (by omega) hm hP
  have hp : P.Prime := hP.1.1
  have hgt : 10 < P := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ n-1)
    exact lt_of_lt_of_le (by decide : 10 < 10^2) (h.trans hP.1.2)
  apply large n P (by omega) hP
  apply admissible _ _ (dvd_pow (by decide : 2 ∣ 10) (by omega)) hp
  intro h
  exact hgt.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

end OMA.R_oeis_a340539_R1_H2_R1
