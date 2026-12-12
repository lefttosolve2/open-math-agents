import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H3 := by
  intro x b p R hR balance hp hpR q hq
  obtain ⟨prime, hb, h2⟩ := hR q hq
  let z := 2 * b * (∏ r ∈ R.erase q, r) * p
  have split : x * (1+p) = q * z := by
    rw [balance, ← mul_prod_erase R (fun r => r) hq]
    dsimp [z]
    ring
  have hz : ¬ q ∣ z := by
    intro hd
    rcases prime.dvd_mul.mp hd with hd|hd
    · rcases prime.dvd_mul.mp hd with hd|hd
      · rcases prime.dvd_mul.mp hd with hd|hd
        · exact h2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hd)
        · exact hb hd
      · obtain ⟨r, hr, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
        obtain ⟨hn, hr⟩ := mem_erase.mp hr
        exact hn ((Nat.prime_dvd_prime_iff_eq prime (hR r hr).1).mp hdiv).symm
    · have hqp := (Nat.prime_dvd_prime_iff_eq prime hp).mp hd
      exact hpR (hqp ▸ hq)
  constructor
  · intro hs hx
    obtain ⟨u, rfl⟩ := hx
    rw [mul_assoc] at split
    rw [← Nat.eq_of_mul_eq_mul_left prime.pos split] at hz
    exact hz (dvd_mul_of_dvd_right hs _)
  · intro hx
    exact (prime.dvd_mul.mp (show q ∣ x * (1+p) by rw [split]; exact dvd_mul_right _ _)).resolve_left hx
