import OMAReductions.R_Erdos366_erdos_366_R3

-- Step Erdos366.erdos_366.R3.H1: hypothesis H1 of reduction Erdos366.erdos_366.R3

/-! RESEARCH ATTEMPT (local). Elementary prime-divisor check. A prime p dividing A^3 X^2 divides A (then p^3 divides A^3) or X (then p^2 divides X^2), so A^3 X^2 is 2-full. For B^3 Y^2: if p divides B then p^3 divides B^3; otherwise p divides Y, and since B^2 Y is 2-full and p is coprime to B, p^2 divides Y, so p^4 divides Y^2. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y hA hB hX hY hf
  constructor
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ A ^ 3 * X ^ 2 := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
    · have hA' : p ∣ A := hpp.dvd_of_dvd_pow h
      have h1 : p ^ 2 ∣ A ^ 3 :=
        (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hA' 3)
      exact h1.mul_right _
    · have hX' : p ∣ X := hpp.dvd_of_dvd_pow h
      exact (pow_dvd_pow_of_dvd hX' 2).mul_left _
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ B ^ 3 * Y ^ 2 := Nat.dvd_of_mem_primeFactors hp
    by_cases hpB : p ∣ B
    · exact (pow_dvd_pow_of_dvd hpB 3).mul_right _
    · have hpY : p ∣ Y := by
        rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
        · exact absurd (hpp.dvd_of_dvd_pow h) hpB
        · exact hpp.dvd_of_dvd_pow h
      have hmem : p ∈ (B ^ 2 * Y).primeFactors :=
        Nat.mem_primeFactors.2 ⟨hpp, dvd_mul_of_dvd_right hpY _, by positivity⟩
      have h2 : p ^ 2 ∣ B ^ 2 * Y := hf p hmem
      have hcop : Nat.Coprime (p ^ 2) (B ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpB)
      have h2Y : p ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h2
      have h4 : p ^ 4 ∣ Y ^ 2 := by
        have := pow_dvd_pow_of_dvd h2Y 2
        rwa [← pow_mul] at this
      have h3 : p ^ 3 ∣ Y ^ 2 := (pow_dvd_pow p (by norm_num : 3 ≤ 4)).trans h4
      exact h3.mul_left _
