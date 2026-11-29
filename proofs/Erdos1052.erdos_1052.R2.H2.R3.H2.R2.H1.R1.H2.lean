import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H2 := by
  intro c a hc ha S b u hS h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2c : 2 ∉ c.primeFactors := fun h2 => by
    have := (Nat.dvd_of_mem_primeFactors h2); rw [← even_iff_two_dvd] at this
    exact (Nat.not_even_iff_odd.2 hc) this
  have hpf : b.primeFactors = insert 2 c.primeFactors := by
    simp only [b]; rw [Nat.primeFactors_mul (by positivity) hc0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]; rfl
  have hfac : ∀ p, b.factorization p = (if p = 2 then a else 0) + c.factorization p := by
    intro p; simp only [b]
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two]
    by_cases hp : p = 2 <;> simp [hp]
  have hu : u = (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
    simp only [u]; rw [hpf, Finset.prod_insert h2c, hfac 2]
    simp only [if_true, Nat.factorization_eq_zero_of_not_dvd (fun h => h2c
      (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hc0⟩)), add_zero]
    rw [add_comm 1]; congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac p, if_neg (show ¬p = 2 from fun e => h2c (e ▸ hp)), zero_add]
  have hb2 : 2 ∣ b := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  refine ⟨?_, ?_⟩
  · have hX : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
      have : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ u * ∏ p ∈ S, (1 + p) :=
        Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd _ _) _
      rw [h] at this; convert this using 1; simp only [b]; ring
    refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ ?_) hX
    exact Nat.Coprime.prod_left fun q _ => (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  · intro r hr
    have hrp := (hS r hr).1
    have hdv : r ∣ u * ∏ p ∈ S, (1 + p) := by
      rw [h]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hr) _
    rw [hu, mul_assoc] at hdv
    rcases (Nat.Prime.dvd_mul hrp).1 hdv with h1 | h1
    · exact Or.inl h1
    rcases (Nat.Prime.dvd_mul hrp).1 h1 with h1 | h1
    · exact Or.inr (Or.inl h1)
    obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 h1
    refine Or.inr (Or.inr ⟨p, hp, ?_, hpd⟩)
    have hpp := (hS p hp).1
    have hp2 : p ≠ 2 := fun e => (hS p hp).2 (e ▸ hb2)
    have hle := Nat.le_of_dvd (by omega) hpd
    have hne : r ≠ p := fun e => by
      subst e; have := (Nat.dvd_add_right (dvd_refl r)).1 (by rwa [add_comm] at hpd)
      exact hrp.one_lt.ne' (Nat.dvd_one.1 this)
    have hne' : r ≠ 1 + p := fun e => by
      have := hpp.eq_two_or_odd'; rcases this with h | ⟨k, hk⟩
      · exact hp2 h
      · have : r = 2 := (hrp.even_iff).1 ⟨k + 1, by omega⟩
        have := hpp.two_le; omega
    omega
