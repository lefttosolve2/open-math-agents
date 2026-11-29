import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

private theorem prime_in_certificate {q : ℕ} (hq : q.Prime)
    (factors : List (ℕ × ℕ)) (hprime : ∀ r ∈ factors, r.1.Prime)
    (hd : q ∣ (factors.map fun r => r.1 ^ r.2).prod) :
    ∃ r ∈ factors, q = r.1 := by
  induction factors with
  | nil =>
      exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rs ih =>
      rw [List.map_cons, List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · exact ⟨r, by simp, (Nat.prime_dvd_prime_iff_eq hq (hprime r (by simp))).mp
          (hq.dvd_of_dvd_pow h)⟩
      · obtain ⟨s, hs, he⟩ := ih (fun t ht => hprime t (List.mem_cons_of_mem _ ht)) h
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

private theorem certified_prime (p a : ℕ) (factors : List (ℕ × ℕ))
    (hfac : p - 1 = (factors.map fun r => r.1 ^ r.2).prod)
    (hprime : ∀ r ∈ factors, r.1.Prime)
    (hfull : (a : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ r ∈ factors, (a : ZMod p) ^ ((p - 1) / r.1) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨r, hr, rfl⟩ := prime_in_certificate hq factors hprime hd
  exact hproper r hr

private theorem prime_175697857409 : Nat.Prime 175697857409 := by
  refine certified_prime 175697857409 3 [(2, 7), (229, 1), (1327, 1), (4517, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_21163672769 : Nat.Prime 21163672769 := by
  refine certified_prime 21163672769 3 [(2, 6), (7, 1), (79, 1), (283, 1), (2113, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_28903012993 : Nat.Prime 28903012993 := by
  refine certified_prime 28903012993 11 [(2, 7), (3, 2), (7, 3), (193, 1), (379, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_26766067896961 : Nat.Prime 26766067896961 := by
  refine certified_prime 26766067896961 17 [(2, 7), (3, 1), (5, 1), (7, 1), (181, 1), (313, 1), (35153, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({229, 283, 379, 313} : Finset ℕ), m % (16 * k) = 8 * k) :
    False := by
  have supported : ∀ q : ℕ, q.Prime → q ∣ 3 ^ e → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨fromParent, fromSeed, uniqueParent, _⟩ := facts hP supported hbalance
  have outsideThree : ∀ {q : ℕ}, q ≠ 3 → q ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨k, hk, hresidue⟩ := hclass
  have seedDivisor : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    have h : m % (2 * (8 * k)) = 8 * k := by simpa [← Nat.mul_assoc] using hresidue
    simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- Two prime divisors of the seed both supply 5.
    have hSmall : 43969 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) (seed_dvd (by reduce_mod_char : (2 : ZMod 43969) ^ (8 * 229) = -1) |>.trans seedDivisor)
    have hLarge : 175697857409 ∈ P := fromSeed _ prime_175697857409 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 175697857409) ^ (8 * 229) = -1) |>.trans seedDivisor)
    exact (by norm_num : 43969 ≠ 175697857409) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSmall _ hLarge (by norm_num) (by norm_num))
  · -- The two branches below 21163672769 supply 7 via 11311 and 83.
    have hSeed : 21163672769 ∈ P := fromSeed _ prime_21163672769 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 21163672769) ^ (8 * 283) = -1) |>.trans seedDivisor)
    have hBranch : 1327 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSeed (by norm_num)
    have hLeft : 11311 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSeed (by norm_num)
    have hRight : 83 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hBranch (by norm_num)
    exact (by norm_num : 11311 ≠ 83) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hLeft _ hRight (by norm_num) (by norm_num))
  · -- Both 197 and 43 supply 11.
    have hSeed : 28903012993 ∈ P := fromSeed _ prime_28903012993 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 28903012993) ^ (8 * 379) = -1) |>.trans seedDivisor)
    have hFermat : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 379) = -1) |>.trans seedDivisor)
    have hLeft : 197 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSeed (by norm_num)
    have hRight : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hFermat (by norm_num)
    exact (by norm_num : 197 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hLeft _ hRight (by norm_num) (by norm_num))
  · -- The two branches below 26766067896961 both supply 5.
    have hSeed : 26766067896961 ∈ P := fromSeed _ prime_26766067896961 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 26766067896961) ^ (8 * 313) = -1) |>.trans seedDivisor)
    have hLeft : 541579 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSeed (by norm_num)
    have hRight : 24711139 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hSeed (by norm_num)
    exact (by norm_num : 541579 ≠ 24711139) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ hLeft _ hRight (by norm_num) (by norm_num))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2.H3 := by
  refine ⟨0, fun n h hiff hclass => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq hq2 hq3
    have hp := Nat.prime_of_mem_primeFactors hq
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have hle : ¬ 2 ≤ n.factorization q := fun he =>
      hq3 ((hiff q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3 (by decide) simple
  rw [← Nat.factorization_def n Nat.prime_two] at hclass
  exact (incompatible_classes hP hbalance hclass).elim
