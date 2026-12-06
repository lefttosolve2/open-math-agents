import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3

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

private theorem prime_50695961 : Nat.Prime 50695961 := by
  refine certified_prime 50695961 6 [(2, 3), (5, 1), (7, 1), (331, 1), (547, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_16913794860353 : Nat.Prime 16913794860353 := by
  refine certified_prime 16913794860353 3 [(2, 6), (13, 1), (401, 1), (50695961, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_50695961
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_5316192419977633 : Nat.Prime 5316192419977633 := by
  refine certified_prime 5316192419977633 5 [(2, 5), (3, 1), (41, 1), (347, 1), (709, 1), (1009, 1), (5441, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_36883872251 : Nat.Prime 36883872251 := by
  refine certified_prime 36883872251 7 [(2, 1), (5, 3), (1733, 1), (85133, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_38134973197753921 : Nat.Prime 38134973197753921 := by
  refine certified_prime 38134973197753921 7 [(2, 6), (3, 2), (5, 1), (359, 1), (36883872251, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_36883872251
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_269259496138438753 : Nat.Prime 269259496138438753 := by
  refine certified_prime 269259496138438753 11 [(2, 5), (3, 1), (47, 1), (367, 1), (76961, 1), (2112833, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({401, 347, 359, 367} : Finset ℕ), m % (16 * k) = 8 * k) :
    False := by
  have supported : ∀ q : ℕ, q.Prime → q ∣ 3 ^ e → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨fromParent, fromSeed, uniqueParent, _, _, noSquare, _⟩ := facts hP supported hbalance
  have outsideThree : ∀ {q : ℕ}, q ≠ 3 → q ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨k, hk, hresidue⟩ := hclass
  have seedDivisor : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    have h : m % (2 * (8 * k)) = 8 * k := by simpa [← Nat.mul_assoc] using hresidue
    simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- The residue class k = 401.
    have h16913794860353 : 16913794860353 ∈ P := fromSeed _ prime_16913794860353 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 16913794860353) ^ (8 * 401) = -1) |>.trans seedDivisor)
    exact noSquare 7 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h16913794860353 (by norm_num)
  · -- The residue class k = 347.
    have h5316192419977633 : 5316192419977633 ∈ P := fromSeed _ prime_5316192419977633 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 5316192419977633) ^ (8 * 347) = -1) |>.trans seedDivisor)
    have h48953 : 48953 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h5316192419977633 (by norm_num)
    have h199 : 199 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h48953 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h199 (by norm_num)
  · -- The residue class k = 359.
    have h11489 : 11489 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 11489) ^ (8 * 359) = -1) |>.trans seedDivisor)
    have h38134973197753921 : 38134973197753921 ∈ P := fromSeed _ prime_38134973197753921 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 38134973197753921) ^ (8 * 359) = -1) |>.trans seedDivisor)
    have h29 : 29 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h38134973197753921 (by norm_num)
    exact (by norm_num : 11489 ≠ 29) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h11489 _ h29 (by norm_num) (by norm_num))
  · -- The residue class k = 367.
    have h269259496138438753 : 269259496138438753 ∈ P := fromSeed _ prime_269259496138438753 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 269259496138438753) ^ (8 * 367) = -1) |>.trans seedDivisor)
    exact noSquare 13 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h269259496138438753 (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H1 := by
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
