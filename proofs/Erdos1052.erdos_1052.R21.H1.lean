import OMAReductions.R_Erdos1052_erdos_1052_R21

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R21.H1 := by
  have tele : ∀ (S : Finset ℕ) (e : ℕ → ℕ) (m : ℕ), Odd m → 3 ≤ m →
      (∀ q ∈ S, Odd q ∧ m ≤ q ∧ 1 ≤ e q) →
      (m - 1) * (∏ q ∈ S, (1 + q ^ e q)) ≤ (m + 2 * S.card - 1) * (∏ q ∈ S, q ^ e q) := by
    intro S e
    induction S using Finset.induction_on_min with
    | empty => intro _ _ _ _; simp
    | insert a s hlt ih =>
      intro m hm hm3 hS
      have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
      obtain ⟨⟨k, hk⟩, hma, hea⟩ := hS a (Finset.mem_insert_self a s)
      have hIH := ih (a + 2) ⟨k + 1, by omega⟩ (by omega) fun q hq => by
        obtain ⟨⟨j, hj⟩, _, heq⟩ := hS q (Finset.mem_insert_of_mem hq)
        have := hlt q hq; exact ⟨⟨j, hj⟩, by omega, heq⟩
      rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
      set P := ∏ q ∈ s, (1 + q ^ e q); set Q := ∏ q ∈ s, q ^ e q; set A := a ^ e a; set c := s.card
      rw [show a + 2 - 1 = a + 1 by omega, show a + 2 + 2 * c - 1 = a + 2 * c + 1 by omega] at hIH
      obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
      rw [show u + 1 + 2 * (c + 1) - 1 = u + 2 * c + 2 by omega, show u + 1 - 1 = u by omega]
      have h1 : (1 + A) * a ≤ (a + 1) * A := by
        have : a ≤ A := Nat.le_self_pow (by omega) a; nlinarith only [this]
      have h2 : u * (a + 2 * c + 1) ≤ (u + 2 * c + 2) * a := by nlinarith only [hma]
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a + 1))
      linarith only [Nat.mul_le_mul_left (u * (1 + A) * a) hIH,
        Nat.mul_le_mul_right Q (Nat.mul_le_mul h2 h1),
        show a * (a + 1) * (u * ((1 + A) * P)) = u * (1 + A) * a * ((a + 1) * P) by ring,
        show u * (1 + A) * a * ((a + 2 * c + 1) * Q) = u * (a + 2 * c + 1) * ((1 + A) * a) * Q by ring,
        show (u + 2 * c + 2) * a * ((a + 1) * A) * Q = a * (a + 1) * ((u + 2 * c + 2) * (A * Q)) by ring]
  refine ⟨tele, fun n hn ha4 hprod hpow => ?_⟩
  have hn0 : n ≠ 0 := hn.ne'
  have ha : 4 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).2 (by omega), hn0⟩
  have hsplit := (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
  have hpsplit := (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
  have hodd_mem : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ Odd p ∧ 1 ≤ n.factorization p := fun p hp => by
    have hpf := (Finset.mem_erase.1 hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hpp, hpp.odd_of_ne_two (Finset.mem_erase.1 hp).1,
      (hpp.dvd_iff_one_le_factorization hn0).1 (Nat.dvd_of_mem_primeFactors hpf)⟩
  have hne : (n.primeFactors.erase 2).Nonempty := Finset.nonempty_iff_ne_empty.2 fun hE => by
    rw [hE, Finset.prod_empty, mul_one] at hsplit
    have := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0); omega
  set pm := (n.primeFactors.erase 2).min' hne
  have hpmE : pm ∈ n.primeFactors.erase 2 := Finset.min'_mem _ hne
  obtain ⟨hpmp, hpmodd, _⟩ := hodd_mem pm hpmE
  have hmin : ∀ q ∈ n.primeFactors.erase 2, pm ≤ q := fun q hq => Finset.min'_le _ q hq
  refine ⟨pm, hpmE, hmin, ?_⟩
  have htel := tele (n.primeFactors.erase 2) n.factorization pm hpmodd
    (by have := hpmp.two_le; obtain ⟨k, hk⟩ := hpmodd; omega)
    fun q hq => ⟨(hodd_mem q hq).2.1, hmin q hq, (hodd_mem q hq).2.2⟩
  set X := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  set Y := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  set s := (n.primeFactors.erase 2).card; set T := 2 ^ n.factorization 2
  have hT16 : 16 ≤ T := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha
  have hbal : (1 + T) * X = 2 * T * Y := by rw [← hsplit, hprod, ← hpow, hpsplit]; ring
  have hYpos : 0 < Y := Finset.prod_pos fun p hp => pow_pos (hodd_mem p hp).1.pos _
  obtain ⟨u, hu⟩ : ∃ u, pm = u + 1 := ⟨pm - 1, by have := hpmp.two_le; omega⟩
  rw [show pm - 1 = u by omega, show pm + 2 * s - 1 = u + 2 * s by omega] at htel
  have hkey : u * (2 * T) ≤ (u + 2 * s) * (1 + T) := Nat.le_of_mul_le_mul_right (by
    linarith only [Nat.mul_le_mul_left (1 + T) htel,
      show u * (2 * T) * Y = (1 + T) * (u * X) by rw [mul_assoc, ← hbal]; ring,
      show (1 + T) * ((u + 2 * s) * Y) = (u + 2 * s) * (1 + T) * Y by ring]) hYpos
  rw [show pm - 1 = u by omega]
  nlinarith only [hkey, hT16]
