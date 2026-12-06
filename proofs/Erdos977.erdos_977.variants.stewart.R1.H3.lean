import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1.H3 := by
  intro n hn
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro _
      rw [Finset.prod_empty, Finset.prod_empty, Finset.card_empty, Nat.zero_add, Nat.mul_one]
    | insert a s ha ih =>
      intro hp
      have ha_not : a ∉ s := by
        intro hmem
        exact Nat.lt_irrefl a (ha a hmem)
      have hpa : a.Prime := hp a (Finset.mem_insert_self a s)
      have h1 := ih fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hsub : s ⊆ Finset.Ico 2 a := by
        intro q hq
        exact Finset.mem_Ico.mpr ⟨(hp q (Finset.mem_insert_of_mem hq)).two_le, ha q hq⟩
      have hscard : s.card ≤ a - 2 := by
        rw [← Nat.card_Ico 2 a]
        exact Finset.card_le_card hsub
      have hc : s.card + 1 ≤ a - 1 := by
        have heq : (a - 2) + 1 = a - 1 := by
          rw [← Nat.add_sub_cancel ((a - 2) + 1) 1, Nat.add_assoc, Nat.sub_add_cancel hpa.two_le]
        rw [← heq]
        exact Nat.add_le_add_right hscard 1
      rw [Finset.prod_insert ha_not, Finset.prod_insert ha_not,
        Finset.card_insert_of_notMem ha_not]
      let P := ∏ p ∈ s, p
      let Q := ∏ p ∈ s, (p - 1)
      let c := s.card + 1
      let m := a - 1
      calc
        a * P = (m + 1) * P := by rw [← Nat.sub_add_cancel hpa.one_le]
        _ ≤ (m + 1) * (c * Q) := Nat.mul_le_mul_left _ h1
        _ = ((m + 1) * c) * Q := by rw [← Nat.mul_assoc]
        _ = (m * c + 1 * c) * Q := by rw [Nat.add_mul]
        _ = (m * c + c) * Q := by rw [Nat.one_mul]
        _ ≤ (m * c + m) * Q :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left hc (m * c))
        _ = (m * (c + 1)) * Q := by
          rw [← show m * (c + 1) = m * c + m by rw [Nat.mul_add, Nat.mul_one]]
        _ = ((c + 1) * m) * Q := by rw [Nat.mul_comm m (c + 1)]
        _ = (c + 1) * (m * Q) := by rw [Nat.mul_assoc]
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const (s := n.primeFactors) (b := 2)]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hcard : n.primeFactors.card ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le Nat.one_lt_two
      (hpow.trans (Nat.le_of_dvd (Nat.succ_le_iff.mp hn) (Nat.prod_primeFactors_dvd n)))
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  refine Nat.le_of_mul_le_mul_right ?_ hQ
  rw [← Nat.totient_mul_prod_primeFactors n, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _
    ((hprod _ fun p hp => Nat.prime_of_mem_primeFactors hp).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1)))
