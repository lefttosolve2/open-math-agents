import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1

/-! Each odd witness prime can divide at most one of the selected shifted factors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1.H1 := by
  classical
  intro n hn Q T hQ hT
  let witness (p : T) := ((hT p p.property).2.2).choose
  have spec (p : T) : witness p ∈ Q ∧ witness p ∣ p.val + 1 :=
    ((hT p p.property).2.2).choose_spec
  let g (p : T) : Q := ⟨witness p, (spec p).1⟩
  rw [← Fintype.card_coe T, ← Fintype.card_coe Q]
  apply Fintype.card_le_of_injective g
  intro p r heq
  apply Subtype.ext
  by_contra distinct
  let q := witness p
  have same : q = witness r := congrArg Subtype.val heq
  obtain ⟨prime, odd, hsq⟩ := hQ q (spec p).1
  let f := fun i : ℕ => 1 + i ^ n.factorization i
  have divides (i : T) : witness i ∣ f i := by
    simpa [f, (hT i i.property).2.1, Nat.add_comm] using (spec i).2
  have hr : r.val ∈ n.primeFactors.erase p.val :=
    Finset.mem_erase.mpr ⟨Ne.symm distinct, (hT r r.property).1⟩
  have square : q ^ 2 ∣ ∏ i ∈ n.primeFactors, f i := by
    rw [← Finset.mul_prod_erase _ f (hT p p.property).1,
      ← Finset.mul_prod_erase _ f hr, ← Nat.mul_assoc, pow_two]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (divides p) (same ▸ divides r)) _
  change q ^ 2 ∣ ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) at square
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at square
  have cop : q.Coprime 2 := (Nat.coprime_primes prime Nat.prime_two).mpr odd
  exact hsq ((cop.pow_left 2).dvd_of_dvd_mul_left square)
