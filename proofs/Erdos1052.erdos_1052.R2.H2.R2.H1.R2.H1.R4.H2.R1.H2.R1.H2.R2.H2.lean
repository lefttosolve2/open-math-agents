import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2

/-! Finiteness of bounded-length tuples satisfying the unitary balance equation. -/

private lemma tuple_bound (n : ℕ) : ∃ B : ℕ, ∀ x : Fin n → ℕ,
    (∀ i, 0 < x i) → (∏ i, (1 + x i)) = 2 * ∏ i, x i → (∏ i, x i) ≤ B := by
  classical
  let T : Set (Fin n → ℕ) := {x | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}
  have finite : T.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hle
    change (∀ i, 0 < x i) ∧ _ at hx
    change (∀ i, 0 < y i) ∧ _ at hy
    obtain ⟨i, hi⟩ : ∃ i, x i < y i := by
      by_contra! hall
      exact hne (le_antisymm hle hall)
    have strict : (∏ i, (1 + y i) * x i) < ∏ i, (1 + x i) * y i := by
      apply Finset.prod_lt_prod
      · intro j _
        exact Nat.mul_pos (by omega) (hx.1 j)
      · intro j _
        simpa only [add_mul, one_mul, mul_comm (y j) (x j)] using
          (Nat.add_le_add_right (hle j) (x j * y j))
      · exact ⟨i, Finset.mem_univ _, by simpa only [add_mul, one_mul, mul_comm (y i) (x i)] using
          (Nat.add_lt_add_right hi (x i * y i))⟩
    simp only [Finset.prod_mul_distrib, hx.2, hy.2] at strict
    nlinarith
  refine ⟨finite.toFinset.sup (fun x => ∏ i, x i), ?_⟩
  intro x hp he
  exact Finset.le_sup (f := fun x => ∏ i, x i) (finite.mem_toFinset.mpr ⟨hp, he⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro c hc _ K
  choose bound hbound using tuple_bound
  let N := 1 + c.primeFactors.card + K
  refine ⟨(Finset.range (N + 1)).sup bound, ?_⟩
  intro a S b u ha _ _ hp he hs
  have hc0 : c ≠ 0 := by obtain ⟨t, ht⟩ := hc; omega
  have hb : b ≠ 0 := mul_ne_zero (by positivity) hc0
  let I := (↥b.primeFactors) ⊕ (↥S)
  let e := Fintype.equivFin I
  let v : I → ℕ := Sum.elim (fun p => (p : ℕ) ^ b.factorization p) (fun p => p.val)
  have hv : ∀ i, 0 < v i := by
    rintro (p | p)
    · exact pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
    · exact (hp _ p.property).1.pos
  have den : (∏ i, v i) = b * ∏ p ∈ S, p := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Nat.prod_primeFactors_coe_pow_factorization hb).symm
      (Finset.prod_coe_sort S id)
  have num : (∏ i, (1 + v i)) = u * ∏ p ∈ S, (1 + p) := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.prod_coe_sort b.primeFactors (fun p => 1 + p ^ b.factorization p))
      (Finset.prod_coe_sort S (fun p => 1 + p))
  have balance : (∏ i, (1 + v i)) = 2 * ∏ i, v i := by rw [num, den, he, mul_assoc]
  have lim := hbound (Fintype.card I) (fun i => v (e.symm i)) (fun i => hv _) (by
    simpa only [e.symm.prod_comp (fun i => 1 + v i), e.symm.prod_comp v] using balance)
  rw [e.symm.prod_comp v, den] at lim
  have card : Fintype.card I ≤ N := by
    simp only [I, Fintype.card_sum, Fintype.card_coe, N, b, Nat.primeFactors_mul (by positivity : 2 ^ a ≠ 0) hc0,
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_two]
    have := Finset.card_union_le ({2} : Finset ℕ) c.primeFactors
    simp only [Finset.card_singleton] at this
    omega
  have ps : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p h => (hp p h).1.pos)
  calc
    a ≤ 2 ^ a := Nat.le_of_lt (Nat.lt_two_pow_self)
    _ ≤ b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc0)
    _ ≤ b * ∏ p ∈ S, p := Nat.le_mul_of_pos_right _ ps
    _ ≤ bound _ := lim
    _ ≤ _ := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))
