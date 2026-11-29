import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1

/-! A finite Ramsey bound splits the interval into two homogeneous-family problems. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      ∀ x : ℕ, ∀ S ⊆ F.filter (fun p => x ≤ p ∧ p < 2 * x),
        (∀ p ∈ S, ∀ t ∈ S, p ≠ t → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p + 1 ∧ r ∣ t + 1)) → S.card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      ∀ x : ℕ, ∀ S ⊆ F.filter (fun p => x ≤ p ∧ p < 2 * x),
        (∀ p ∈ S, ∀ t ∈ S, p ≠ t → ¬ (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p + 1 ∧ r ∣ t + 1)) → S.card ≤ B

-- Finite Ramsey bound by splitting at the neighbors of one vertex.
lemma homogeneous (R : ℕ → ℕ → Prop) (hs : ∀ i j, R i j → R j i)
    (a b : ℕ) (S : Finset ℕ) (h : 2 ^ (a + b) ≤ S.card) :
    (∃ T ⊆ S, a ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j) ∨
    (∃ T ⊆ S, b ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) := by
  classical
  induction a generalizing b S with
  | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
  | succ a ia =>
    induction b generalizing S with
    | zero => exact Or.inr ⟨∅, by simp, by simp, by simp⟩
    | succ b ib =>
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)
      let U := S.erase v
      let A := U.filter (R v)
      let D := U.filter (fun i => ¬ R v i)
      have hA : A ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hD : D ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have split : A.card + D.card = S.card - 1 := by
        rw [← Finset.card_erase_of_mem hv]
        exact Finset.card_filter_add_card_filter_not (R v)
      have large : 2 ^ (a + (b + 1)) ≤ A.card ∨ 2 ^ ((a + 1) + b) ≤ D.card := by
        rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, pow_succ] at h
        rw [show a + 1 + b = a + (b + 1) by omega]
        omega
      rcases large with ha | hd
      · rcases ia (b + 1) A ha with ⟨T, ht, hc, hr⟩ | ⟨T, ht, hc, hr⟩
        · have get := fun i (hi : i ∈ T) => Finset.mem_filter.mp (ht hi : i ∈ A)
          have hvT : v ∉ T := fun hi => (Finset.mem_erase.mp (get v hi).1).1 rfl
          refine Or.inl ⟨insert v T, Finset.insert_subset hv (ht.trans hA), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvT]
            omega
          · intro i hi j hj hij
            rcases Finset.mem_insert.mp hi with ei | hi <;>
              rcases Finset.mem_insert.mp hj with ej | hj
            · exact (hij (ei.trans ej.symm)).elim
            · exact ei.symm ▸ (get j hj).2
            · exact ej.symm ▸ hs _ _ (get i hi).2
            · exact hr i hi j hj hij
        · exact Or.inr ⟨T, ht.trans hA, hc, hr⟩
      · rcases ib D hd with ⟨T, ht, hc, hr⟩ | ⟨T, ht, hc, hr⟩
        · exact Or.inl ⟨T, ht.trans hD, hc, hr⟩
        · have get := fun i (hi : i ∈ T) => Finset.mem_filter.mp (ht hi : i ∈ D)
          have hvT : v ∉ T := fun hi => (Finset.mem_erase.mp (get v hi).1).1 rfl
          refine Or.inr ⟨insert v T, Finset.insert_subset hv (ht.trans hD), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvT]
            omega
          · intro i hi j hj hij
            rcases Finset.mem_insert.mp hi with ei | hi <;>
              rcases Finset.mem_insert.mp hj with ej | hj
            · exact (hij (ei.trans ej.symm)).elim
            · exact ei.symm ▸ (get j hj).2
            · subst j
              exact fun hij' => (get i hi).2 (hs _ _ hij')
            · exact hr i hi j hj hij

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨2 ^ ((a + 1) + (b + 1)), fun n hn q hq ho he d hd x => ?_⟩
  by_contra! h
  let R := fun (p t : ℕ) => (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p + 1 ∧ r ∣ t + 1)
  have hs : ∀ i j, R i j → R j i := by
    rintro i j ⟨r, hp, ho, hi, hj⟩
    exact ⟨r, hp, ho, hj, hi⟩
  rcases homogeneous R hs (a + 1) (b + 1) _ h.le with
    ⟨T, ht, hc, hr⟩ | ⟨T, ht, hc, hr⟩
  · have := ha n hn q hq ho he d hd x T ht hr
    omega
  · have := hb n hn q hq ho he d hd x T ht hr
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
