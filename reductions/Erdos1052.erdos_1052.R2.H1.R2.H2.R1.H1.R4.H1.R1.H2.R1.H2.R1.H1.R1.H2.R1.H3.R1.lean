import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Bound the number of recipients with many distinct contributors.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    let v := fun r q : ℕ => (r ^ n.factorization r + 1).factorization q
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      B < (n.primeFactors.filter (fun r => 0 < v r q)).card)).card ≤ B

-- Bound the number of recipients with two distinct heavy contributors.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    let v := fun r q : ℕ => (r ^ n.factorization r + 1).factorization q
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      ∃ r ∈ n.primeFactors, ∃ t ∈ n.primeFactors, r ≠ t ∧ B < v r q ∧ B < v t q)).card ≤ B

lemma residual_bound (s : Finset ℕ) (v : ℕ → ℕ) (a b : ℕ)
    (hc : (s.filter (fun r => 0 < v r)).card ≤ a)
    (hp : ¬ ∃ r ∈ s, ∃ t ∈ s, r ≠ t ∧ b < v r ∧ b < v t) :
    (∑ r ∈ s, v r) - s.sup v ≤ a * b := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image v hs
    have hsum : (∑ r ∈ s.erase m, v r) ≤ a * b := by
      let u := (s.erase m).filter (fun r => 0 < v r)
      have heq : (∑ r ∈ u, v r) = ∑ r ∈ s.erase m, v r := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro i hi hu
        simp [hi] at hu
        omega
      rw [← heq]
      calc
        _ ≤ ∑ _r ∈ u, b := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hie, _⟩ := Finset.mem_filter.mp hi
          obtain ⟨hne, his⟩ := Finset.mem_erase.mp hie
          by_contra! h
          exact hp ⟨i, his, m, hm, hne, h, h.trans_le (hmax i his)⟩
        _ = u.card * b := by simp
        _ ≤ a * b := by
          apply Nat.mul_le_mul_right
          apply le_trans (Finset.card_le_card (t := s.filter (fun r => 0 < v r)) ?_) hc
          intro i hi
          obtain ⟨he, hv⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase he, hv⟩
    have hadd := Finset.sum_erase_add _ v hm
    have hsup : v m ≤ s.sup v := Finset.le_sup hm
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a * b + a + b, ?_⟩
  intro n hn hc p hp ho hm he
  specialize ha n hn hc p hp ho hm (by omega)
  specialize hb n hn hc p hp ho hm (by omega)
  dsimp only at ha hb
  let v := fun r q : ℕ => (r ^ n.factorization r + 1).factorization q
  let many := n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
    a < (n.primeFactors.filter (fun r => 0 < v r q)).card)
  let pair := n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
    ∃ r ∈ n.primeFactors, ∃ t ∈ n.primeFactors, r ≠ t ∧ b < v r q ∧ b < v t q)
  refine (Finset.card_le_card (t := many ∪ pair) ?_).trans ?_
  swap
  · exact (Finset.card_union_le ..).trans ((Nat.add_le_add ha hb).trans (by omega))
  · intro q hq
    obtain ⟨hq, hqp, htwo, hlarge⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_union.mpr
    by_cases hmemb : q ∈ many
    · exact Or.inl hmemb
    right
    by_contra hpair
    have hcount : (n.primeFactors.filter (fun r => 0 < v r q)).card ≤ a :=
      le_of_not_gt fun h => hmemb (Finset.mem_filter.mpr ⟨hq, hqp, htwo, h⟩)
    have hbound := residual_bound n.primeFactors (fun r => v r q) a b hcount
      (fun h => hpair (Finset.mem_filter.mpr ⟨hq, hqp, htwo, h⟩))
    dsimp only [v] at hbound
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
