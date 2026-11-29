import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Count the different orders, indexed by their half-orders e.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ r ∈ n.primeFactors, (n.primeFactors.image (fun q => n.factorization q) |>.filter
      (fun e => 3 ≤ e ∧ Odd e ∧ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧
        n.factorization q = e ∧ r ∣ 1 + q ^ e ∧
        ∀ k ∈ Finset.Ico 1 (2 * e), ¬ r ∣ q ^ k - 1)).card ≤ A

-- At a prescribed order, bound the number of prime bases realizing it.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ r ∈ n.primeFactors, ∀ e : ℕ, 3 ≤ e → Odd e →
      (n.primeFactors.filter (fun q => n.factorization q = e ∧ q ≠ 2 ∧ q % 3 = 2 ∧
        r ∣ 1 + q ^ e ∧ ∀ k ∈ Finset.Ico 1 (2 * e), ¬ r ∣ q ^ k - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨C, hc⟩
  refine ⟨A * C, fun n hn h3 r hr => ?_⟩
  let S := n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      r ∣ 1 + q ^ n.factorization q ∧
      ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1)
  let E := S.image (fun q => n.factorization q)
  change S.card ≤ A * C
  have hE : E.card ≤ A := by
    apply le_trans _ (ha n hn h3 r hr)
    apply Finset.card_le_card
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp, hne, hm, hlow, ho, hd, hk⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hp, rfl⟩,
      hlow, ho, q, hp, hne, hm, rfl, hd, hk⟩
  calc
    S.card = ∑ e ∈ E, (S.filter (fun q => n.factorization q = e)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _e ∈ E, C := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨_, _, _, hlow, ho, _, _⟩ := Finset.mem_filter.mp hp
      apply le_trans _ (hc n hn h3 r hr _ hlow ho)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hprime, hne, hm, _, _, hd, hk⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hprime, heq, hne, hm, heq ▸ hd, heq ▸ hk⟩
    _ = E.card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C hE

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
