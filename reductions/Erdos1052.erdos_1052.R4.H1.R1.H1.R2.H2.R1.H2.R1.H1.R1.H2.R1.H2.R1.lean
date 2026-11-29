import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/- A family with at least two members admits a bounded prime transversal. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) → 2 ≤ T.card →
      ∃ P : Finset ℕ, P.card ≤ C ∧ (∀ r ∈ P, r.Prime) ∧
        ∀ x ∈ T, ∃ r ∈ P, r ∣ ordCompl[2] x

/- Bound a divisibility antichain in one prime fiber. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) →
      ∀ r : ℕ, r.Prime → (∀ x ∈ T, r ∣ ordCompl[2] x) → T.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, cover⟩ ⟨B, fiber⟩
  refine ⟨max 1 (A * B), ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs T ht anti intersect
  by_cases hsize : 2 ≤ T.card
  · obtain ⟨P, hP, prime, hit⟩ := cover n q hn ha hq hne hv hs T ht anti intersect hsize
    let F := fun r : ℕ => T.filter (fun x => r ∣ ordCompl[2] x)
    have inside : T ⊆ P.biUnion F := by
      intro x hx
      obtain ⟨r, hr, hd⟩ := hit x hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hx, hd⟩⟩
    have bound (r : ℕ) (hr : r ∈ P) : (F r).card ≤ B := by
      have sub : F r ⊆ T := Finset.filter_subset _ _
      exact fiber n q hn ha hq hne hv hs (F r) (sub.trans ht)
        (fun x hx y hy => anti x (sub hx) y (sub hy)) r (prime r hr)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
    calc
      T.card ≤ (P.biUnion F).card := Finset.card_le_card inside
      _ ≤ ∑ r ∈ P, (F r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ P, B := Finset.sum_le_sum bound
      _ = P.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right B hP
      _ ≤ _ := le_max_right _ _
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
