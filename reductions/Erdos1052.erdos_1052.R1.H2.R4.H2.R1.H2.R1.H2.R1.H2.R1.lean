import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1

/-- Bound the number of occupied residues of a given order. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        ∀ d : ℕ,
          let F := S.filter (fun q : ℕ => orderOf (q : ZMod r) = d)
          (F.image (fun q : ℕ => q % r)).card ≤ D

/-- Bound the multiplicity of one residue among the selected source primes. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        ∀ y : ℕ, (S.filter (fun q : ℕ => q % r = y)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨K * M, fun n hn hs r hr he hm t x hx d => ?_⟩
  let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
  let F := S.filter (fun q : ℕ => orderOf (q : ZMod r) = d)
  let residues := F.image (fun q : ℕ => q % r)
  let G := fun y => S.filter (fun q : ℕ => q % r = y)
  have cover : F ⊆ residues.biUnion G := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨q % r, Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, rfl⟩⟩
  calc
    F.card ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ y ∈ residues, (G y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ residues, M :=
      Finset.sum_le_sum fun y _ => hM n hn hs r hr he hm t x hx y
    _ = residues.card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M (hK n hn hs r hr he hm t x hx d)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
