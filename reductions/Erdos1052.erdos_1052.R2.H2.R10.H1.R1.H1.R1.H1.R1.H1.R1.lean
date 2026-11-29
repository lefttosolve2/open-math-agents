import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1

/-! Count chain ends by the factors supplying their primes in the balance equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun q => q ∣ 2^a+1).card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun q => ∃ r ∈ P, q ∣ r+1 ∧ r+1 ≠ 2*q).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, ?_⟩
  intro a P odd prime low avoid good balance
  classical
  let F := P.filter fun q => ¬ 3 ∣ q+1
  let D := F.filter fun q => 2*q-1 ∈ F
  let T := D.image fun q => 2*q-1
  let U := P.filter fun q => q ∣ 2^a+1
  let V := P.filter fun q => ∃ r ∈ P, q ∣ r+1 ∧ r+1 ≠ 2*q
  have subD : D ⊆ F := Finset.filter_subset .. 
  have subT : T ⊆ F := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hq).2
  have same : T.card = D.card := Finset.card_image_of_injective _ (by
    intro x y h
    dsimp at h
    omega)
  have cover : F \ D ⊆ U ∪ V := by
    intro q hq
    obtain ⟨hf,hd⟩ := Finset.mem_sdiff.mp hq
    have hp := (Finset.mem_filter.mp hf).1
    have pq := (good q hp).1
    have q2 : ¬ q ∣ 2 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h
      apply (good q hp).2
      rw [eq]
      decide
    have dv : q ∣ (2^a+1)*2^21*(∏ r ∈ P, (r+1)) := by
      rw [balance]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _
    rcases pq.dvd_mul.mp dv with h | h
    · rcases pq.dvd_mul.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
      · exact (q2 (pq.dvd_of_dvd_pow h)).elim
    · obtain ⟨r,hr,div⟩ := (Prime.dvd_finsetProd_iff pq.prime (fun r : ℕ => r+1)).mp h
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,r,hr,div,?_⟩)
      intro eq
      have rF : r ∈ F := by
        refine Finset.mem_filter.mpr ⟨hr,?_⟩
        rw [eq]
        intro h
        rcases Nat.prime_three.dvd_mul.mp h with h | h
        · omega
        · have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp h
          apply (good q hp).2
          rw [← e]
          decide
      apply hd
      exact Finset.mem_filter.mpr ⟨hf, (show 2*q-1 = r by omega) ▸ rF⟩
  have starts : (F.filter fun q => ¬ ∃ p ∈ F, q = 2*p-1) ⊆ F \ T := by
    intro q hq
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_sdiff.mpr ⟨hf,?_⟩
    intro ht
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp ht
    exact hn ⟨p,subD hp,e.symm⟩
  calc
    _ ≤ (F \ T).card := Finset.card_le_card starts
    _ = (F \ D).card := by rw [Finset.card_sdiff_of_subset subT, Finset.card_sdiff_of_subset subD, same]
    _ ≤ (U ∪ V).card := Finset.card_le_card cover
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ A+B := Nat.add_le_add (hA a P odd prime low avoid good balance) (hB a P odd prime low avoid good balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H1_R1
