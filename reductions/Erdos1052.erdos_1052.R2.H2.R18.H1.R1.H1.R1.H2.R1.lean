import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (c a u : ℕ) (S : Finset ℕ), 0 < c →
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
    (S.filter (fun q => 3 ∣ 1+q)).card ≤ c.factorization 3 + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun q => q % 3 = 1 ∧
          ∃ p ∈ S, p ∣ 1+q ∧ (1+p).primeFactors.erase 2 = ∅)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1.H2 := by
  classical
  intro budget regular c hc hpow hexc
  obtain ⟨M, hM⟩ := regular c hc hpow hexc
  refine ⟨M + c.factorization 3 + 3, ?_⟩
  intro a S b u ha hs hsub hp bal
  let A := S.filter (fun q => 3 ∣ 1+q)
  let B := S.filter (fun q => q % 3 = 1 ∧
    ∃ p ∈ S, p ∣ 1+q ∧ (1+p).primeFactors.erase 2 = ∅)
  have hA : A.card ≤ c.factorization 3 + 1 := by
    apply budget c a u S _ (fun p h => (hp p h).1) bal
    obtain ⟨k,hk⟩ := hc
    omega
  have hB : B.card ≤ M := hM a S ha hs hsub hp bal
  have cover : ((insert u (S.image (fun q => 1+q))).filter
      (fun n => ∃ p ∈ S.filter (fun p => (1+p).primeFactors.erase 2 = ∅), p ∣ n)) ⊆
      insert u (insert 4 ((A ∪ B).image (fun q => 1+q))) := by
    intro n hn
    obtain ⟨hn,p,ht,hd⟩ := Finset.mem_filter.mp hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_insert_self _ _
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_insert_of_mem
    by_cases hz : q % 3 = 0
    · have he := (Nat.dvd_prime (hp q hq).1).mp (Nat.dvd_of_mod_eq_zero hz : 3 ∣ q)
      apply Finset.mem_insert.mpr
      left
      omega
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    by_cases hr : q % 3 = 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hq,hr,p,(Finset.mem_filter.mp ht).1,hd,(Finset.mem_filter.mp ht).2⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hq, by omega⟩
  have hi := Finset.card_insert_le u (insert 4 ((A ∪ B).image (fun q => 1+q)))
  have hj := Finset.card_insert_le 4 ((A ∪ B).image (fun q => 1+q))
  have hk := Finset.card_image_le (s := A ∪ B) (f := fun q => 1+q)
  have hl := Finset.card_union_le A B
  exact le_trans (Finset.card_le_card cover) (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1_H2_R1
