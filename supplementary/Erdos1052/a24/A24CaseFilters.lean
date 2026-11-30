import A24Finite
import A24Squares

namespace Erdos1052.Fifth73
open Search

theorem case_fixed_blocks {n : ℕ} (c : Case n) :
    ∃ b : ℕ, (b = 41 ∨ b = 61) ∧ n.factorization b = 2 ∧
      ∀ q ∈ fixedBlocks b, q ∣ n := by
  obtain ⟨h29,hb⟩ := compulsory_squares c
  obtain ⟨h37,h97,h257,h673,h421⟩ := compulsory_bases c.perfect c.binary c.fifth h29
  have divides (q : ℕ) (h : n.factorization q ≠ 0) : q ∣ n := by
    apply Nat.dvd_of_mem_primeFactors
    rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
  obtain ⟨b,hb,he⟩ : ∃ b : ℕ, (b=41 ∨ b=61) ∧ n.factorization b=2 := by
    rcases hb with h | h
    · exact ⟨41, Or.inl rfl,h⟩
    · exact ⟨61, Or.inr rfl,h⟩
  refine ⟨b,hb,he,?_⟩
  have hd (q : ℕ) (hm : q ∈ corePrimes) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (anchors_subset c (Finset.mem_insert_of_mem hm))
  have d2 := divides 2 (by rw [c.binary]; decide)
  have d29 := divides 29 (by rw [h29]; decide)
  have db := divides b (by rw [he]; decide)
  simp only [fixedBlocks,List.forall_mem_cons]
  exact ⟨d2,hd 3 (by decide),hd 5 (by decide),hd 7 (by decide),
    hd 13 (by decide),hd 73 (by decide),d29,db,h37,h97,h257,h673,h421,by simp⟩

theorem case_filters {n : ℕ} (c : Case n) :
    violatesFive (actualProfile n) = false ∧ exceedsSlots (actualProfile n) = false := by
  obtain ⟨b,hb,_,fixed⟩ := case_fixed_blocks c
  have h5 := (forced_core c.perfect c.binary c.fifth c.oddCount).2 5 (by decide)
  exact surviving_profiles c.perfect h5 hb fixed (support_card c)

end Erdos1052.Fifth73
