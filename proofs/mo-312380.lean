import OMAStatements.S_mo_312380
import Mathlib

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_312380.main := by
  refine ⟨?_, ?_⟩
  · intro n k S hn hS hk hint
    classical
    have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
      intro A hA B hB hAB
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpA hpB
      rw [Finset.mem_offDiag] at hpA hpB
      have h2 : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hpA.1, hpB.1⟩
        · exact Finset.mem_inter.2 ⟨hpA.2.1, hpB.2.1⟩
      have := Finset.card_le_card h2
      rw [Finset.card_pair hpA.2.2] at this
      have := hint A hA B hB hAB
      omega
    have hsub : S.biUnion (fun A => A.offDiag) ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨A, -, hp⟩ := hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hp.2.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
    have h3 : ∑ A ∈ S, A.offDiag.card = n * (k * k - k) := by
      rw [Finset.sum_congr rfl (fun A hA => by rw [Finset.offDiag_card, hk A hA]),
        Finset.sum_const, hS, smul_eq_mul]
    rw [h3] at h1
    have h4 : n * (k * k - k) ≤ n * (n - 1) := by
      rw [Nat.mul_sub_one]; exact h1
    have h5 := Nat.le_of_mul_le_mul_left h4 hn
    have h6 : k * (k - 1) = k * k - k := Nat.mul_sub_one k k
    omega
  · refine ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}, ?_, ?_, ?_⟩
    · rfl
    · intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro A hA B hB hAB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | decide
