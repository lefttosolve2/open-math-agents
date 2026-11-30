import OMAStatements.S_mo_39156
import Mathlib

/-!
# mo-39156: the packing upper bound `|F| * C(k, l) ≤ C(n, l)`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/39156

Proof sketch. Double count the pairs `(A, L)` with `A ∈ F`, `L ⊆ A`, `|L| = l`. Each `A`
contributes `C(k, l)` sets `L`. The families `A.powersetCard l` are pairwise disjoint: a
common `L` would lie in `A ∩ B`, forcing `l ≤ |A ∩ B| < l`. Their union sits inside the
`l`-subsets of `Fin n`, of which there are `C(n, l)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro n k l F hk hi
  have hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
      Disjoint (A.powersetCard l) (B.powersetCard l) := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro L hLA hLB
    rw [Finset.mem_powersetCard] at hLA hLB
    have h1 : L ⊆ A ∩ B := Finset.subset_inter hLA.1 hLB.1
    have h2 := Finset.card_le_card h1
    have h3 := hi A hA B hB hAB
    omega
  have hcard := Finset.card_biUnion hdisj
  have hsub : F.biUnion (fun A => A.powersetCard l) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard l := by
    intro L hL
    rw [Finset.mem_biUnion] at hL
    obtain ⟨A, _, hLA⟩ := hL
    rw [Finset.mem_powersetCard] at hLA ⊢
    exact ⟨Finset.subset_univ _, hLA.2⟩
  have h4 := Finset.card_le_card hsub
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h4
  have h5 : ∀ A ∈ F, (A.powersetCard l).card = k.choose l := fun A hA => by
    rw [Finset.card_powersetCard, hk A hA]
  rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul] at h4
  exact h4
