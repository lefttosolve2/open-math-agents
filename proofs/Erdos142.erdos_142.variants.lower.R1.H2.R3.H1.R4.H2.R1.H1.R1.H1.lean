import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1
-- Credit: @diesimones
-- H1 := ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →     (S : Set ℕ).IsAPOfLengthFree 5 → 5 * S.card ≤ 4 * (N + 4)

lemma oma_block_ap (m : ℕ) : Set.IsAPOfLength (↑(Finset.Icc m (m + 4)) : Set ℕ) 5 := by
  refine ⟨m, 1, ?_, ?_⟩
  · change Set.encard _ = _
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, show m + 4 + 1 - m = 5 by omega]
    rfl
  · ext x
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq, smul_eq_mul, mul_one]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x - m, ?_, by omega⟩
      have : x - m < 5 := by omega
      exact_mod_cast this
    · rintro ⟨n, hn, rfl⟩
      have : n < 5 := by exact_mod_cast hn
      omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1.H1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hfree
  by_cases hN : N < 5
  · have := Finset.card_le_card hS
    simp only [Nat.card_Icc] at this
    omega
  · set S1 := S.filter (fun x => x ≤ N - 5) with hS1
    set S2 := S.filter (fun x => ¬ x ≤ N - 5) with hS2
    have hsplit : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
    have h1 : S1 ⊆ Finset.Icc 1 (N - 5) := by
      intro x hx
      rw [hS1, Finset.mem_filter] at hx
      have := hS hx.1
      simp only [Finset.mem_Icc] at this ⊢
      omega
    have hfree1 : (S1 : Set ℕ).IsAPOfLengthFree 5 := fun t ht hap =>
      hfree t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _))) hap
    have ih1 := ih (N - 5) (by omega) S1 h1 hfree1
    have h2 : S2.card ≤ 4 := by
      by_contra hc
      have hsub : S2 ⊆ Finset.Icc (N - 4) N := by
        intro x hx
        rw [hS2, Finset.mem_filter] at hx
        have := hS hx.1
        simp only [Finset.mem_Icc] at this ⊢
        omega
      have hcard : (Finset.Icc (N - 4) N).card = 5 := by rw [Nat.card_Icc]; omega
      have heq : S2 = Finset.Icc (N - 4) N :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; omega)
      have hblock : (↑(Finset.Icc (N - 4) (N - 4 + 4)) : Set ℕ) ⊆ ↑S := by
        intro x hx
        have hx' : x ∈ S2 := by
          rw [heq]
          simp only [Finset.coe_Icc, Set.mem_Icc] at hx
          simp only [Finset.mem_Icc]
          omega
        exact (Finset.mem_filter.mp hx').1
      have := hfree _ hblock (oma_block_ap (N - 4))
      norm_num at this
    omega
