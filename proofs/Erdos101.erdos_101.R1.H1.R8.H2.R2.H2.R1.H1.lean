import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
import Mathlib
namespace OMAProof84297H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H1 := by
  intro ε n B E hε hn hB hE hrep
  have key : ∀ k : ℕ, ∀ (C : Fin 4 → Finset ℝ²) (F : Finset (ℝ × ℝ)),
      (∑ i, (C i).card) = k →
      (∀ e ∈ F, ∀ i, ∃ p ∈ C i, p 1 = e.1 * p 0 + e.2) →
      ∃ (C' : Fin 4 → Finset ℝ²) (F' : Finset (ℝ × ℝ)), F' ⊆ F ∧ (∀ i, C' i ⊆ C i) ∧
        (F.card : ℝ) ≤ F'.card + ε / 8 * n * k ∧
        (∀ e ∈ F', ∀ i, ∃ p ∈ C' i, p 1 = e.1 * p 0 + e.2) ∧
        ∀ i, ∀ p ∈ C' i, ε / 8 * n ≤ ((F'.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro C F hk hF
    by_cases hall : ∀ i, ∀ p ∈ C i,
        ε / 8 * n ≤ ((F.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ)
    · refine ⟨C, F, subset_refl _, fun i => subset_refl _, ?_, hF, hall⟩
      have : (0 : ℝ) ≤ ε / 8 * n * k := by positivity
      linarith
    · push Not at hall
      obtain ⟨i, p, hp, hdeg⟩ := hall
      set C1 := Function.update C i ((C i).erase p) with hC1
      set F1 := F.filter (fun e => ¬ (p 1 = e.1 * p 0 + e.2)) with hF1
      have h4 : C1 i = (C i).erase p := by rw [hC1, Function.update_self]
      have hne : ∀ j, j ≠ i → C1 j = C j := fun j hj => by rw [hC1, Function.update_of_ne hj]
      have hk1 : (∑ j, (C1 j).card) + 1 = k := by
        have he := Finset.card_erase_add_one hp
        have h1 : ∑ j, (C1 j).card = (C1 i).card + ∑ j ∈ Finset.univ.erase i, (C1 j).card :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h2 : ∑ j, (C j).card = (C i).card + ∑ j ∈ Finset.univ.erase i, (C j).card :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h3 : ∑ j ∈ Finset.univ.erase i, (C1 j).card = ∑ j ∈ Finset.univ.erase i, (C j).card :=
          Finset.sum_congr rfl (fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)])
        rw [h1, h3, h4]
        rw [h2] at hk
        omega
      have hF1' : ∀ e ∈ F1, ∀ j, ∃ q ∈ C1 j, q 1 = e.1 * q 0 + e.2 := by
        intro e he j
        obtain ⟨heF, hpe⟩ := Finset.mem_filter.mp he
        obtain ⟨q, hq, hqe⟩ := hF e heF j
        by_cases hj : j = i
        · refine ⟨q, ?_, hqe⟩
          rw [hj, h4]
          rw [hj] at hq
          exact Finset.mem_erase.mpr ⟨fun h => hpe (by rw [← h]; exact hqe), hq⟩
        · exact ⟨q, by rw [hne j hj]; exact hq, hqe⟩
      obtain ⟨C', F', hF'sub, hC'sub, hcnt, hrep', hdeg'⟩ :=
        ih (k - 1) (by omega) C1 F1 (by omega) hF1'
      refine ⟨C', F', hF'sub.trans (Finset.filter_subset _ _), fun j => (hC'sub j).trans ?_, ?_,
        hrep', hdeg'⟩
      · by_cases hj : j = i
        · rw [hj, h4]; exact Finset.erase_subset _ _
        · rw [hne j hj]
      · have hsplit := Finset.card_filter_add_card_filter_not (s := F)
          (fun e => p 1 = e.1 * p 0 + e.2)
        have hs : (F.card : ℝ) = (F.filter fun e => p 1 = e.1 * p 0 + e.2).card + F1.card := by
          exact_mod_cast hsplit.symm
        have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hk'] at hcnt
        linarith
  obtain ⟨C, F, hFE, hCB, hcnt, hrepF, hdegF⟩ := key _ B E rfl hrep
  refine ⟨C, F, hFE, hCB, ?_, hrepF, hdegF⟩
  have hsum' : (∑ i, (B i).card) ≤ 4 * n := by
    calc (∑ i, (B i).card) ≤ ∑ _i : Fin 4, n := Finset.sum_le_sum (fun i _ => hB i)
      _ = 4 * n := by simp
  have hsum : ((∑ i, (B i).card : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast hsum'
  have hm : ε / 8 * n * ((∑ i, (B i).card : ℕ) : ℝ) ≤ ε / 8 * n * (4 * n) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  nlinarith

end OMAProof84297H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H1 := OMAProof84297H1.main
