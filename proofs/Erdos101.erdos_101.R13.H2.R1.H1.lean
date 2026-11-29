import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1

-- Step Erdos101.erdos_101.R13.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R13.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R13_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): unit dot-product polarity — two distinct points determine their polar partner. -/

private lemma od_polar {p p' q q' : ℝ²} (hpp : p ≠ p')
    (h1 : p 0 * q 0 + p 1 * q 1 = 1) (h2 : p' 0 * q 0 + p' 1 * q 1 = 1)
    (h3 : p 0 * q' 0 + p 1 * q' 1 = 1) (h4 : p' 0 * q' 0 + p' 1 * q' 1 = 1) : q = q' := by
  by_cases hD : p 0 * p' 1 - p 1 * p' 0 = 0
  · exfalso
    apply hpp
    have e0 : p' 0 - p 0 = 0 := by
      linear_combination (-(p' 0 - p 0)) * h1 + p 0 * h2 - p 0 * h1 - q 1 * hD
    have e1 : p' 1 - p 1 = 0 := by
      linear_combination (-(p' 1 - p 1)) * h1 + p 1 * h2 - p 1 * h1 + q 0 * hD
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp e0).symm
    · exact (sub_eq_zero.mp e1).symm
  · have v0 : (p 0 * p' 1 - p 1 * p' 0) * (q 0 - q' 0) = 0 := by
      linear_combination p' 1 * (h1 - h3) - p 1 * (h2 - h4)
    have v1 : (p 0 * p' 1 - p 1 * p' 0) * (q 1 - q' 1) = 0 := by
      linear_combination p 0 * (h2 - h4) - p' 0 * (h1 - h3)
    have w0 := (mul_eq_zero.mp v0).resolve_left hD
    have w1 := (mul_eq_zero.mp v1).resolve_left hD
    ext i
    fin_cases i
    · exact sub_eq_zero.mp w0
    · exact sub_eq_zero.mp w1

private lemma od_pack {ι α : Type*} [DecidableEq α] (I : Finset ι) (F : ι → Finset α) (U : Finset α)
    (k : ℕ) (hk : ∀ i ∈ I, (F i).card = k) (hsub : ∀ i ∈ I, F i ⊆ U)
    (hdisj : (I : Set ι).PairwiseDisjoint F) : k * I.card ≤ U.card := by
  calc k * I.card = ∑ i ∈ I, (F i).card := by
        rw [Finset.sum_congr rfl hk, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (I.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

theorem leaf : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R13_H2_R1.H1
  intro P Q hQ
  have hsum : ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 * Q.card := by
    have hc : ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card =
        ∑ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hc, Finset.sum_congr rfl hQ, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · have h := od_pack Q (fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).offDiag) P.offDiag 12
      (fun q hq => by
        show (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).offDiag.card = 12
        rw [Finset.offDiag_card, hQ q hq])
      (fun q _ => Finset.offDiag_mono (Finset.filter_subset _ _))
      (by
        intro q _ q' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        have a := Finset.mem_offDiag.mp hx
        have b := Finset.mem_offDiag.mp hx'
        exact hne (od_polar a.2.2 (Finset.mem_filter.mp a.1).2 (Finset.mem_filter.mp a.2.1).2
          (Finset.mem_filter.mp b.1).2 (Finset.mem_filter.mp b.2.1).2))
    rw [Finset.offDiag_card] at h
    rw [Nat.mul_sub_one]
    exact h
  · intro p hp
    have h := od_pack (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1))
      (fun q => (P.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p) (P.erase p) 3
      (fun q hq => by
        show ((P.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p).card = 3
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hq).2⟩),
          hQ q (Finset.mem_filter.mp hq).1])
      (fun q _ => Finset.erase_subset_erase p (Finset.filter_subset _ _))
      (by
        intro q hq q' hq' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        have a := Finset.mem_erase.mp hx
        have b := Finset.mem_erase.mp hx'
        exact hne (od_polar (Ne.symm a.1) (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
          (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
          (Finset.mem_filter.mp b.2).2))
    rw [Finset.card_erase_of_mem hp] at h
    exact h
  · have h := sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun p => (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card)
    rw [hsum] at h
    calc 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
      _ ≤ _ := h

end ODStep_Erdos101_erdos_101_R13_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := ODStep_Erdos101_erdos_101_R13_H2_R1_H1.leaf
