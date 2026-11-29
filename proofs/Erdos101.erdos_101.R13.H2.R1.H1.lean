import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1

-- Credit: @Oceanswave
open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := by
  intro P Q hQ
  have hsum : ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 * Q.card := by
    calc ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
        = ∑ p ∈ P, ∑ q ∈ Q, if p 0 * q 0 + p 1 * q 1 = 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ q ∈ Q, ∑ p ∈ P, if p 0 * q 0 + p 1 * q 1 = 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
      _ = ∑ _q ∈ Q, 4 := Finset.sum_congr rfl fun q hq => hQ q hq
      _ = 4 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · let pairs : ℝ² → Finset (ℝ² × ℝ²) :=
      fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).offDiag
    have hdisj : (Q : Set ℝ²).PairwiseDisjoint pairs := by
      intro q1 _ q2 _ hne
      refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
      obtain ⟨ha1, hb1, hab⟩ := Finset.mem_offDiag.mp hab1
      obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp hab2
      exact hne (OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts hab
        (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp hb1).2
        (Finset.mem_filter.mp ha2).2 (Finset.mem_filter.mp hb2).2)
    have hcard : ∀ q ∈ Q, (pairs q).card = 12 := fun q hq => by
      dsimp only [pairs]; rw [Finset.offDiag_card, hQ q hq]
    have hsub : Q.biUnion pairs ⊆ P.offDiag := by
      intro ab hab
      obtain ⟨q, _, habq⟩ := Finset.mem_biUnion.mp hab
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habq
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩
    calc 12 * Q.card = ∑ q ∈ Q, (pairs q).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Q.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ P.offDiag.card := Finset.card_le_card hsub
      _ = P.card * P.card - P.card := Finset.offDiag_card (s := P)
      _ = P.card * (P.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro p hp
    let Qp := Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)
    let stars : ℝ² → Finset ℝ² :=
      fun q => (P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1)).erase p
    have hdisj : (Qp : Set ℝ²).PairwiseDisjoint stars := by
      intro q1 hq1 q2 hq2 hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
      obtain ⟨hrp, hr1f⟩ := Finset.mem_erase.mp hr1
      obtain ⟨_, hr2f⟩ := Finset.mem_erase.mp hr2
      exact hne (OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts hrp.symm
        (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hr1f).2
        (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hr2f).2)
    have hcard : ∀ q ∈ Qp, (stars q).card = 3 := fun q hq => by
      dsimp only [stars]
      have hpmem : p ∈ P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1) :=
        Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hq).2⟩
      rw [Finset.card_erase_of_mem hpmem, hQ q (Finset.mem_filter.mp hq).1]
    have hsub : Qp.biUnion stars ⊆ P.erase p := by
      intro r hr
      obtain ⟨q, _, hrq⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨hrp, hrf⟩ := Finset.mem_erase.mp hrq
      exact Finset.mem_erase.mpr ⟨hrp, (Finset.mem_filter.mp hrf).1⟩
    calc 3 * Qp.card = ∑ q ∈ Qp, (stars q).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Qp.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (P.erase p).card := Finset.card_le_card hsub
      _ = P.card - 1 := Finset.card_erase_of_mem hp
  · let f : ℝ² → ℕ := fun p => (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
    change 16 * Q.card ^ 2 ≤ P.card * ∑ p ∈ P, f p ^ 2
    have hsum' : ∑ p ∈ P, f p = 4 * Q.card := hsum
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => (f p : ℝ)) (fun _ => (1 : ℝ))
    have hsumR : (∑ p ∈ P, (f p : ℝ)) = 4 * (Q.card : ℝ) := by exact_mod_cast hsum'
    have h1 : (∑ p ∈ P, (f p : ℝ) * 1) = 4 * (Q.card : ℝ) := by simpa using hsumR
    have h2 : (∑ _p ∈ P, (1 : ℝ) ^ 2) = (P.card : ℝ) := by simp
    rw [h1, h2] at hcs
    have hreal : (16 : ℝ) * (Q.card : ℝ) ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, (f p : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast hreal
