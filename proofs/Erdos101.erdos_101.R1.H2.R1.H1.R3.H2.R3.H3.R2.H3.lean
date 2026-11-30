import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2

/-! Positivity consequences of a positive count of four-point lines. -/

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R2
-- Credit: @lnv-louis
-- H3 := ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℝ²,     ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →     (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty ∧ 4 ≤ S.card

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2.H3 := by
  intro ε hε n hn S hlt
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) 2
  have hcardR : (0 : ℝ) < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) :=
    (mul_pos hε hnpos).trans hlt
  have hcardpos : 0 < (linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
    Nat.cast_pos.mp hcardR
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite :=
    Set.finite_of_ncard_pos hcardpos
  have hne : (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty :=
    (Set.ncard_pos hfin).mp hcardpos
  have hne0 := hne
  obtain ⟨L, hL⟩ := hne
  have hL4 : (↑L ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hle : (↑L ∩ (S : Set ℝ²)).ncard ≤ (S : Set ℝ²).ncard :=
    Set.ncard_le_ncard (fun _ hx => hx.2) (Finset.finite_toSet S)
  rw [hL4, Set.ncard_coe_finset] at hle
  exact ⟨hne0, hle⟩
