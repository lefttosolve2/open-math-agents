import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H2_R1

-- Step EquationalTheories_677_255.Finite.Equation677_implies_Equation255.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction EquationalTheories_677_255.Finite.Equation677_implies_Equation255.R1.H1.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ (G K : Type) [Magma G] [Finite G] [Group K] [Finite K] [MulAction K G]     [FaithfulSMul K G] (L : G → K), Subgroup.closure (Set.range L) = ⊤ →     (∀ y x, L y • x = y ◇ x) → Equation677 G →     ∀ (o : G) (M : Subgroup K), IsCoatom M → ¬ M.Normal →     MulAction.stabilizer K o < M →     Subgroup.normalClosure (MulAction.stabilizer K o : Set K) = ⊤ →     3 ≤ M.index → 2 ≤ (MulAction.stabilizer K o).relIndex M →     (MulAction.stabilizer K o).relIndex M * M.index = Nat.card G →     ¬ Equation255 G →     (∀ (a b : G) (m : K), m ∈ M → ∀ (n : K), n ∈ M →       ∃ p ∈ M, p • (a ◇ b) = (m • a) ◇ (n • b)) →     ∃ r : Setoid G, r ≠ ⊥ ∧ r ≠ ⊤ ∧       ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)

theorem OMA.solution : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H2_R1.H2 := by
  exact OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H2_R1.h2_proved
