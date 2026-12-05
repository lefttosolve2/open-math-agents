import OMAReductions.R_Erdos307_erdos_307_R3

-- Step Erdos307.erdos_307.R3.H2: hypothesis H2 of reduction Erdos307.erdos_307.R3
-- Credit: @Whiteoak789
-- H2 := ∀ (P Q : Finset ℕ) (M : ℕ),     (∀ p ∈ P, 0 < p ∧ p ≤ M) → (∀ q ∈ Q, 0 < q ∧ q ≤ M) →     let x := (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)     |x-1| * (M : ℚ)^(P.card + Q.card) < 1 → x = 1

-- Method: the reduction file itself already proves this hypothesis as `bounded_denominator_gap`.

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R3.H2 :=
  OMA.R_Erdos307_erdos_307_R3.bounded_denominator_gap

