import OMAReductions.R_Green26_green_26_variants_open_R1_H2_R1

-- Step Green26.green_26.variants.open.R1.H2.R1.H1: hypothesis H1 of reduction Green26.green_26.variants.open.R1.H2.R1
-- Credit: @Asynonymous
-- H1 := ∀ p : ℕ, ∀ [Fact p.Prime], ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin (p-1) × Fin n) (ZMod p),     (Matrix.of fun r c : Fin (p-1) × Fin n => A r.2 c).permanent =       ∑ x : Fin n → ZMod p, ∏ c, ∑ i, x i * A i c

theorem OMA.solution : OMA.R_Green26_green_26_variants_open_R1_H2_R1.H1 := OMA.R_Green26_green_26_variants_open_R1_H2_R1.moment_formula

