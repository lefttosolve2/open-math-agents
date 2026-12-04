import OMAStatements.S_mo_77390
import Mathlib

open Matrix OMA.S_mo_77390 in
theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n M q z _ ⟨hz, _, hres⟩
    have h0 : OMA.S_mo_77390.residual M q z = 0 := funext fun i => hres i (Finset.notMem_empty i)
    refine ⟨hz, fun i => by rw [h0]; rfl, ?_⟩
    rw [h0, dotProduct_zero]
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [exampleMatrix]
    · have hQ : star x ⬝ᵥ (exampleMatrix *ᵥ x) =
          60 * (x 0 + 13 / 30 * x 1 + 37 / 60 * x 2) ^ 2 +
            1484 / 60 * (x 1 + 389 / 742 * x 2) ^ 2 + 143 / 371 * x 2 ^ 2 := by
        simp [exampleMatrix, dotProduct, mulVec, Fin.sum_univ_three]
        ring
      rw [hQ]
      by_contra hle
      push Not at hle
      have s1 := sq_nonneg (x 0 + 13 / 30 * x 1 + 37 / 60 * x 2)
      have s2 := sq_nonneg (x 1 + 389 / 742 * x 2)
      have s3 := sq_nonneg (x 2)
      have e3 : x 2 ^ 2 = 0 := by nlinarith
      have e2' : (x 1 + 389 / 742 * x 2) ^ 2 = 0 := by nlinarith
      have e1' : (x 0 + 13 / 30 * x 1 + 37 / 60 * x 2) ^ 2 = 0 := by nlinarith
      have h2 : x 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e3
      have h1 : x 1 = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2'
        rw [h2] at this; linarith
      have h0 : x 0 = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1'
        rw [h1, h2] at this; linarith
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [examplePrimal]
    · fin_cases i <;>
        norm_num [OMA.S_mo_77390.residual, exampleMatrix, exampleOffset, examplePrimal, mulVec, dotProduct,
          Fin.sum_univ_three]
    · have e : ∀ i, examplePrimal i * OMA.S_mo_77390.residual exampleMatrix exampleOffset examplePrimal i = 0 := by
        intro i
        fin_cases i <;>
          norm_num [OMA.S_mo_77390.residual, exampleMatrix, exampleOffset, examplePrimal, mulVec, dotProduct,
            Fin.sum_univ_three]
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun i _ => e i
  · rintro ⟨z, hz, _, hres⟩
    have r0 := hres 0 (Finset.notMem_empty _)
    have r1 := hres 1 (Finset.notMem_empty _)
    have r2 := hres 2 (Finset.notMem_empty _)
    simp [OMA.S_mo_77390.residual, exampleMatrix, exampleOffset, mulVec, dotProduct, Fin.sum_univ_three] at r0 r1 r2
    have z0 := hz 0
    have z1 := hz 1
    have z2 := hz 2
    linarith
