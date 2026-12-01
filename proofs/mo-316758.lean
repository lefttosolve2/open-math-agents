import OMAStatements.S_mo_316758
import Mathlib

open OMA.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B hAd hBd hA hB i
  rw [Polynomial.coeff_mul]
  have hn : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal i : Finset (ℕ × ℕ)),
      0 ≤ A.coeff p.1 * B.coeff p.2 := by
    intro p hp
    exact mul_nonneg (hA p.1) (hB p.2)
  constructor
  · exact Finset.sum_nonneg hn
  · rw [Finset.sum_pos_iff_of_nonneg hn]
    constructor
    · rintro ⟨p, hp, hpos⟩
      have hsum : p.1 + p.2 = i := by simpa using hp
      have hf := mul_pos_iff.mp hpos
      rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨p.1, p.2, hsum, ha, hb⟩
      · have ha0 := hA p.1
        linarith
    · rintro ⟨j,k,hjk,hj,hk⟩
      refine ⟨(j,k), ?_, mul_pos hj hk⟩
      simpa using hjk
