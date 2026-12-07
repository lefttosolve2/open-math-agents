import OMAStatements.S_mo_117146
import Mathlib
open Polynomial
open Finset

open OMA.S_mo_117146

theorem OMA.solution : type_of% @OMA.S_mo_117146.main := by
  intro n hn ζ hζ
  classical
  let atom (j : Fin n) : AddMonoidAlgebra ℕ ℂ := AddMonoidAlgebra.single (ζ^j.1) 1
  let P := (∑ j, atom j)^n
  have words : (∑ x : Fin n → Fin n, if (∑ i, ζ^(x i).1) = 0 then 1 else 0 : ℕ) = P.coeff 0 := by
    dsimp [P]
    rw [sum_pow', Fintype.piFinset_univ]
    simp [atom, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [words]
  dsimp [P]
  rw [sum_pow_eq_sum_piAntidiag]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro c _
  have hv : cyclotomic n ℚ ∣ histogram c ↔ (∑ j, c j • ζ^j.1) = 0 := by
    rw [cyclotomic_eq_minpoly_rat hζ hn, minpoly.dvd_iff]
    simp [histogram, aeval_monomial, nsmul_eq_mul]
  simp only [modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℚ), hv]
  simp [atom, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, Finsupp.single_apply]
