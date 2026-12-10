import OMAStatements.S_mo_103107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have hz : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have := hT (fun y => if y = 1 then (1 : k) else 0) g
    simpa [hg] using this.symm
  have hlin : ∀ y : MonoidAlgebra k G, OMA.S_mo_103107.Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold OMA.S_mo_103107.Tlin
    rw [Finset.sum_eq_single (1 : G)]
    · intro g _ hg
      rw [hz g hg, mul_zero]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have hc : (OMA.S_mo_103107.ad h x).coeff 1 = OMA.S_mo_103107.eps h * x.coeff 1 := by
    unfold OMA.S_mo_103107.ad OMA.S_mo_103107.eps
    rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro g _
    rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_single_mul_apply]
    simp
  rw [hlin, hlin, hc, mul_assoc]
