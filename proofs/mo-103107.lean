import OMAStatements.S_mo_103107

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have hzero : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have hh := hT (fun z : G => if z = g then 1 else 0) g
    simpa [hg, Ne.symm hg] using hh
  have hlin : ∀ y : MonoidAlgebra k G, OMA.S_mo_103107.Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold OMA.S_mo_103107.Tlin
    rw [Finset.sum_eq_single 1]
    · intro b _ hb
      rw [hzero b hb, mul_zero]
    · simp
  have hcoeff : (OMA.S_mo_103107.ad h x).coeff 1 = OMA.S_mo_103107.eps h * x.coeff 1 := by
    simp [OMA.S_mo_103107.ad, OMA.S_mo_103107.eps,
      MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
    rw [← Finset.sum_mul]
  rw [hlin, hlin, hcoeff]
  ring
