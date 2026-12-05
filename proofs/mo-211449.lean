import OMAStatements.S_mo_211449
import Mathlib

/-!
Part 1: `D f = 0` holds iff each component `dK i ∘ f (i+1) - f i ∘ dC i` vanishes.
Part 2: rank-nullity for `D`, together with the dimension of a finite product of spaces of
linear maps, `∑ i, dim C i * dim K i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  refine ⟨fun f => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    constructor
    · intro h i
      have h2 : (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i) = 0 := congrFun h i
      exact sub_eq_zero.mp h2
    · intro h
      funext i
      exact sub_eq_zero.mpr (h i)
  · have h1 := LinearMap.finrank_range_add_finrank_ker D
    rw [Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_linearMap] at h1
    omega
