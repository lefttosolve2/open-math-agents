import OMAStatements.S_mo_326146

namespace OMA.P_mo_326146

open OMA.S_mo_326146

theorem solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let T : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j : Fin 10, c j * monomials (p i) j
      map_add' := fun c₁ c₂ => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext i
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  have hker : LinearMap.ker T ≠ ⊥ := fun hbot => hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hc_ne, fun i => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hc_mem) i

end OMA.P_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main :=
  OMA.P_mo_326146.solution
