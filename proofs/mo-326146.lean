import OMAStatements.S_mo_326146

open OMA.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let L : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j : Fin 10, c j * monomials (p i) j
      map_add' := fun c1 c2 => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (Fin 10 → ℂ) := by
    simp [hn]
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hc_ne, fun i => ?_⟩
  exact congr_fun hc_mem i
