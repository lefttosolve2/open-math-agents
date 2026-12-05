import OMAStatements.S_mo_321007
import Mathlib

/-!
The statement is false, by a dimension count at `n = 4`. The standard space is the kernel of a
surjective linear form on a space of dimension `4`, so it has dimension `3` and its tensor square
has dimension `9`. The right-hand side has dimension `w + 1 + 3 + w` where `w` is the dimension of
the space of wedge coordinates. This number is even, so it is not `9`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321007.main) := by
  intro h
  obtain ⟨e⟩ := h 4 (le_refl 4)
  have hS : Module.finrank ℚ (OMA.S_mo_321007.Standard 4) = 3 := by
    have hsurj : Function.Surjective
        (⇑(∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i :
          (Fin 4 → ℚ) →ₗ[ℚ] ℚ)) := by
      intro c
      refine ⟨Pi.single 0 c, ?_⟩
      rw [LinearMap.sum_apply]
      show ∑ i : Fin 4, (Pi.single (0 : Fin 4) c : Fin 4 → ℚ) i = c
      exact Fintype.sum_pi_single' (0 : Fin 4) c
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    show Module.finrank ℚ (LinearMap.ker
      (∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i)) = 3
    omega
  have hf := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, hS] at hf
  omega
