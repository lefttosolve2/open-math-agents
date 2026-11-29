import OMAStatements.S_mo_281060
import Mathlib

open OMA.S_mo_281060

theorem OMA.solution : type_of% @OMA.S_mo_281060.main := by
  classical
  refine ⟨((FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0) ^ 4, ?_, ?_⟩
  · let S' : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
      ⟨!![1, 0, 0; 0, 1, 0; 1, -1, 1], by simp [Matrix.det_fin_three]⟩
    have hS : S⁻¹ = S' := by
      apply inv_eq_of_mul_eq_one_left
      apply Subtype.ext
      change (!![1, 0, 0; 0, 1, 0; 1, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) *
        !![1, 0, 0; 0, 1, 0; -1, 1, 1] = 1
      simp [Matrix.one_fin_three]
    have h1 : eval (FreeGroup.of 1) = S := by simp [eval]
    have h0 : eval (FreeGroup.of 0) = P := by simp [eval]
    simp only [map_pow, map_mul, map_inv, h1, h0, hS]
    apply Subtype.ext
    change ((!![1, 0, 0; 0, 1, 0; 1, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) *
        !![0, 0, 1; 1, 0, 0; 0, 1, 0]) ^ 4 = 1
    simp [pow_succ, Matrix.one_fin_three]
  · intro hw
    let f : FreeGroup (Fin 2) →* Multiplicative (ZMod 3) :=
      FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
    have hle : Subgroup.normalClosure {FreeGroup.of (0 : Fin 2) ^ 3} ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp [f]
      decide
    have := hle hw
    rw [MonoidHom.mem_ker] at this
    simp [f] at this
    revert this
    decide
