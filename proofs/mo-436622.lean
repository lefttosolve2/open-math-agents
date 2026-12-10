import OMAStatements.S_mo_436622
import Mathlib

open OMA.S_mo_436622

theorem OMA.solution : type_of% @OMA.S_mo_436622.main := by
  have hr : y⁻¹ * x ^ 2 * y = x ^ 3 := by
    have h : (PresentedGroup.of 1 : BS23)⁻¹ * PresentedGroup.of 0 ^ 2 * PresentedGroup.of 1 *
        (PresentedGroup.of 0 ^ 3)⁻¹ = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (by simp))
    exact mul_inv_eq_one.1 h
  have hr' : x ^ 2 = y * x ^ 3 * y⁻¹ := by
    rw [← hr]; group
  have key : ∀ r ∈ ({(FreeGroup.of 1)⁻¹ * FreeGroup.of 0 ^ 2 * FreeGroup.of 1 *
    (FreeGroup.of 0 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift (fun i : Fin 2 => if i = 0 then x ^ 6 else y) r = 1 := by
    intro r hr0
    rw [Set.mem_singleton_iff] at hr0
    subst hr0
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    simp only [if_true, one_ne_zero, if_false]
    rw [mul_inv_eq_one, ← pow_mul, ← pow_mul]
    have h6 : (y⁻¹ * x ^ 2 * y) ^ 6 = y⁻¹ * (x ^ 2) ^ 6 * y := by
      have := conj_pow (a := y⁻¹) (b := x ^ 2) (i := 6)
      simpa using this
    rw [hr, ← pow_mul, ← pow_mul] at h6
    simpa using h6.symm
  have fx : PresentedGroup.toGroup key (PresentedGroup.of 0) = x ^ 6 := by
    rw [PresentedGroup.toGroup.of key]; simp
  have fy : PresentedGroup.toGroup key (PresentedGroup.of 1) = y := by
    rw [PresentedGroup.toGroup.of key]; simp
  refine ⟨PresentedGroup.toGroup key, fx, fy, ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  set f := PresentedGroup.toGroup key
  have hx6 : x ^ 6 ∈ f.range := ⟨_, fx⟩
  have hy : y ∈ f.range := ⟨_, fy⟩
  have h9 : x ^ 9 ∈ f.range := by
    have : x ^ 9 = y⁻¹ * x ^ 6 * y := by
      have h6 : (y⁻¹ * x ^ 2 * y) ^ 3 = y⁻¹ * (x ^ 2) ^ 3 * y := by
        have := conj_pow (a := y⁻¹) (b := x ^ 2) (i := 3)
        simpa using this
      rw [hr, ← pow_mul, ← pow_mul] at h6
      simpa using h6
    rw [this]
    exact f.range.mul_mem (f.range.mul_mem (f.range.inv_mem hy) hx6) hy
  have h3 : x ^ 3 ∈ f.range := by
    have : x ^ 3 = x ^ 9 * (x ^ 6)⁻¹ := by group
    rw [this]
    exact f.range.mul_mem h9 (f.range.inv_mem hx6)
  have h2 : x ^ 2 ∈ f.range := by
    rw [hr']
    exact f.range.mul_mem (f.range.mul_mem hy h3) (f.range.inv_mem hy)
  have h1 : x ∈ f.range := by
    have : x = x ^ 3 * (x ^ 2)⁻¹ := by group
    rw [this]
    exact f.range.mul_mem h3 (f.range.inv_mem h2)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h1
  · exact hy
