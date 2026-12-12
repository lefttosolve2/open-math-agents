import OMAStatements.S_mo_94416
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open InnerProductSpace OMA.S_mo_94416
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_94416.main := by
  constructor
  · intro E _ _ p x w hw h
    unfold flux
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_sub_left, real_inner_smul_left]
    constructor
    · have eq : (⟪p,x⟫ + ⟪p,x⟫ * ‖p‖^2)/w = w*⟪p,x⟫ := by
        apply (div_eq_iff hw.ne').mpr
        nlinarith [congrArg (fun z => z * ⟪p,x⟫) h]
      rw [eq, smul_add, smul_smul,add_sub_cancel_right]
    constructor
    · have le := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p x) 2
      rw [sq_abs,mul_pow] at le
      field_simp
      nlinarith [congrArg (fun z => z*‖x‖^2) h]
    · apply sub_le_self
      rw [div_mul_eq_mul_div, ← sq]
      exact div_nonneg (sq_nonneg _) hw.le
  · intro V _ _ _ m d a t ha ht sym pos
    let B := m + t • d
    have co : IsCoercive B := by
      refine ⟨min 1 t*a,mul_pos (lt_min zero_lt_one ht) ha,?_⟩
      intro u
      change min 1 t*a*‖u‖*‖u‖ ≤ m u u + t*d u u
      obtain ⟨hm,hd,h⟩ := pos u
      nlinarith [mul_le_mul_of_nonneg_left h (le_min zero_le_one ht.le),
        mul_le_mul_of_nonneg_right (min_le_left 1 t) hm,
        mul_le_mul_of_nonneg_right (min_le_right 1 t) hd]
    constructor
    · intro f
      let g := (toDual ℝ V).symm f
      let e := co.continuousLinearEquivOfBilin
      have dual (v) : ⟪g,v⟫ = f v := toDual_symm_apply
      refine ⟨e.symm g,?_,?_⟩
      · intro v
        change B (e.symm g) v = f v
        rw [← co.continuousLinearEquivOfBilin_apply]
        exact (congrArg (fun z => ⟪z,v⟫) (e.apply_symm_apply g)).trans (dual v)
      · intro u hu
        apply e.injective
        rw [e.apply_symm_apply]
        exact (co.unique_continuousLinearEquivOfBilin
          (v := u) (f := g) (fun v => (dual v).trans (hu v).symm)).symm
    · intro u old eq
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      linarith [eq u, sym u old]
