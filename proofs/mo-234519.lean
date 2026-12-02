import OMAStatements.S_mo_234519
import Mathlib

def OMA.A234519 : Fin 6 → Fin 6
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2

def OMA.B234519 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 4

def OMA.Bi234519 : Fin 6 → Fin 6
  | 0 => 4 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 1

def OMA.v234519 : Fin 6 → ℚ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => -5 | 4 => -3 | 5 => -1

/-- Two permutations of `Fin 6` (given with their inverses). -/
def OMA.pa234519 : Equiv.Perm (Fin 6) :=
  ⟨OMA.A234519, OMA.A234519, by decide, by decide⟩

def OMA.pb234519 : Equiv.Perm (Fin 6) :=
  ⟨OMA.Bi234519, OMA.B234519, by decide, by decide⟩

def OMA.F234519 : FreeGroup Bool →* Equiv.Perm (Fin 6) :=
  FreeGroup.lift fun b => if b then OMA.pa234519 else OMA.pb234519

/-- The permutation representation of the generated group on `Fin 6 → ℚ`. -/
def OMA.rho234519 : OMA.F234519.range →* Module.End ℚ (Fin 6 → ℚ) where
  toFun g := LinearMap.funLeft ℚ ℚ ⇑((g : Equiv.Perm (Fin 6))⁻¹)
  map_one' := by
    refine LinearMap.ext fun w => funext fun i => ?_
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun w => funext fun i => ?_
    show w (((g * h : OMA.F234519.range) : Equiv.Perm (Fin 6))⁻¹ i)
      = w ((h : Equiv.Perm (Fin 6))⁻¹ ((g : Equiv.Perm (Fin 6))⁻¹ i))
    rw [Subgroup.coe_mul, mul_inv_rev]
    rfl

theorem OMA.key234519 : ∀ i : Fin 6,
    5 * OMA.v234519 (OMA.A234519 i) + 6 * OMA.v234519 (OMA.B234519 i)
      + 7 * OMA.v234519 i = 0 := by
  intro i
  fin_cases i <;> norm_num [OMA.A234519, OMA.B234519, OMA.v234519]

theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  refine ⟨OMA.F234519.range, inferInstance, inferInstance, OMA.F234519.rangeRestrict,
    OMA.F234519.rangeRestrict_surjective, ?_⟩
  rintro ⟨h, hh⟩
  have hΦ := congrArg (MonoidAlgebra.lift ℚ (Module.End ℚ (Fin 6 → ℚ)) OMA.F234519.range
    OMA.rho234519) hh
  rw [map_mul, map_one, map_add, map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
    MonoidAlgebra.lift_single, mul_eq_one_comm] at hΦ
  have hv : ((5 : ℚ) • OMA.rho234519 (OMA.F234519.rangeRestrict (FreeGroup.of true))
      + (6 : ℚ) • OMA.rho234519 (OMA.F234519.rangeRestrict (FreeGroup.of false))
      + (7 : ℚ) • OMA.rho234519 1) OMA.v234519 = 0 := by
    funext i
    have hk := OMA.key234519 i
    have ha : ((OMA.F234519.rangeRestrict (FreeGroup.of true) : OMA.F234519.range)
        : Equiv.Perm (Fin 6)) = OMA.pa234519 := by
      show OMA.F234519 (FreeGroup.of true) = OMA.pa234519
      unfold OMA.F234519
      rw [FreeGroup.lift_apply_of]
      rfl
    have hb : ((OMA.F234519.rangeRestrict (FreeGroup.of false) : OMA.F234519.range)
        : Equiv.Perm (Fin 6)) = OMA.pb234519 := by
      show OMA.F234519 (FreeGroup.of false) = OMA.pb234519
      unfold OMA.F234519
      rw [FreeGroup.lift_apply_of]
      rfl
    show (5 : ℚ) * OMA.v234519
          (((OMA.F234519.rangeRestrict (FreeGroup.of true) : OMA.F234519.range)
            : Equiv.Perm (Fin 6))⁻¹ i)
        + (6 : ℚ) * OMA.v234519
          (((OMA.F234519.rangeRestrict (FreeGroup.of false) : OMA.F234519.range)
            : Equiv.Perm (Fin 6))⁻¹ i)
        + (7 : ℚ) * OMA.v234519
          (((1 : OMA.F234519.range) : Equiv.Perm (Fin 6))⁻¹ i) = 0
    rw [ha, hb]
    exact hk
  have h1 := congrArg
    (fun T : Module.End ℚ (Fin 6 → ℚ) => T OMA.v234519) hΦ
  simp only [Module.End.mul_apply, hv, map_zero, Module.End.one_apply] at h1
  have h0 := congrFun h1 0
  norm_num [OMA.v234519] at h0
