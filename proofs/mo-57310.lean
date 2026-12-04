import OMAStatements.S_mo_57310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  have ha : ∀ p : ℤ × ℤ, OMA.S_mo_57310.a p = (-p.1, -p.2) := fun p => rfl
  have hb : ∀ p : ℤ × ℤ, OMA.S_mo_57310.b p = (1 - p.2, p.1) := fun p => rfl
  have hab : ∀ p : ℤ × ℤ,
      (OMA.S_mo_57310.a * OMA.S_mo_57310.b ^ 2) p = (p.1 - 1, p.2 - 1) := by
    rintro ⟨x, y⟩
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, ha, hb, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Equiv.ext ?_
    rintro ⟨x, y⟩
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ha, hb,
      Prod.mk.injEq]
    constructor <;> ring
  · refine Equiv.ext ?_
    rintro ⟨x, y⟩
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ha, hb,
      Prod.mk.injEq]
    constructor <;> ring
  · refine Equiv.ext ?_
    rintro ⟨x, y⟩
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ha, hb,
      Prod.mk.injEq]
    constructor <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hab]
      simp only [Prod.mk.injEq]
      constructor <;> push_cast <;> ring
