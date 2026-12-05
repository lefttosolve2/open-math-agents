import OMAStatements.S_mo_326179
import Mathlib

/-! Expanding the commutator of `D + t • η` gives the commutator of `D`, `t` times the mixed terms and
`t²` times the commutator of `η`, which vanishes because the `η X` commute. -/

theorem OMA.solution : type_of% @OMA.S_mo_326179.main := by
  intro K _ L _ _ S _ _ D η h1 h2 h3 t X Y
  have key : ∀ a b c e : Module.End K S, c * e = e * c →
      a * b - b * a + t • (a * e - e * a - (b * c - c * b))
        = (a + t • c) * (b + t • e) - (b + t • e) * (a + t • c) := by
    intro a b c e hc
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add]
    simp only [smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hc]
    abel
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, h1, h2]
  exact key _ _ _ _ (h3 X Y)
