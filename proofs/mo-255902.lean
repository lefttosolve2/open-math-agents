import OMAStatements.S_mo_255902
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

-- Problem: is SL₂(ℤ/ℓ^k) perfect for every ℓ ≠ 2? (MathOverflow 255902)
-- Disproof: ℓ = 3, k = 1. In SL₂(𝔽₃) the elements with g^4 = 1 form a subgroup (the
-- quaternion group of order 8) that contains every commutator, but not [[1,1],[0,1]], which has
-- order 3. Both facts are checked by kernel computation over the 24 elements.

namespace OMA.P255902

open Matrix

abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

set_option maxRecDepth 100000 in
theorem mul4 : ∀ a b : G, a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem comm4 : ∀ a b : G, (a * b * a⁻¹ * b⁻¹) ^ 4 = 1 := by decide +kernel

/-- The elements of `SL₂(𝔽₃)` with `g ^ 4 = 1`. -/
def H : Subgroup G where
  carrier := {g | g ^ 4 = 1}
  mul_mem' {a b} ha hb := mul4 a b ha hb
  one_mem' := one_pow 4
  inv_mem' {a} ha := by
    show a⁻¹ ^ 4 = 1
    have ha' : a ^ 4 = 1 := ha
    rw [inv_pow, ha', inv_one]

def u : G := ⟨!![1, 1; 0, 1], by decide⟩

theorem u_not : ¬ u ^ 4 = 1 := by decide +kernel

theorem not_perfect : commutator G ≠ ⊤ := by
  intro h
  have hle : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_def]
    exact comm4 a b
  rw [h] at hle
  exact u_not (hle (Subgroup.mem_top u))

end OMA.P255902

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  exact OMA.P255902.not_perfect (h 3 1 (by norm_num) (by norm_num) le_rfl)
