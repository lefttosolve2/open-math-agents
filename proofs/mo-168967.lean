import OMAStatements.S_mo_168967
import Mathlib

/-!
Counterexample. In the submonoid `M = {0, 1, 2}` of `(ZMod 4, ·)` (where `2 · 2 = 0`), reduction
mod `2` gives `p : M →* ZMod 2` with the section `0 ↦ 0, 1 ↦ 1`. The kernel `p⁻¹(1) = {1}` has one
element, so `M` (three elements) is not in bijection with `ker p × ZMod 2` (two elements).
-/


/-- The submonoid `{0, 1, 2}` of `(ZMod 4, ·)`: `2 * 2 = 0`. -/
def S168 : Submonoid (ZMod 4) where
  carrier := {x | x ≠ 3}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    revert a b; decide
  one_mem' := by decide

instance : DecidablePred (· ∈ S168) := fun x => (inferInstance : Decidable (x ≠ 3))

def pS : S168 →* ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toMonoidHom.comp S168.subtype

def sS : ZMod 2 →* S168 where
  toFun x := ⟨if x = 1 then 1 else 0, by
    show (if x = 1 then (1 : ZMod 4) else 0) ≠ 3
    revert x; decide⟩
  map_one' := rfl
  map_mul' := by intro x y; apply Subtype.ext; revert x y; decide

instance : DecidablePred (· ∈ MonoidHom.mker pS) := fun x =>
  (inferInstance : Decidable (pS x = 1))

private theorem disp : ¬ (∀ (M N : Type) [Monoid M] [Monoid N] (p : M →* N) (s : N →* M),
      p.comp s = MonoidHom.id N → Nonempty (M ≃ (MonoidHom.mker p × N))) := by
  intro h
  obtain ⟨e⟩ := h S168 (ZMod 2) pS sS (by ext x; revert x; decide)
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod] at h1
  revert h1
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := disp
