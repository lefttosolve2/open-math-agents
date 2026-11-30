import OMAStatements.S_mo_285284
import Mathlib

/-!
If `+ = ·` distributes, then `x (y z) = x (y + z) = x y + x z = (x y) (x z)`, and similarly on
the right. Conversely the self-distributive identities make `+ := ·` a monosemiring. The
semigroup `(ℕ, +)` is not self-distributive: `1 + (1 + 1) = 3 ≠ 4 = (1 + 1) + (1 + 1)`.
-/

namespace OMA.P285284

open OMA.S_mo_285284

lemma iff_sd (S : Type) [Semigroup S] : ExtendsToMonosemiring S ↔
    ((∀ x y z : S, x * (y * z) = x * y * (x * z)) ∧
      (∀ x y z : S, x * y * z = x * z * (y * z))) := by
  constructor
  · rintro ⟨add, _, hl, hr, he⟩
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩
    · rw [he y z, hl, ← he]
    · rw [he x y, hr, ← he]
  · rintro ⟨hl, hr⟩
    refine ⟨(· * ·), fun x y z => mul_assoc x y z, fun x y z => hl x y z, fun x y z => hr x y z,
      fun x y => rfl⟩

lemma not_nat : ¬ ExtendsToMonosemiring (Multiplicative ℕ) := by
  intro h
  have h1 := ((iff_sd _).mp h).1 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)
  have h2 := congrArg Multiplicative.toAdd h1
  simp only [toAdd_mul, toAdd_ofAdd] at h2
  omega

end OMA.P285284

open OMA.P285284 in
theorem OMA.solution : type_of% @OMA.S_mo_285284.main :=
  ⟨fun S _ => iff_sd S, ⟨Multiplicative ℕ, inferInstance, not_nat⟩⟩
