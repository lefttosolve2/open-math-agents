import OMAStatements.S_mo_326406
import Mathlib

/-!
# MO 326406: a nonabelian group with a Hadamard difference set fixed by inversion

AI-assisted (Claude). Credit @timlantin.
Source: MathOverflow question 326406.

Witness: G = D_8 x C_2 (order 16), u = 2, and the 6-element set
D = {(1,0), (1,1), (r,0), (r^3,0), (s,0), (r^2 s,1)}, a (16,6,2) difference set
with D^{-1} = D. Everything is checked by kernel evaluation.
-/

namespace OMA.P326406

/-- The ambient group: dihedral group of order 8 times a group of order 2. -/
abbrev G : Type := DihedralGroup 4 × Multiplicative (ZMod 2)

/-- The nonidentity element of the order-2 factor. -/
abbrev c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The reversible (16,6,2) difference set. -/
abbrev D : Finset G :=
  {(DihedralGroup.r 0, 1), (DihedralGroup.r 0, c), (DihedralGroup.r 1, 1),
   (DihedralGroup.r 3, 1), (DihedralGroup.sr 0, 1), (DihedralGroup.sr 2, c)}

theorem card_G : Fintype.card G = 4 * 2 ^ 2 := by decide +kernel

theorem card_D : D.card = 2 * 2 ^ 2 - 2 := by decide +kernel

theorem diff_count : ∀ g : G, g ≠ 1 →
    ((D.product D).filter (fun p => p.1 * p.2⁻¹ = g)).card = 2 ^ 2 - 2 := by
  decide +kernel

theorem inv_D : D.image (fun d => d⁻¹) = D := by decide +kernel

theorem noncomm : ∃ a b : G, a * b ≠ b * a :=
  ⟨(DihedralGroup.r 1, 1), (DihedralGroup.sr 0, 1), by decide +kernel⟩

end OMA.P326406

theorem OMA.solution : type_of% @OMA.S_mo_326406.main :=
  ⟨OMA.P326406.G, inferInstance, inferInstance, inferInstance, OMA.P326406.D, 2,
    by norm_num, OMA.P326406.card_G, OMA.P326406.card_D, OMA.P326406.diff_count,
    OMA.P326406.inv_D, OMA.P326406.noncomm⟩
