import OMAStatements.S_mo_266521
import Mathlib

/-!
# Proof of group Latin-square transpose isotopy (`mo-266521`)

For any group `G`, left and right translations `b ↦ a * b` and `b ↦ b * a` are
bijective (every group multiplication table is a Latin square), and setting the
row, column, and symbol permutations all equal to inversion `x ↦ x⁻¹` yields
the transpose isotopy identity `(a * b)⁻¹ = b⁻¹ * a⁻¹`.
-/

namespace OMA.P_mo_266521

/-- Every group multiplication table is a Latin square isotopic to its transpose
via group inversion on rows, columns, and symbols. -/
theorem proved_main :
    ∀ (G : Type) [Group G],
      (∀ a : G, Function.Bijective (fun b : G => a * b) ∧
        Function.Bijective (fun b : G => b * a)) ∧
      ∃ (row col sym : Equiv.Perm G), ∀ a b : G,
        sym (a * b) = col b * row a := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩, ?_⟩
  let invPerm : Equiv.Perm G := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  exact ⟨invPerm, invPerm, invPerm, fun a b => mul_inv_rev a b⟩

end OMA.P_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main :=
  OMA.P_mo_266521.proved_main
