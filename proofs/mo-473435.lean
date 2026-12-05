import OMAStatements.S_mo_473435
import Mathlib.Data.Set.Lattice

/-!
# Failure of chain preservation for `∃ x ∀ y ∃ z [x R z ∧ z R y]` (MathOverflow 473435)

Take `M = ℕ`, `R x y ↔ y ≤ x`, and `A n = Set.Iic n = {m | m ≤ n}`. Each induced substructure
`(A n, R)` satisfies `∃ x ∈ A n, ∀ y ∈ A n, ∃ z ∈ A n, R x z ∧ R z y` via `x = z = n`, whereas
the union `⋃ n, A n` fails it since for any `x` taking `y = x + 1` leaves no `z` with `z ≤ x`
and `x + 1 ≤ z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x y => y ≤ x, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n m hm
    exact Nat.le_trans hm (Nat.le_succ n)
  · intro n
    refine ⟨n, Set.mem_Iic.mpr le_rfl, fun y hy => ⟨n, Set.mem_Iic.mpr le_rfl, le_rfl, hy⟩⟩
  · rintro ⟨x, _, hx⟩
    have hy : x + 1 ∈ ⋃ n : ℕ, Set.Iic n := Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨z, _, hzx, hxyz⟩ := hx (x + 1) hy
    exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_trans hxyz hzx))
