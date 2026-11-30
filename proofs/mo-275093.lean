import OMAStatements.S_mo_275093
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity

-- The sign of a walk is (-1)^length, and a proper 2-colouring alternates along the walk, so a
-- closed walk has even length.

namespace OMA.P275093

open OMA.S_mo_275093

theorem sign_eq {V : Type} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkSign (fun _ _ => -1) w = (-1) ^ w.length := by
  induction w with
  | nil => simp [walkSign]
  | cons h p ih => simp [walkSign, ih, pow_succ]

theorem fin2 : ∀ a b c : Fin 2, a ≠ b → (a = c ↔ ¬ b = c) := by decide

theorem parity {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {u v : V}
    (w : G.Walk u v) : (c u = c v ↔ Even w.length) := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    exact fin2 _ _ _ (c.valid h)

end OMA.P275093

open OMA.P275093 in
theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hG u w
  obtain ⟨c⟩ := hG
  rw [sign_eq]
  exact ((parity c w).1 rfl).neg_one_pow
