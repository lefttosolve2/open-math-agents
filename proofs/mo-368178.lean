import OMAStatements.S_mo_368178
import Mathlib

/-!
The statement fails for the path on three vertices with centre 0.

Removing the vertices in the order 1, 0, 2 is greedy in the sense of the statement, because the
remaining degree at a step only counts the vertices at later positions: its profile is 1, 1, 0.
Removing them in the order 0, 1, 2 gives the profile 2, 0, 0. The second profile majorizes the
first, but the first does not majorize the second: no single entry of 1, 1, 0 is at least 2.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  have key := @h 3
    ⟨fun a b => (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0), ⟨fun _ _ hab => hab.symm⟩,
      ⟨fun _ ha => ha.elim (fun h1 => h1.2 h1.1) (fun h1 => h1.2 h1.1)⟩⟩
    (fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0))))
    (Equiv.swap 0 1) (by unfold OMA.S_mo_368178.greedy; decide) 1
    (by unfold OMA.S_mo_368178.majorizes; decide)
  have key2 := key {0}
  revert key2
  decide
