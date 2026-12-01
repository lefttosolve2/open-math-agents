import OMAStatements.S_mo_269368

-- Problem: fixed points x = g^x modulo a prime (MathOverflow 269368)
-- Credit: @yhay81
-- Proof: a finite check of the twenty listed triples by kernel evaluation.

open OMA.S_mo_269368

theorem OMA.solution : type_of% @OMA.S_mo_269368.main := by
  show ∀ t ∈ ([(5, 2, 1), (5, 3, 0), (7, 3, 3), (7, 5, 0), (11, 2, 1), (11, 6, 0),
      (11, 7, 0), (11, 8, 1), (13, 2, 1), (13, 6, 2), (13, 7, 0), (13, 11, 1), (17, 3, 1),
      (17, 5, 1), (17, 6, 2), (17, 7, 2), (17, 10, 1), (17, 11, 2), (17, 12, 1), (17, 14, 0)] :
      List (ℕ × ℕ × ℕ)), IsGen t.1 t.2.1 ∧ fixCount t.1 t.2.1 = t.2.2
  decide +kernel
