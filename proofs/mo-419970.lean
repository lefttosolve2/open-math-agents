import OMAStatements.S_mo_419970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  obtain ⟨q, hq, hnq, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := p ^ k) n (pow_ne_zero _ hp.ne_zero)
  exact ⟨q, hq, hnq, hmod⟩
