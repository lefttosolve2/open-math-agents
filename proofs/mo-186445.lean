import OMAStatements.S_mo_186445
import Mathlib

-- Proof against a statement another account has sent (pull request 149049); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J hJ
  have key : ∀ k : Fin 3, J k k < 0 := by
    intro k
    have h := hJ (Pi.single k 1) (by
      intro h0
      have := congrFun h0 k
      simp at this)
    have e : (∑ i, ∑ j, (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i * (-(J i j + J j i) / 2) *
        (Pi.single k (1 : ℝ) : Fin 3 → ℝ) j) = -(J k k + J k k) / 2 := by
      simp [Pi.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
    rw [e] at h
    linarith
  rw [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]
