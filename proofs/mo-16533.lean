import OMAStatements.S_mo_16533
import Mathlib

/-!
The statement is false. A complex polynomial without roots has degree `0` (the field is algebraically
closed), so all its coefficients of positive index vanish; this contradicts the claim at
`m = N + 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16533.main) := by
  rintro ⟨N, h⟩
  obtain ⟨p, -, hroot, hcoeff⟩ := h (N + 1) (Nat.le_succ N)
  have hdeg : p.degree = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hne
    exact hroot z hz
  apply hcoeff
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le]
  exact Nat.succ_pos N
