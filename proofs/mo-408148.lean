import OMAStatements.S_mo_408148
import Mathlib

theorem OMA.S_mo_408148.mat_eq_of_sub {R : Type} [Subsingleton R]
    (M N : OMA.S_mo_408148.Mat R) (h1 : M.rows = N.rows) (h2 : M.cols = N.cols) : M = N := by
  obtain ⟨m, n, e⟩ := M
  obtain ⟨m', n', e'⟩ := N
  simp only at h1 h2
  subst h1 h2
  congr
  exact Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    let A : OMA.S_mo_408148.Mat R := ⟨1, 1, fun _ _ => 1⟩
    let B : OMA.S_mo_408148.Mat R := ⟨1, 0, fun _ _ => 0⟩
    have hab := h A B
    let f : OMA.S_mo_408148.Mat R → R := fun M =>
      if hM : M.rows = 2 ∧ M.cols = 1 then M.entries (Fin.cast hM.1.symm 0) (Fin.cast hM.2.symm 0)
      else 0
    have h1 : f (OMA.S_mo_408148.dsum A B) = 1 := by
      simp [f, OMA.S_mo_408148.dsum, A, B, Matrix.reindex_apply]
      rfl
    have h2 : f (OMA.S_mo_408148.dsum B A) = 0 := by
      simp [f, OMA.S_mo_408148.dsum, A, B, Matrix.reindex_apply]
      rfl
    rw [hab, h2] at h1
    exact zero_ne_one h1
  · intro _ A B
    apply OMA.S_mo_408148.mat_eq_of_sub
    · simp [OMA.S_mo_408148.dsum, Nat.add_comm]
    · simp [OMA.S_mo_408148.dsum, Nat.add_comm]

