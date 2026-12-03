import OMAStatements.S_mo_231938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro hU
    have off : ∀ i j, i ≠ j → A i j = 0 := by
      intro i j hij
      let d : Fin n → ℂ := fun k => if k = j then -1 else 1
      have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext k
        simp only [d, Pi.star_apply]
        split_ifs <;> simp
      have h := congrFun (congrFun (hU _ hd) i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      simp only [d, if_pos rfl, if_neg hij] at h
      linear_combination -h / 2
    have diag : ∀ i j, A i i = A j j := by
      intro i j
      let σ : Equiv.Perm (Fin n) := Equiv.swap i j
      have hP : σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
          ← Matrix.permMatrix_mul]
        simp
      have h := congrFun (congrFun (hU _ hP) i) j
      rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at h
      simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, Subsingleton.elim _ _⟩
    · refine ⟨A ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
      ext i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [diag i ⟨0, hn⟩]
      · simp [hij, off i j hij]
  · rintro ⟨c, rfl⟩ U _
    exact (Matrix.scalar_commute c (fun r => Commute.all c r) U).eq
