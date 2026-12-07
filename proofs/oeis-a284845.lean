import OMAStatements.S_oeis_a284845

namespace OMA.S_oeis_a284845

private def rotate (n : ℕ) (a : Fin (n + 4)) (p : Equiv.Perm (Fin (n + 4))) :
    Equiv.Perm (Fin (n + 4)) := (Equiv.addRight a).trans p

lemma rotate_allowed (n : ℕ) (a : Fin (n + 4)) (p : Equiv.Perm (Fin (n + 4)))
    (h : avoids n p = true) : avoids n (rotate n a p) = true := by
  simp only [avoids, decide_eq_true_eq] at h ⊢
  exact fun i => by simpa [rotate, add_right_comm] using h (i + a)

def unroot (n : ℕ) : Allowed n ≃ Fin (n + 4) × Cycle n where
  toFun p :=
    let a := p.1.symm 0
    (a, ⟨rotate n a p.1, rotate_allowed n a p.1 p.2, by
      simp [rotate, a]⟩)
  invFun x := ⟨rotate n (-x.1) x.2.1, rotate_allowed n (-x.1) x.2.1 x.2.2.1⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    simp [rotate, add_assoc]
  right_inv x := by
    obtain ⟨a, q⟩ := x
    have ha : (rotate n (-a) q.1).symm 0 = a := by
      apply (rotate n (-a) q.1).injective
      simp [rotate, q.2.2]
    apply Prod.ext
    · exact ha
    · apply Subtype.ext
      ext i
      simp [rotate, add_assoc, (Equiv.symm_apply_eq _).2 q.2.2.symm]

end OMA.S_oeis_a284845

open OMA.S_oeis_a284845 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284845.main := by
  intro n _
  rw [Fintype.card_congr (unroot n), Fintype.card_prod, Fintype.card_fin]
