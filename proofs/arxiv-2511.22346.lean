import OMAStatements.S_arxiv_2511_22346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k _ _
  classical
  have key : ∀ σ : Equiv.Perm (Fin k), ∀ p : OMA.S_arxiv_2511_22346.Placement m n k,
      Quot.mk (OMA.S_arxiv_2511_22346.Switch m n k) p =
        Quot.mk (OMA.S_arxiv_2511_22346.Switch m n k) (p.1, σ * p.2) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro p; simp
    | swap_mul f x y hxy ih =>
      intro p
      rw [ih p]
      apply Quot.sound
      exact ⟨rfl, x, y, hxy, by simp [mul_assoc]⟩
  let e : Quot (OMA.S_arxiv_2511_22346.Switch m n k) ≃ OMA.S_arxiv_2511_22346.Footprint m n k :=
    { toFun := Quot.lift (fun p => p.1) (fun p q h => h.1)
      invFun := fun F => Quot.mk _ (F, 1)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk p =>
          simp only
          rw [key p.2⁻¹ p]
          simp
      right_inv := by intro F; rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin k),
    Fintype.card_fin, mul_comm]
