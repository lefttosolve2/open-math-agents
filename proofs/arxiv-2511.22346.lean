import OMAStatements.S_arxiv_2511_22346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k _ _
  let e : Quot (OMA.S_arxiv_2511_22346.Switch m n k) ≃ OMA.S_arxiv_2511_22346.Footprint m n k :=
    { toFun := Quot.lift Prod.fst (fun _ _ h => h.1)
      invFun := fun fp => Quot.mk _ (fp, 1)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk p =>
          obtain ⟨fp, σ⟩ := p
          show Quot.mk _ (fp, 1) = Quot.mk _ (fp, σ)
          induction σ using Equiv.Perm.swap_induction_on with
          | one => rfl
          | swap_mul f x y hxy ih =>
            rw [ih]
            exact Quot.sound ⟨rfl, x, y, hxy, rfl⟩
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin k),
    Fintype.card_fin, mul_comm]
