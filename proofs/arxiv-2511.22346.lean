import OMAStatements.S_arxiv_2511_22346

open OMA.S_arxiv_2511_22346

private noncomputable def switchingClasses (m n k : ℕ) :
    Quot (Switch m n k) ≃ Footprint m n k where
  toFun := Quot.lift Prod.fst (fun _ _ h ↦ h.1)
  invFun := fun f ↦ Quot.mk _ (f, 1)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ p =>
      obtain ⟨f, σ⟩ := p
      change Quot.mk (Switch m n k) (f, 1) = Quot.mk _ (f, σ)
      induction σ using Equiv.Perm.swap_induction_on with
      | one => rfl
      | swap_mul σ i j hij ih =>
        exact ih.trans (Quot.sound ⟨rfl, i, j, hij, rfl⟩)
  right_inv := fun _ ↦ rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k _ _
  rw [Nat.card_congr (switchingClasses m n k), Nat.card_prod, Nat.card_perm, Nat.card_fin,
    Nat.mul_comm]
