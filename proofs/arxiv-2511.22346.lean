import OMAStatements.S_arxiv_2511_22346
import Mathlib

private lemma quot_switch_eq_one (m n k : ℕ) (f : OMA.S_arxiv_2511_22346.Footprint m n k)
    (σ : Equiv.Perm (Fin k)) :
    Quot.mk (OMA.S_arxiv_2511_22346.Switch m n k) (f, σ) =
      Quot.mk (OMA.S_arxiv_2511_22346.Switch m n k) (f, 1) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rfl
  | swap_mul τ x y hxy ih =>
    have hstep : OMA.S_arxiv_2511_22346.Switch m n k (f, τ) (f, Equiv.swap x y * τ) :=
      ⟨rfl, x, y, hxy, rfl⟩
    exact (Quot.sound hstep).symm.trans ih

private def quotFootprintEquiv (m n k : ℕ) :
    Quot (OMA.S_arxiv_2511_22346.Switch m n k) ≃ OMA.S_arxiv_2511_22346.Footprint m n k where
  toFun := Quot.lift Prod.fst (fun _ _ h => h.1)
  invFun := fun f => Quot.mk _ (f, 1)
  left_inv := fun q => Quot.inductionOn q fun ⟨f, σ⟩ => (quot_switch_eq_one m n k f σ).symm
  right_inv := fun _ => rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k _ _
  have h1 : Nat.card (OMA.S_arxiv_2511_22346.Placement m n k) =
      Nat.card (OMA.S_arxiv_2511_22346.Footprint m n k) * Nat.card (Equiv.Perm (Fin k)) :=
    Nat.card_prod _ _
  have h2 : Nat.card (Equiv.Perm (Fin k)) = k.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have h3 : Nat.card (Quot (OMA.S_arxiv_2511_22346.Switch m n k)) =
      Nat.card (OMA.S_arxiv_2511_22346.Footprint m n k) :=
    Nat.card_congr (quotFootprintEquiv m n k)
  rw [h1, h2, h3, mul_comm]
