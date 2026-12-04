import OMAStatements.S_mo_449793
import Mathlib

private def bits : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rfl

private lemma sumBits (g : Bool → Bool → ℚ) :
    (∑ f : Fin 2 → Bool, g (f 0) (f 1)) = ∑ x, ∑ y, g x y :=
  (bits.sum_comp (fun p => g p.1 p.2)).trans (Fintype.sum_prod_type _)

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  constructor
  · let g : Bool → Bool → ℚ := fun a b =>
      (((if a then (1 : ℚ) else -1) + (if b then 1 else -1)) / 2) ^ 2
    have h := sumBits g
    change (∑ f : Fin 2 → Bool, g (f 0) (f 1)) / 4 = 1 / 2
    rw [h]
    norm_num [Fintype.sum_bool]
    grind
  · let g : Bool → Bool → ℚ := fun a b =>
      (((if a then (1 : ℚ) else -1) - (if b then 1 else -1)) / 2) ^ 2
    have h := sumBits g
    change (∑ f : Fin 2 → Bool, g (f 0) (f 1)) / 4 = 1 / 2
    rw [h]
    norm_num [Fintype.sum_bool]
    grind
