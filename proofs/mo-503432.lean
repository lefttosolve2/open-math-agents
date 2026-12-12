import OMAStatements.S_mo_503432
import Mathlib

open OMA.S_mo_503432
theorem OMA.solution : type_of% @OMA.S_mo_503432.main := by
  intro m k l
  let e : PairAt m true ≃ Fin (m+1) :=
    { toFun := fun a => a.val.1
      invFun := fun i => ⟨(i,⟨m-i.val,by omega⟩), by simp; omega⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,h⟩
        apply Subtype.ext
        exact Prod.ext rfl (Fin.ext (by simp at h ⊢; omega))
      right_inv := fun _ => rfl }
  let f : PairAt m false ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨(0,0),by simp⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,h⟩
        apply Subtype.ext
        change a.val + b.val = 0 at h
        exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      right_inv := fun _ => rfl }
  have h : Nat.card (Fin k → PairAt m true) = (m+1)^k := by
    rw [Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin k)) e)]
    simp [Nat.card_eq_fintype_card]
  constructor
  · rw [Nat.card_prod,h,Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin l)) f)]
    simp [Nat.card_eq_fintype_card]
  · intro hm
    let _ : IsEmpty {_x : Fin k → PairAt m true // m = 0} :=
      ⟨fun x => hm.ne' x.property⟩
    exact ⟨h,Nat.card_of_isEmpty⟩
