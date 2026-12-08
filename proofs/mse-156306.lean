import OMAStatements.S_mse_156306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_156306.main := by
  refine ⟨ZMod 3 × ZMod 3 × ZMod 3,
    { mul := fun p q => (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.1 * q.2.1)
      one := (0, 0, 0)
      inv := fun p => (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1)
      div := fun p q => (p.1 + -q.1, p.2.1 + -q.2.1, p.2.2 + (-q.2.2 + q.1 * q.2.1) + p.1 * -q.2.1)
      div_eq_mul_inv := fun _ _ => rfl
      npow := fun n x => Nat.rec (motive := fun _ => ZMod 3 × ZMod 3 × ZMod 3) (0, 0, 0)
        (fun _ acc => (acc.1 + x.1, acc.2.1 + x.2.1, acc.2.2 + x.2.2 + acc.1 * x.2.1)) n
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      zpow := fun z x => Int.rec (motive := fun _ => ZMod 3 × ZMod 3 × ZMod 3)
        (fun n => Nat.rec (motive := fun _ => ZMod 3 × ZMod 3 × ZMod 3) (0, 0, 0)
          (fun _ acc => (acc.1 + x.1, acc.2.1 + x.2.1, acc.2.2 + x.2.2 + acc.1 * x.2.1)) n)
        (fun n => (fun p : ZMod 3 × ZMod 3 × ZMod 3 => (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1))
          (Nat.rec (motive := fun _ => ZMod 3 × ZMod 3 × ZMod 3) (0, 0, 0)
            (fun _ acc => (acc.1 + x.1, acc.2.1 + x.2.1, acc.2.2 + x.2.2 + acc.1 * x.2.1)) (n + 1)))
        z
      zpow_zero' := fun _ => rfl
      zpow_succ' := fun _ _ => rfl
      zpow_neg' := fun _ _ => rfl
      mul_assoc := by
        rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
        show (a1 + b1 + c1, a2 + b2 + c2, a3 + b3 + a1 * b2 + c3 + (a1 + b1) * c2) =
          (a1 + (b1 + c1), a2 + (b2 + c2), a3 + (b3 + c3 + b1 * c2) + a1 * (b2 + c2))
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
      one_mul := by
        rintro ⟨a1, a2, a3⟩
        show (0 + a1, 0 + a2, 0 + a3 + 0 * a2) = (a1, a2, a3)
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
      mul_one := by
        rintro ⟨a1, a2, a3⟩
        show (a1 + 0, a2 + 0, a3 + 0 + a1 * 0) = (a1, a2, a3)
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
      inv_mul_cancel := by
        rintro ⟨a1, a2, a3⟩
        show (-a1 + a1, -a2 + a2, -a3 + a1 * a2 + a3 + -a1 * a2) = (0, 0, 0)
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring },
    ?_, (1, 0, 0), (0, 1, 0), ?_⟩
  · decide
  · decide
