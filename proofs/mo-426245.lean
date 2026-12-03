import OMAStatements.S_mo_426245
import Mathlib

open OMA.S_mo_426245

namespace OMA.X_mo_426245

def p (x y z : F) : F := if x = y ∧ y = z then η else 0

lemma pSymm : ∀ x y z : F, p x y z = p x z y := by decide
lemma pRotate : ∀ x y z : F, p x y z = p y z x := by decide
lemma pInv : ∀ x y z : F, p x y z = p (x+y+z) y z := by decide
lemma pCross : ∀ x y z w : F,
    p x y z + p x y w + p (x+y+z) (x+y+w) y =
      p x y z + p x z w + p (x+y+z) (x+z+w) z := by decide

end OMA.X_mo_426245

open OMA.X_mo_426245

theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  have h2 : (2 : F) = 0 := by decide
  have h3 : (3 : F) = 1 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y z
    apply Prod.ext
    · change x.1+y.1+z.1 = x.1+z.1+y.1
      abel
    · change x.2+y.2+z.2+p x.1 y.1 z.1 = x.2+z.2+y.2+p x.1 z.1 y.1
      rw [← pSymm]
      abel
  · intro x y z
    apply Prod.ext
    · change x.1+y.1+z.1 = y.1+z.1+x.1
      abel
    · change x.2+y.2+z.2+p x.1 y.1 z.1 = y.2+z.2+x.2+p y.1 z.1 x.1
      rw [pRotate x.1 y.1 z.1]
      abel
  · intro x y z
    apply Prod.ext
    · change (x.1+y.1+z.1)+y.1+z.1 = x.1
      ring_nf
      simp [h2]
    · change (x.2+y.2+z.2+p x.1 y.1 z.1)+y.2+z.2+
        p (x.1+y.1+z.1) y.1 z.1 = x.2
      rw [← pInv]
      ring_nf
      simp [h2]
  · intro x y z w
    apply Prod.ext
    · change (x.1+y.1+z.1)+(x.1+y.1+w.1)+y.1 =
        (x.1+y.1+z.1)+(x.1+z.1+w.1)+z.1
      ring_nf
      simp [h2,h3, add_comm, add_left_comm, add_assoc]
    · change (x.2+y.2+z.2+p x.1 y.1 z.1)+(x.2+y.2+w.2+p x.1 y.1 w.1)+y.2+
          p (x.1+y.1+z.1) (x.1+y.1+w.1) y.1 =
        (x.2+y.2+z.2+p x.1 y.1 z.1)+(x.2+z.2+w.2+p x.1 z.1 w.1)+z.2+
          p (x.1+y.1+z.1) (x.1+z.1+w.1) z.1
      have e (a b c d : F) : (a+b+c)+(a+b+d)+b = b+c+d := by
        ring_nf
        simp [h2,h3,add_comm,add_left_comm,add_assoc]
      calc
        _ = ((x.2+y.2+z.2)+(x.2+y.2+w.2)+y.2) +
            (p x.1 y.1 z.1 + p x.1 y.1 w.1 + p (x.1+y.1+z.1) (x.1+y.1+w.1) y.1) := by abel
        _ = ((x.2+z.2+y.2)+(x.2+z.2+w.2)+z.2) +
            (p x.1 y.1 z.1 + p x.1 z.1 w.1 + p (x.1+y.1+z.1) (x.1+z.1+w.1) z.1) := by
          rw [e, e, pCross, add_comm y.2 z.2]
        _ = _ := by abel
  · dsimp only
    unfold Distinct3
    repeat' apply And.intro
    all_goals decide
