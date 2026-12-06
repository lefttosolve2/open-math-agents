import OMAStatements.S_mo_243922
import Mathlib
open OMA.S_mo_243922
theorem OMA.solution : type_of% @OMA.S_mo_243922.main := by
  intro G _ _ p _ i r h _
  let f := ZMod.toAddCircle (N := p)
  let c (x y : G) := f ((r x).toAdd.1 * (r y).toAdd.2)
  refine ⟨c, ?_, ?_⟩
  · intro x y z
    dsimp only [c]
    rw [r.map_mul x y, r.map_mul y z]
    change f (_ * _) + f ((_ + _) * _) = f (_ * _) + f (_ * (_ + _))
    rw [add_mul, mul_add, map_add, map_add]
    abel
  · rintro ⟨b, hb⟩
    let u : E p := Multiplicative.ofAdd (1,0)
    let v : E p := Multiplicative.ofAdd (0,1)
    change ∀ x y, c (i x) (i y) = b x + b y - b (x*y) at hb
    have eq : c (i u) (i v) = c (i v) (i u) := by rw [hb u v, hb v u, mul_comm u v, add_comm (b u)]
    dsimp only [c] at eq
    rw [h u, h v] at eq
    change f (1 * 1) = f (0 * 0) at eq
    simp only [mul_one, mul_zero] at eq
    exact one_ne_zero (ZMod.toAddCircle_injective p eq)
