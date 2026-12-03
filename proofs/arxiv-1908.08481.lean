import OMAStatements.S_arxiv_1908_08481
import Mathlib

open OMA.S_arxiv_1908_08481

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481.main := by
  intro S _inst rev s π ω _involution _noFixed hs _hπ _hω _noSelf _hnoReverse
  intro _rows _stationary _symmetricMass hbalance hunbiased a b hab
  have hstep : ∀ x y, (0 < ω x (rev y) ∨ 0 < ω y (rev x)) → π x / s (rev x) = π y / s (rev y) := by
    intro x y hxy
    by_cases hne : x = y
    · exact congrArg (fun z => π z / s (rev z)) hne
    · have hw : 0 < ω x (rev y) := by
        rcases hxy with h | h
        · exact h
        · rw [hunbiased x y]
          exact h
      have hsx : 0 < s (rev x) := (Set.mem_Ioc.mp (hs (rev x))).1
      have hsy : 0 < s (rev y) := (Set.mem_Ioc.mp (hs (rev y))).1
      have hsx_ne : s (rev x) ≠ 0 := ne_of_gt hsx
      have hsy_ne : s (rev y) ≠ 0 := ne_of_gt hsy
      have hbal := hbalance x y hne
      rw [← hunbiased x y] at hbal
      have hprod : ω x (rev y) * (π x * s (rev y) - π y * s (rev x)) = 0 := by
        calc
          ω x (rev y) * (π x * s (rev y) - π y * s (rev x))
            = π x * (ω x (rev y) * s (rev y)) - π y * (ω x (rev y) * s (rev x)) := by ring
          _ = π y * (ω x (rev y) * s (rev x)) - π y * (ω x (rev y) * s (rev x)) := by rw [hbal]
          _ = 0 := by ring
      have hcross : π x * s (rev y) = π y * s (rev x) := by
        rcases mul_eq_zero.mp hprod with hw0 | hsub
        · linarith
        · linarith
      rw [div_eq_div_iff hsx_ne hsy_ne]
      linear_combination hcross
  change Relation.EqvGen (fun x y => 0 < ω x (rev y) ∨ 0 < ω y (rev x)) a b at hab
  induction hab
  case rel =>
    apply hstep
    assumption
  case refl =>
    rfl
  case symm =>
    symm
    assumption
  case trans =>
    linarith
