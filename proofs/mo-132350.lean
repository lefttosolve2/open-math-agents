import OMAStatements.S_mo_132350
import Mathlib
open OMA.S_mo_132350
private lemma axis (a x y r p q : ℝ) (hp : r ≤ p) (hq : r ≤ q)
    (hx : |a-x| < r+p) (hy : |a-y| < r+q)
    (h : decide (a ≤ x) = decide (a ≤ y)) : |x-y| < p+q := by
  rw [abs_lt] at hx hy ⊢
  by_cases h₁ : a ≤ x <;> by_cases h₂ : a ≤ y <;> simp_all <;> constructor <;> linarith
private def box (x y : ℝ) : Sq := ⟨x,y,1,by norm_num⟩
theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  constructor
  · intro n a s hs hd
    let f (i : Fin n) := (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))
    have hf : Function.Injective f := by
      intro i j e
      by_contra hij
      apply hd i j hij
      exact ⟨axis _ _ _ _ _ _ (hs i).1 (hs j).1 (hs i).2.1 (hs j).2.1 (congrArg Prod.fst e), axis _ _ _ _ _ _ (hs i).1 (hs j).1 (hs i).2.2 (hs j).2.2 (congrArg Prod.snd e)⟩
    simpa using Fintype.card_le_of_injective f hf
  · intro H
    let s : Fin 5 → Sq := ![box (-2) (-2), box (-2) 0, box (-2) 2, box 0 2, box 2 2]
    have h := H 5 (box 0 0) s (by intro i; fin_cases i <;> norm_num [s,box,touch,Matrix.cons_val_succ]) (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [s,box,hit,Matrix.cons_val_succ] at *)
    omega
