import OMAStatements.S_mo_281138
import Mathlib.Tactic.Ring

open OMA.S_mo_281138

private def total (L : List Expr) : Totals :=
  ⟨L.length, (L.map value).sum, (L.map (fun e => (value e)^2)).sum⟩

private theorem appendTotal (L R : List Expr) : total (L++R) = plus (total L) (total R) := by
  simp [total,plus,List.map_append]

private theorem pairTotal (m : Bool) (l : Expr) (R : List Expr) :
    total (R.flatMap (graft m l)) = combine m (total [l]) (total R) := by
  induction R with
  | nil => cases m <;> simp [total,combine]
  | cons r R ih =>
    rw [List.flatMap_cons, appendTotal, ih]
    cases m <;> simp [total,graft,combine,plus,value] <;> ring_nf <;> simp

private theorem crossTotal (m : Bool) (L R : List Expr) :
    total (L.flatMap fun l => R.flatMap (graft m l)) = combine m (total L) (total R) := by
  induction L with
  | nil => cases m <;> simp [total,combine]
  | cons l L ih =>
    rw [List.flatMap_cons,appendTotal,pairTotal,ih]
    cases m <;> simp [total,combine,plus] <;> ring_nf <;> simp

private theorem flattenTotal (xs : List (List Expr)) :
    total xs.flatten = (xs.map total).foldr plus zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTotal,ih]

private theorem statsCorrect (k : ℕ) : stats k = total (formulas k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [stats, total, formulas, value]
    | succ k =>
      rw [formulas,stats,flattenTotal,List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply]
      rw [crossTotal,ih i.val i.isLt, ih (k-i.val) (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_281138.main := by
  intro k
  rw [statsCorrect]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


