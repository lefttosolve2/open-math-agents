import OMAStatements.S_oeis_a258173

namespace OMA.P258173

open OMA.S_oeis_a258173

private theorem downs_only (h : ℕ) : walk 0 h false = 1 := by
  induction h with
  | zero => rw [walk]
  | succ h ih => rw [walk]; simp [ih]

private theorem before_up (u h : ℕ) :
    walk (u+1) h false = ∑ j ∈ Finset.range (h+1), walk u (j+1) true := by
  induction h with
  | zero => rw [walk]; simp
  | succ h ih =>
    rw [walk, Finset.sum_range_succ, ih]
    simp [add_comm]
    congr 1; omega

private theorem after_up (u : ℕ) : ∀ h : ℕ, walk u (h+1) true = table u h := by
  induction u with
  | zero =>
    intro h
    rw [walk,table,downs_only]
    simp
  | succ u ih =>
    intro h
    rw [walk, table, before_up, ih (h+1)]
    apply congrArg (fun s => table u (h+1) + (h+1)*s)
    exact Finset.sum_congr rfl (fun j _ => ih j)

private theorem empty_value : a 0 = 1 := by rw [a,walk]

private theorem at_succ (n : ℕ) : a (n+1) = table n 0 := by
  rw [a,walk]
  exact after_up n 0

private theorem controls : [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] = [1,1,3,12,58,321,1975,13265] := by
  rw [empty_value,at_succ 0,at_succ 1,at_succ 2,at_succ 3,at_succ 4,at_succ 5,at_succ 6]
  decide

theorem solution : type_of% @OMA.S_oeis_a258173.main := by
  refine ⟨empty_value,?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
  simpa using at_succ r

end OMA.P258173

theorem OMA.solution : type_of% @OMA.S_oeis_a258173.main := OMA.P258173.solution
