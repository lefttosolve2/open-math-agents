import OMAStatements.S_mo_38992
import Mathlib
open OMA.S_mo_38992
private lemma fork_one (a : ℕ) : total (fork a) = 1 := by
 cases a with
 | zero => norm_num [fork,total]
 | succ a =>
   simp only [fork, Nat.succ_ne_zero, ↓reduceIte, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
   have h : (2 * ((a + 1 + 2) - 1) : ℕ) ≠ 0 := by omega
   have he : 1+1+2*(a+1) = 2*((a+1+2)-1) := by omega
   rw [he]; exact div_self (by exact_mod_cast h)
private lemma append_total (a b : List (ℕ × ℕ)) : total (a++b) = total a + total b := by simp [total]
private lemma half (a : ℕ) : ((1+a : ℕ):ℚ) / (2*(a+1):ℕ) = 1/2 := by
 have h : (a:ℚ)+1 ≠ 0 := by positivity
 push_cast
 field_simp
 <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
 intro x
 cases x with
 | Binter a b =>
   intro _
   rw [parts, append_total, fork_one]
   have h : (2:ℚ)*((b:ℚ)+1) ≠ 0 := by positivity
   norm_num [total,selectedLabel, h]
 | Bend a => intro _; exact fork_one a
 | Dinter a b => intro _; rw [parts,append_total,fork_one,fork_one]; norm_num [selectedLabel]
 | Cinter a b => intro _; simp only [parts,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]; rw [half,half]; norm_num [selectedLabel]
 | Ecentre t => fin_cases t <;> norm_num [eligible,parts,total,selectedLabel,arms,centre,armLabels,List.range_succ]
 | Earm t a p => fin_cases t <;> fin_cases a <;> fin_cases p <;> norm_num [eligible,parts,total,selectedLabel,arms,centre,armLabels,List.range_succ,starH,List.insertionSort,List.orderedInsert]
 | F p => fin_cases p <;> norm_num [eligible,parts,total,selectedLabel]
 | G p => fin_cases p <;> norm_num [eligible,parts,total,selectedLabel]
