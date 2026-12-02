import OMAStatements.S_mse_1937763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1937763.main := by
  intro s f h
  refine Finset.prod_induction f (fun x => x % 4 = 1) ?_ (by norm_num) h
  intro a b ha hb
  have ha' : a % 4 = 1 := ha
  have hb' : b % 4 = 1 := hb
  show a * b % 4 = 1
  rw [Int.mul_emod, ha', hb']
  norm_num
