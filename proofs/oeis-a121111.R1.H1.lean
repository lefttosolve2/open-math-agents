import OMAReductions.R_oeis_a121111_R1

-- Step oeis-a121111.R1.H1: hypothesis H1 of reduction oeis-a121111.R1
-- Credit: @walterreade

open OMA.S_oeis_a121111

namespace OeisA121111H1

private def checkAll : Bool :=
  (List.range 301).all (fun n => dp^[11] n < 10)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA121111H1

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hle _ _
  have hall := OeisA121111H1.checkAll_ok
  unfold OeisA121111H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall n (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h
