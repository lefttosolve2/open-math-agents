import OMAReductions.R_oeis_a198443_R1
import Mathlib.Tactic

namespace A198443H1

open OMA.S_oeis_a198443

private lemma table :
    ∀ i : Fin 14, ∀ x : Fin 1024, xs.getD i.val 0 ≤ x.val →
      ds.getD i.val 0 + x.val ^ 5 ≤ (Nat.sqrt (x.val ^ 5) + 1) ^ 2 := by
  decide +kernel

private lemma xs_gt_1023 (i : ℕ) (hlo : 14 ≤ i) (hhi : i < 31) : 1024 ≤ xs.getD i 0 := by
  interval_cases i <;> decide

end A198443H1

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a198443_R1.H1 := by
  intro i hi x hlo hhi
  by_cases hi14 : i < 14
  · exact A198443H1.table ⟨i, hi14⟩ ⟨x, Nat.lt_succ_of_le hhi⟩ hlo
  · have hgt := A198443H1.xs_gt_1023 i (by omega) hi
    omega
