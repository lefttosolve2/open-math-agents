import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1
import Mathlib

namespace OMA.A231577H2R1H1

theorem pos_of_witness (n x : ℕ) (hx : x ∈ Finset.Ico 1 n)
    (hp : (2 ^ x + (n - x) * (n - x + 1) / 2).Prime) : 0 < OeisA231577.a n := by
  unfold OeisA231577.a
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => Nat.zero_le _) hx)
  show 0 < (if (2 ^ x + (n - x) * (n - x + 1) / 2).Prime then 1 else 0)
  rw [if_pos hp]
  exact Nat.one_pos

theorem w20001 : 0 < OeisA231577.a 20001 := by
  have hp : (2 ^ 24 + (20001 - 24) * (20001 - 24 + 1) / 2) = 216327469 := by norm_num
  have hq : Nat.Prime 216327469 := by norm_num
  exact pos_of_witness 20001 24 (Finset.mem_Ico.2 ⟨by norm_num, by norm_num⟩) (by rw [hp]; exact hq)

theorem w20002 : 0 < OeisA231577.a 20002 := by
  have hp : (2 ^ 17 + (20002 - 17) * (20002 - 17 + 1) / 2) = 199841177 := by norm_num
  have hq : Nat.Prime 199841177 := by norm_num
  exact pos_of_witness 20002 17 (Finset.mem_Ico.2 ⟨by norm_num, by norm_num⟩) (by rw [hp]; exact hq)

theorem w20003 : 0 < OeisA231577.a 20003 := by
  have hp : (2 ^ 6 + (20003 - 6) * (20003 - 6 + 1) / 2) = 199950067 := by norm_num
  have hq : Nat.Prime 199950067 := by norm_num
  exact pos_of_witness 20003 6 (Finset.mem_Ico.2 ⟨by norm_num, by norm_num⟩) (by rw [hp]; exact hq)

theorem w20004 : 0 < OeisA231577.a 20004 := by
  have hp : (2 ^ 3 + (20004 - 3) * (20004 - 3 + 1) / 2) = 200030009 := by norm_num
  have hq : Nat.Prime 200030009 := by norm_num
  exact pos_of_witness 20004 3 (Finset.mem_Ico.2 ⟨by norm_num, by norm_num⟩) (by rw [hp]; exact hq)

end OMA.A231577H2R1H1

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A231577H2R1H1.w20001
  · exact OMA.A231577H2R1H1.w20002
  · exact OMA.A231577H2R1H1.w20003
  · exact OMA.A231577H2R1H1.w20004
