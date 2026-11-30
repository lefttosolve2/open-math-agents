import OMAReductions.R_OeisA230241_conjecture_R1_H2_R1
import Mathlib


/-! Each `n ≤ 6000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA230241_conjecture_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230241.a _
    unfold OeisA230241.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
