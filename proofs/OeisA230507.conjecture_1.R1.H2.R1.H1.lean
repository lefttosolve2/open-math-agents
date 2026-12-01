import OMAReductions.R_OeisA230507_conjecture_1_R1_H2_R1
import Mathlib


/-! Each `n ≤ 1200` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨380, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨384, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨440, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨380, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨380, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨380, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨380, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨384, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨455, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨506, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨186, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨375, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨384, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨384, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨506, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨506, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨515, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨515, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨204, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨165, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨384, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨485, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨299, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨330, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨321, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨86, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨545, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨96, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨551, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨120, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨231, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨354, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨140, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨386, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨111, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨596, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨249, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨221, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨260, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA230507.a _
    unfold OeisA230507.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨134, by norm_num, ?_⟩
    norm_num
