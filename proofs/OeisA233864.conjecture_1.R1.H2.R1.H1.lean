import OMAReductions.R_OeisA233864_conjecture_1_R1_H2_R1
import Mathlib


/-! Each `n ≤ 1300` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨110, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨109, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨180, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨179, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨110, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨109, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨132, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨131, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨140, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨139, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨128, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨127, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨110, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨109, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨140, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨139, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨180, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨179, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨150, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨149, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨168, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨167, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨228, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨227, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨294, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨293, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨164, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨163, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨108, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨107, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨240, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨239, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨264, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨263, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨240, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨239, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨108, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨107, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨152, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨151, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨264, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨263, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨212, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨211, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨180, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨179, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨152, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨151, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨182, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨181, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨132, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨131, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨152, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨151, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨182, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨181, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨132, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨131, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨128, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨127, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨138, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨137, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨150, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨149, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨138, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨137, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨168, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨167, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨110, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨109, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨132, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨131, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨164, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨163, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨140, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨139, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨192, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨191, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨174, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨173, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨150, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨149, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨180, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨179, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨128, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨127, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨128, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨127, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨194, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨193, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨108, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨107, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨68, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨67, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨360, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨359, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨73, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨108, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨107, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨150, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨149, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨284, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨283, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨44, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨43, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨234, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨233, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨152, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨151, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨98, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨97, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨104, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨103, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨102, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨101, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨200, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨199, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨174, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨173, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨84, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨83, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨62, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨61, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨60, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨59, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨150, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨149, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨72, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨71, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨168, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨167, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨90, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨89, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨270, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨269, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨24, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨23, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨114, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨113, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨110, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨109, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨108, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨107, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨80, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨79, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨29, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨31, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨42, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨41, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨54, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨53, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨37, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨180, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨179, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
  · show 0 < OeisA233864.a _
    unfold OeisA233864.a
    dsimp only
    rw [if_neg (by norm_num)]
    refine Finset.card_pos.mpr ⟨48, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨47, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num⟩⟩
    decide +kernel
