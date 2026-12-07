import OMAStatements.S_mo_350195
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_350195.main :=
  ⟨3 / 2, by norm_num, by norm_num, fun X _ _ _ s => ⟨fun ⟨_, h⟩ =>
    ⟨fun _ => s, subset_iUnion (fun _ : ℕ => s) 0, fun _ => (hausdorffMeasure_of_dimH_lt h).trans_lt ENNReal.zero_lt_top⟩,
    fun ⟨h, _⟩ ⟨t, ht, hf⟩ => ((dimH_mono ht).trans (by
      rw [dimH_iUnion]; exact iSup_le fun n => dimH_le_of_hausdorffMeasure_ne_top (hf n).ne)).not_gt h⟩⟩
