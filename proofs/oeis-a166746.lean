import OMAStatements.S_oeis_a166746
import Mathlib

namespace OMA.A166746proof
open OMA.S_oeis_a166746

theorem thm : type_of% @OMA.S_oeis_a166746.main := by
  refine ⟨1, one_pos, 0, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 13] with n hn
  have h : a n = 0 := by
    unfold a
    apply List.getD_eq_default
    simp
    omega
  simp [h]

end OMA.A166746proof

theorem OMA.solution : type_of% @OMA.S_oeis_a166746.main := OMA.A166746proof.thm
