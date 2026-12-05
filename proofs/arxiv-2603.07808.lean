import OMAStatements.S_arxiv_2603_07808
import Mathlib

open OMA.S_arxiv_2603_07808

namespace OMA.P_arxiv_2603_07808

/-! Every claim is a finite computation over the 48 explicit rational points; each conjunct is
checked by the kernel with `decide +kernel` (regularity after unfolding it to a statement about the
degrees of all 48 vertices). -/

end OMA.P_arxiv_2603_07808

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (unfold SimpleGraph.IsRegularOfDegree; decide +kernel)
    | decide +kernel
