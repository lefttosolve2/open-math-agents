import OMAStatements.S_mo_271427
open OMA.S_mo_271427
-- Both mutation branches at once: k lies outside the other index set, split the ifs, then simp_all and ring.
theorem OMA.solution : type_of% @OMA.S_mo_271427.main := by
 intro _ _ _ _ _ _ _ hf _ _ _ _ _ _ _ _ _ _ _ _ _
 refine ⟨fun _ _ => add_div .., ?_, ?_⟩ <;>
 intro _ _ h <;>
 have := mt (hf ·) h <;>
 constructor <;> intros <;>
 simp only [mutate, xm] <;>
 split_ifs with h1 <;>
 (try cases h1) <;>
 simp_all [Supported] <;>
 ring
