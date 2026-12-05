import OMAStatements.S_mo_310304
import Mathlib

/-!
Both parts are in Mathlib: `LipschitzWith.comp_memLp` gives that composition with a Lipschitz
function vanishing at zero preserves `MemLp`, and `LipschitzWith.lipschitzWith_compLp` gives
that the induced map on `Lp` is Lipschitz with the same constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω _ μ K f hf h0
  exact ⟨fun _ hu => hf.comp_memLp h0 hu, hf.lipschitzWith_compLp h0⟩
