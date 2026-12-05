import OMAStatements.S_mo_370315
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ hO hT hI
  refine ⟨fun f => ∑' i, f i, fun i g => ∑' j, g j, fun h => ∑' p, h p,
    fun f => (hO f).hasSum, fun i g => (hI i g).hasSum, fun h => (hT h).hasSum, fun h => ?_⟩
  exact Summable.tsum_sigma' (fun i => hI i _) (hT h)
