import OMAStatements.S_mse_145639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_145639.main := by
  intro f hf hb
  rcases hf.strictMono_of_inj hb.1 with hm | hm
  · let e := hm.orderIsoOfSurjective f hb.2
    exact ⟨e.symm, e.symm.continuous, fun x => e.symm_apply_apply x, fun y => e.apply_symm_apply y⟩
  · have hm' : StrictMono (fun x => -f x) := fun a b h => neg_lt_neg (hm h)
    have hs' : Function.Surjective (fun x => -f x) := fun y => by
      obtain ⟨x, hx⟩ := hb.2 (-y)
      exact ⟨x, by simp [hx]⟩
    let e := hm'.orderIsoOfSurjective _ hs'
    refine ⟨fun y => e.symm (-y), e.symm.continuous.comp continuous_neg, fun x => ?_, fun y => ?_⟩
    · exact e.symm_apply_apply x
    · have h1 := e.apply_symm_apply (-y)
      have h2 : -f (e.symm (-y)) = -y := h1
      linarith
