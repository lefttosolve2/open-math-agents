import OMAStatements.S_antichain_shadow_bounded_vc_dimension
import Mathlib

open OMA.S_antichain_shadow_bounded_vc_dimension in
/-- The formalized equality case forces Q = [n], but the 2-subsets of {0,1,2} inside [4]
(d = 1, r = 2) satisfy every hypothesis and attain |A| = |shadow| without being a full layer of [4]. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_antichain_shadow_bounded_vc_dimension.main) := by
  intro h
  have key := h 4 1 le_rfl ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4)))
    (by decide) (by decide) (by unfold Shattered; decide) (by decide)
  obtain ⟨_, heq⟩ := key
  obtain ⟨r, hr, h1, h2⟩ := heq (by unfold shadow; decide)
  have hr3 : r = 3 := by omega
  subst hr3
  revert hr
  decide
