import OMAStatements.S_arxiv_2010_01906
import Mathlib

/-!
For B acting as (D', T) through e, the centralizer of B lies in the Levi summand iff T is
injective, i.e. (W finite-dimensional) T is a unit. The middle equivalence: adding or
removing a commuting nilpotent N preserves being a unit.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hc hn
  have key : ∀ (B : L) (D' : Module.End K M) (T : Module.End K W),
      (∀ x : L, e ⁅B, x⁆ = (D' (e x).1, T (e x).2)) →
      (OMA.S_arxiv_2010_01906.centralizerInLevi e B ↔ IsUnit T) := by
    intro B D' T hB
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    constructor
    · intro hcen w hw
      have h1 : e ⁅B, e.symm (0, w)⁆ = 0 := by
        rw [hB, LinearEquiv.apply_symm_apply]
        simp [hw]
      have h2 := hcen (e.symm (0, w)) ((LinearEquiv.map_eq_zero_iff e).mp h1)
      rwa [LinearEquiv.apply_symm_apply] at h2
    · intro hT x hx
      apply hT
      have h2 := congrArg Prod.snd (hB x)
      rw [hx, map_zero] at h2
      exact h2.symm
  refine ⟨key A D (S + N) hA, ?_, (key Ass Dss S hAss).symm⟩
  constructor
  · intro hu
    have h := hn.neg.isUnit_add_left_of_commute hu (hc.neg_left.add_right (Commute.refl N).neg_left)
    rwa [add_neg_cancel_right] at h
  · intro hu
    exact hn.isUnit_add_left_of_commute hu hc
