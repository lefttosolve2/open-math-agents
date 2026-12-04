import OMAStatements.S_mo_344912
import Mathlib

open Set Function Topology

/-!
The map `a : Y → X` is a homeomorphism, so the group structure of `X` is carried over to `Y`.

* Every fibre of `a` is discrete: a point `f e` of it is alone in the open set `f '' ψ.source`, where `ψ` is a
  chart of the covering map `u` at `e` (there `a (f v) = u v` and `u` is injective on `ψ.source`). Being
  connected, the fibre is a single point: `a` is injective.
* `a` is open: `a '' O = u '' (f ⁻¹' O)` because `f` is onto, and `u` is an open map.

The hypotheses on the fundamental group, on compactness and on the group structure of `E` are not used.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344912.main := by
  intro X E Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ u f a hu hf hfs has huaf hc
  have hl := hu.isLocalHomeomorph
  have hi : Injective a := fun y z hyz => by
    have := Subtype.preconnectedSpace (hc (a y)).isPreconnected
    have : DiscreteTopology (a ⁻¹' {a y}) := discreteTopology_subtype_iff'.2 fun w hw => by
      obtain ⟨e, rfl⟩ := hfs w
      obtain ⟨ψ, he, hψ⟩ := hl e
      refine ⟨_, hf.isOpenMap _ ψ.open_source, Subset.antisymm ?_ fun t ht => ht ▸ ⟨⟨e, he, rfl⟩, hw⟩⟩
      rintro _ ⟨⟨v, hv, rfl⟩, ht⟩
      rw [ψ.injOn hv he (by rw [← hψ, huaf]; exact ht.trans hw.symm)]
      rfl
    exact congrArg Subtype.val (@Subsingleton.elim (a ⁻¹' {a y}) PreconnectedSpace.trivial_of_discrete
      ⟨y, rfl⟩ ⟨z, hyz.symm⟩)
  let e := Equiv.ofBijective a ⟨hi, has⟩
  let h := e.toHomeomorphOfContinuousOpen a.continuous fun O hO => by
    rw [← image_preimage_eq O hfs, ← image_comp]
    exact huaf ▸ hl.isOpenMap _ (hO.preimage hf.continuous)
  refine ⟨e.group, ?_, fun y z => e.apply_symm_apply _⟩
  let _ := e.group
  exact { continuous_mul := h.symm.continuous.comp
            ((h.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)),
          continuous_inv := h.symm.continuous.comp h.continuous.inv }
