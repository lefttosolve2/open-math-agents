import OMAStatements.S_mo_288993
import Mathlib

/-!
Unfolding the definition, `(s, t)` is enumerated exactly when `s` is a nonempty clique and `t` is
a nonempty clique contained in the set of vertices `w` that differ from and are not adjacent to
every vertex of `s`. That containment says that `s` and `t` are disjoint with no edge between
them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold OMA.S_mo_288993.enumerate
  constructor
  · intro h
    obtain ⟨s', hs', h2⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨-, hs1, hs2⟩ := Finset.mem_filter.mp hs'
    obtain ⟨ht0, ht1, ht2⟩ := Finset.mem_filter.mp ht'
    have hsub := Finset.mem_powerset.mp ht0
    refine ⟨hs1, ht1, hs2, ht2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvt
      exact ((Finset.mem_filter.mp (hsub hvt)).2 v hv).1 rfl
    · intro v hv w hw
      exact ((Finset.mem_filter.mp (hsub hw)).2 v hv).2
  · rintro ⟨hs1, ht1, hs2, ht2, hd, hadj⟩
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ s), hs1, hs2⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ?_, ht1, ht2⟩, rfl⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun v hv => ⟨?_, hadj v hv w hw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp hd hv hw
