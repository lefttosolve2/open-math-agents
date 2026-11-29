import OMAStatements.S_mo_163563
import Mathlib

/-!
# mo-163563: nonarchimedean counting integration on a discrete group

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/163563

Proof. Over a complete ultrametric normed field a family is summable as soon as it tends to
zero along the cofinite filter, which gives the `HasSum` claim, additivity and homogeneity.
Left translation is a bijection of `G`, so it preserves the sum; an indicator of a point sums
to `1`; and the ultrametric inequality bounds the norm of the sum by any bound on the terms
(`G` is nonempty). Finally, a left-invariant `w` is constant (`w x = w (x * 1) = w 1`). If `G`
is finite, `w = 1` vanishes at infinity because the cofinite filter is `⊥`. If `G` is infinite,
the cofinite filter is nontrivial, so a constant tending to `0` is `0`, contradicting `w ≠ 0`.
-/

open Filter Topology

namespace OMA.P163563

lemma summable_of_vanishes {G K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (f : G → K) (hf : Tendsto f cofinite (𝓝 0)) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf

lemma finite_iff {G K : Type*} [Group G] [NormedField K] :
    Finite G ↔ ∃ w : G → K, Tendsto w cofinite (𝓝 0) ∧ (∃ x, w x ≠ 0) ∧
      ∀ g x, w (g * x) = w x := by
  constructor
  · intro h
    refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
    rw [Filter.cofinite_eq_bot]
    exact tendsto_bot
  · rintro ⟨w, hw, ⟨x, hx⟩, hinv⟩
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    have hconst : w = fun _ => w 1 := by
      funext y
      have := hinv y 1
      rwa [mul_one] at this
    rw [hconst] at hw
    have h0 : w 1 = 0 := tendsto_const_nhds_iff.mp hw
    apply hx
    rw [hconst]
    exact h0

end OMA.P163563

theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact (OMA.P163563.summable_of_vanishes f hf).hasSum
  · intro f h hf hh
    exact (OMA.P163563.summable_of_vanishes f hf).tsum_add
      (OMA.P163563.summable_of_vanishes h hh)
  · intro a f _
    exact tsum_mul_left
  · intro g f _
    exact (Equiv.mulLeft g).tsum_eq f
  · intro g
    show (∑' x, if x = g then (1 : K) else 0) = 1
    simp
  · intro f r _ hr
    exact IsUltrametricDist.norm_tsum_le_of_forall_le hr
  · exact OMA.P163563.finite_iff
