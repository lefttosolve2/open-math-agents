import OMAStatements.S_mo_163563
import Mathlib

/-! Counting integration on a group with values in a complete ultrametric field.
Vanishing at infinity gives summability (nonarchimedean criterion); linearity, invariance and
the delta function follow from tsum lemmas; the norm bound is the ultrametric tsum bound; an
invariant function is constant, and a nonzero constant vanishes at infinity iff G is finite. -/

namespace OMA.Helpers

open Filter

theorem haar163563_summable {G K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (f : G → K) (hf : Tendsto f cofinite (nhds 0)) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf

end OMA.Helpers

open Filter OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact (haar163563_summable f hf).hasSum
  · intro f h hf hh
    exact (haar163563_summable f hf).tsum_add (haar163563_summable h hh)
  · intro a f hf
    exact (haar163563_summable f hf).tsum_mul_left a
  · intro g f _
    exact (Equiv.mulLeft g).tsum_eq f
  · intro g
    unfold OMA.S_mo_163563.counting
    simpa using tsum_ite_eq g (fun _ => (1 : K))
  · intro f r _ hb
    haveI : Nonempty G := ⟨1⟩
    exact IsUltrametricDist.norm_tsum_le_of_forall_le hb
  · constructor
    · intro hfin
      haveI := Fintype.ofFinite G
      refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      unfold OMA.S_mo_163563.Vanishes
      rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
    · rintro ⟨w, hw, ⟨x0, hx0⟩, hinv⟩
      have hconst : ∀ x, w x = w 1 := by
        intro x; simpa using hinv x 1
      by_contra hinf
      haveI : Infinite G := not_finite_iff_infinite.mp hinf
      have h1 : w 1 ≠ 0 := by rw [← hconst x0]; exact hx0
      have ht : Tendsto (fun _ : G => w 1) cofinite (nhds 0) := by
        have : w = fun _ => w 1 := funext hconst
        unfold OMA.S_mo_163563.Vanishes at hw
        rwa [this] at hw
      have := tendsto_nhds_unique ht tendsto_const_nhds
      exact h1 this.symm
