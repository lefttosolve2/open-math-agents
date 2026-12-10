import OMAStatements.S_mo_163563
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  have hs : ∀ f : G → K, OMA.S_mo_163563.Vanishes f → Summable f := fun f hf =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact (hs f hf).hasSum
  · intro f h hf hh
    exact ((hs f hf).hasSum.add (hs h hh).hasSum).tsum_eq
  · intro a f _
    exact tsum_mul_left
  · intro g f _
    exact (Equiv.mulLeft g).tsum_eq f
  · intro g
    unfold OMA.S_mo_163563.counting
    convert tsum_ite_eq g (fun _ => (1 : K))
  · intro f r _ hr
    haveI : Nonempty G := ⟨1⟩
    exact IsUltrametricDist.norm_tsum_le_of_forall_le hr
  · constructor
    · intro hfin
      refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      unfold OMA.S_mo_163563.Vanishes
      rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
    · rintro ⟨w, hw, ⟨x, hx⟩, hinv⟩
      by_contra hfin
      haveI : Infinite G := not_finite_iff_infinite.mp hfin
      have hc : ∀ y, w y = w 1 := by
        intro y
        have := hinv y 1
        rwa [mul_one] at this
      have hconst : w = fun _ => w 1 := funext hc
      unfold OMA.S_mo_163563.Vanishes at hw
      rw [hconst] at hw
      have h0 : w 1 = 0 := tendsto_nhds_unique tendsto_const_nhds hw
      exact hx (by rw [hc x, h0])
