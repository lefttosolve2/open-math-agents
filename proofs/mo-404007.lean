import OMAStatements.S_mo_404007
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
 classical
 intro B _ _ V _ _ _ G _ _ r ext probe
 have lower (t : B) : ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
  let P := {e : ∀ u, V u →ₗ[ℂ] ℂ // ∀ g, ContinuousAt (fun u => e u (r u g)) t}
  have finiteTest (I : Submodule ℂ (V t)) : ∃ s : Finset P, ∀ v ∈ I, (∀ e ∈ s, e.val t v = 0) → v = 0 := by
   induction I using IsArtinian.induction with
   | hgt I ih =>
    by_cases h : ∃ v ∈ I, v ≠ 0
    · obtain ⟨v, hv, hn⟩ := h
      obtain ⟨e, he, hc⟩ := probe t v hn
      have lt : I ⊓ (e t).ker < I := by
       apply lt_of_le_of_ne inf_le_left
       intro eq
       exact he ((show v ∈ I ⊓ (e t).ker from eq.symm ▸ hv).2)
      obtain ⟨s, hs⟩ := ih _ lt
      let p : P := ⟨e, hc⟩
      refine ⟨insert p s, fun w hw hzero => hs w ⟨hw, hzero p (Finset.mem_insert_self ..)⟩ ?_⟩
      exact fun q hq => hzero q (Finset.mem_insert_of_mem hq)
    · exact ⟨∅, fun w hw _ => by_contra fun hn => h ⟨w,hw,hn⟩⟩
  obtain ⟨s, hs⟩ := finiteTest ⊤
  let E (u : B) : V u →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun e => e.val.val u
  have ker : (E t).ker = ⊥ := by
   apply le_antisymm _ bot_le
   intro v hv
   exact hs v trivial fun e he => congrFun (show E t v = 0 from hv) (⟨e,he⟩ : s)
  let b := Module.finBasis ℂ (V t)
  choose g hg using fun i => ext t (b i)
  let f := fun u i => E u (r u (g i))
  have li : LinearIndependent ℂ (f t) := by
   simpa [f, hg, Function.comp_def] using b.linearIndependent.map' (E t) ker
  have cont : ContinuousAt f t := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun e => e.val.property (g i)
  filter_upwards [cont.tendsto.eventually li.eventually] with u hu
  have hu' : LinearIndependent ℂ (fun i => r u (g i)) := LinearIndependent.of_comp (E u) hu
  simpa using hu'.fintype_card_le_finrank
 refine ⟨lower, ?_⟩
 intro upper
 have lc : IsLocallyConstant (fun t => Module.finrank ℂ (V t)) := by
  apply ((IsLocallyConstant.tfae _).out 0 1).mpr
  intro t
  filter_upwards [lower t, upper t] with u h k using le_antisymm k h
 exact lc.apply_eq_of_preconnectedSpace
