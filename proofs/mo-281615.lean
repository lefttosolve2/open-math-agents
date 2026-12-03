import OMAStatements.S_mo_281615
import Mathlib

-- Credit: @Oceanswave

/-!
# Endpoint Evaluation on Paths into `V × Z` Is an Open Map

Because the unit interval `I` is connected and `Z` is totally disconnected, every path
`p : C(I, V × Z)` has constant second coordinate. Through each `p`, affine interpolation in
the real normed space `V` yields a continuous global section `s` of the endpoint map onto
its range with `s (e p) = p`, proving directly that endpoint evaluation is an open map onto
its image.
-/

open scoped unitInterval Topology

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  let e : C(I, V × Z) → Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) :=
    fun p => ⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩
  have hsnd : ∀ (q : C(I, V × Z)) (t : I), (q t).2 = (q 0).2 := fun q t => by
    have hpre : IsPreconnected ((fun u : I => (q u).2) '' Set.univ) :=
      isPreconnected_univ.image _ (continuous_snd.comp q.continuous).continuousOn
    exact hpre.subsingleton ⟨t, Set.mem_univ t, rfl⟩ ⟨0, Set.mem_univ 0, rfl⟩
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hpU, rfl⟩
  let s : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) → C(I, V × Z) := fun y =>
    ⟨fun t =>
      ((p t).1 + (1 - (t : ℝ)) • (y.1.1.1 - (p 0).1) + (t : ℝ) • (y.1.2.1 - (p 1).1), y.1.1.2),
      (((continuous_fst.comp p.continuous).add
        ((continuous_const.sub continuous_subtype_val).smul continuous_const)).add
        (continuous_subtype_val.smul continuous_const)).prodMk continuous_const⟩
  have hs_cont : Continuous s := ContinuousMap.continuous_of_continuous_uncurry s (by
    have h1 : Continuous (fun z : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
        (p z.2).1) :=
      (continuous_fst.comp p.continuous).comp continuous_snd
    have ht : Continuous (fun z : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
        (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hv0 : Continuous (fun z : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
        z.1.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    have hv1 : Continuous (fun z : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
        z.1.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hz0 : Continuous (fun z : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
        z.1.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    exact ((h1.add ((continuous_const.sub ht).smul (hv0.sub continuous_const))).add
      (ht.smul (hv1.sub continuous_const))).prodMk hz0)
  have hsp : s (e p) = p := by
    apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · change (p t).1 + (1 - (t : ℝ)) • ((p 0).1 - (p 0).1) + (t : ℝ) • ((p 1).1 - (p 1).1) = (p t).1
      simp only [sub_self, smul_zero, add_zero]
    · exact (hsnd p t).symm
  have hes : ∀ y', e (s y') = y' := fun y' => by
    rcases y' with ⟨_, q, rfl⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Prod.ext
    · change (p 0).1 + (1 - (0 : ℝ)) • ((q 0).1 - (p 0).1) + (0 : ℝ) • ((q 1).1 - (p 1).1) = (q 0).1
      simp only [sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
    · rfl
    · change (p 1).1 + (1 - (1 : ℝ)) • ((q 0).1 - (p 0).1) + (1 : ℝ) • ((q 1).1 - (p 1).1) = (q 1).1
      simp only [sub_self, zero_smul, add_zero, one_smul, add_sub_cancel]
    · exact (hsnd q 1).symm
  refine Filter.mem_of_superset ((hU.preimage hs_cont).mem_nhds ?_) ?_
  · rw [Set.mem_preimage, hsp]
    exact hpU
  · intro y' hy'
    exact ⟨s y', hy', hes y'⟩
