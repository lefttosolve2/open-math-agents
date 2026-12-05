import OMAStatements.S_mo_234844
import Mathlib

/-!
Gluing: for u, v admissible with v = u on U ∩ V, the function equal to u on U and to v off U is
admissible (C¹ since it agrees with u near points of U and with v near points of V) and its
energy is J₁ u + J₂ v. Both claims follow from this by comparing infima.
-/

open Filter Topology Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hD₁ hD₂ hdisj hU hV hUV h1 h2 A J₁ J₂ J S W hA hint hbdd
  have glue : ∀ u ∈ A, ∀ v ∈ A, EqOn v u (U ∩ V) → ∃ w ∈ A, J w = J₁ u + J₂ v := by
    intro u hu v hv huv
    have hwU : ∀ x ∈ U, U.piecewise u v =ᶠ[𝓝 x] u := fun x hx => by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact Set.piecewise_eq_of_mem _ _ _ hy
    have hwV : ∀ x ∈ V, U.piecewise u v =ᶠ[𝓝 x] v := fun x hx => by
      filter_upwards [hV.mem_nhds hx] with y hy
      by_cases hyU : y ∈ U
      · rw [Set.piecewise_eq_of_mem _ _ _ hyU]
        exact (huv ⟨hyU, hy⟩).symm
      · exact Set.piecewise_eq_of_notMem _ _ _ hyU
    have hcover : ∀ x, x ∈ U ∨ x ∈ V := fun x => by
      have : x ∈ U ∪ V := hUV ▸ Set.mem_univ x
      exact this
    have hwA : U.piecewise u v ∈ A := by
      refine ⟨contDiff_iff_contDiffAt.2 fun x => (hcover x).elim
        (fun hx => hu.1.contDiffAt.congr_of_eventuallyEq (hwU x hx))
        (fun hx => hv.1.contDiffAt.congr_of_eventuallyEq (hwV x hx)), ?_⟩
      intro x hx
      by_cases hxU : x ∈ U
      · rw [Set.piecewise_eq_of_mem _ _ _ hxU]
        exact hu.2 hx
      · rw [Set.piecewise_eq_of_notMem _ _ _ hxU]
        exact hv.2 hx
    refine ⟨U.piecewise u v, hwA, ?_⟩
    have hI := hint _ hwA
    show ∫ x in D₁ ∪ D₂, L x (U.piecewise u v x) (fderiv ℝ (U.piecewise u v) x)
      = (∫ x in D₁, L x (u x) (fderiv ℝ u x)) + ∫ x in D₂, L x (v x) (fderiv ℝ v x)
    rw [setIntegral_union hdisj hD₂ (hI.mono_set subset_union_left)
      (hI.mono_set subset_union_right)]
    congr 1
    · refine setIntegral_congr_fun hD₁ fun x hx => ?_
      rw [(hwU x (h1 hx)).eq_of_nhds, (hwU x (h1 hx)).fderiv_eq]
    · refine setIntegral_congr_fun hD₂ fun x hx => ?_
      rw [(hwV x (h2 hx)).eq_of_nhds, (hwV x (h2 hx)).fderiv_eq]
  have hsplit : ∀ u ∈ A, J u = J₁ u + J₂ u := fun u hu =>
    setIntegral_union hdisj hD₂ ((hint u hu).mono_set subset_union_left)
      ((hint u hu).mono_set subset_union_right)
  have hm : ∀ u ∈ A, sInf (J '' A) ≤ J u := fun u hu => csInf_le hbdd (mem_image_of_mem J hu)
  have hSne : ∀ u ∈ A, (J₂ '' S u).Nonempty := fun u hu => ⟨J₂ u, u, ⟨hu, fun _ _ => rfl⟩, rfl⟩
  have hSbdd : ∀ u ∈ A, BddBelow (J₂ '' S u) := fun u hu => ⟨sInf (J '' A) - J₁ u, by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hwA, hw⟩ := glue u hu v hv.1 hv.2
    have := hm w hwA
    linarith⟩
  have hlow : ∀ u ∈ A, sInf (J '' A) ≤ J₁ u + W u := fun u hu => by
    have : sInf (J '' A) - J₁ u ≤ W u := le_csInf (hSne u hu) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hwA, hw⟩ := glue u hu v hv.1 hv.2
      have := hm w hwA
      linarith)
    linarith
  have hup : ∀ u ∈ A, W u ≤ J₂ u := fun u hu => csInf_le (hSbdd u hu) ⟨u, ⟨hu, fun _ _ => rfl⟩, rfl⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · exact le_csInf (hA.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hlow u hu)
  · refine le_csInf (hA.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hK : sInf ((fun u => J₁ u + W u) '' A) ≤ J₁ u + W u :=
      csInf_le ⟨sInf (J '' A), by
        rintro _ ⟨v, hv, rfl⟩
        exact hlow v hv⟩ ⟨u, hu, rfl⟩
    rw [hsplit u hu]
    linarith [hup u hu]
  · intro u hu hmin
    refine le_antisymm (le_csInf (hSne u hu) ?_) (hup u hu)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hwA, hw⟩ := glue u hu v hv.1 hv.2
    have := hmin w hwA
    rw [hsplit u hu, hw] at this
    linarith
