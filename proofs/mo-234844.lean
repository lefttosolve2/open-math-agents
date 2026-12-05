import OMAStatements.S_mo_234844
import Mathlib

section
open MeasureTheory Set Topology

theorem OMA.aux234844 {n : ℕ}
    (L : OMA.S_mo_234844.Space n → ℝ → (OMA.S_mo_234844.Space n →L[ℝ] ℝ) → ℝ)
    (D₁ D₂ U V B : Set (OMA.S_mo_234844.Space n)) (g : OMA.S_mo_234844.Space n → ℝ)
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hdisj : Disjoint D₁ D₂)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (h1 : D₁ ⊆ U) (h2 : D₂ ⊆ V)
    (hint : ∀ u : OMA.S_mo_234844.Space n → ℝ, ContDiff ℝ 1 u → EqOn u g B →
      IntegrableOn (fun x => L x (u x) (fderiv ℝ u x)) (D₁ ∪ D₂))
    (u v : OMA.S_mo_234844.Space n → ℝ) (hu : ContDiff ℝ 1 u) (hug : EqOn u g B)
    (hv : ContDiff ℝ 1 v) (hvg : EqOn v g B) (hvu : EqOn v u (U ∩ V)) :
    ∃ w : OMA.S_mo_234844.Space n → ℝ, ContDiff ℝ 1 w ∧ EqOn w g B ∧
      OMA.S_mo_234844.energy L (D₁ ∪ D₂) w =
        OMA.S_mo_234844.energy L D₁ u + OMA.S_mo_234844.energy L D₂ v := by
  classical
  let w : OMA.S_mo_234844.Space n → ℝ := fun x => if x ∈ U then u x else v x
  have hwU : ∀ x ∈ U, w =ᶠ[𝓝 x] u := by
    intro x hx
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [w, hy, if_true]
  have hwV : ∀ x ∈ V, w =ᶠ[𝓝 x] v := by
    intro x hx
    filter_upwards [hV.mem_nhds hx] with y hy
    by_cases hyU : y ∈ U
    · simp only [w, hyU, if_true]
      exact (hvu ⟨hyU, hy⟩).symm
    · simp only [w, hyU, if_false]
  have hwc : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hx : x ∈ U ∪ V := by rw [hUV]; trivial
    rcases hx with hx | hx
    · exact hu.contDiffAt.congr_of_eventuallyEq (hwU x hx)
    · exact hv.contDiffAt.congr_of_eventuallyEq (hwV x hx)
  have hwg : EqOn w g B := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp only [w, hxU, if_true]; exact hug hx
    · simp only [w, hxU, if_false]; exact hvg hx
  refine ⟨w, hwc, hwg, ?_⟩
  have hi := hint w hwc hwg
  unfold OMA.S_mo_234844.energy
  rw [setIntegral_union hdisj hD₂ hi.left_of_union hi.right_of_union]
  congr 1
  · apply setIntegral_congr_fun hD₁
    intro x hx
    have h := hwU x (h1 hx)
    simp only [h.fderiv_eq, h.eq_of_nhds]
  · apply setIntegral_congr_fun hD₂
    intro x hx
    have h := hwV x (h2 hx)
    simp only [h.fderiv_eq, h.eq_of_nhds]

end

theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  intro n L D₁ D₂ U V B g hD₁ hD₂ hdisj hU hV hUV h1 h2 A J₁ J₂ J S W hA hint hbdd
  have hsplit : ∀ u ∈ A, J u = J₁ u + J₂ u := by
    intro u hu
    have hi := hint u hu
    exact MeasureTheory.setIntegral_union hdisj hD₂ hi.left_of_union hi.right_of_union
  have hglue : ∀ u ∈ A, ∀ v ∈ S u,
      sInf (J '' A) ≤ J₁ u + J₂ v ∧ ∃ w ∈ A, J w = J₁ u + J₂ v := by
    intro u hu v hv
    obtain ⟨w, hwc, hwg, hw⟩ := OMA.aux234844 L D₁ D₂ U V B g hD₁ hD₂ hdisj hU hV hUV h1 h2
      (fun u h1 h2 => hint u ⟨h1, h2⟩) u v hu.1 hu.2 hv.1.1 hv.1.2 hv.2
    have hw' : J w = J₁ u + J₂ v := hw
    have hwA : w ∈ A := ⟨hwc, hwg⟩
    refine ⟨?_, w, hwA, hw'⟩
    have : sInf (J '' A) ≤ J w := csInf_le hbdd ⟨w, hwA, rfl⟩
    linarith
  have hSu : ∀ u ∈ A, u ∈ S u := fun u hu => ⟨hu, fun x _ => rfl⟩
  have hWlow : ∀ u ∈ A, sInf (J '' A) - J₁ u ≤ W u := by
    intro u hu
    show sInf (J '' A) - J₁ u ≤ sInf (J₂ '' S u)
    refine le_csInf (Set.Nonempty.image _ ⟨u, hSu u hu⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [(hglue u hu v hv).1]
  have hbd2 : ∀ u ∈ A, BddBelow (J₂ '' S u) := by
    intro u hu
    refine ⟨sInf (J '' A) - J₁ u, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    linarith [(hglue u hu v hv).1]
  have hWup : ∀ u ∈ A, W u ≤ J₂ u := fun u hu => csInf_le (hbd2 u hu) ⟨u, hSu u hu, rfl⟩
  have hlow : ∀ u ∈ A, sInf (J '' A) ≤ J₁ u + W u := by
    intro u hu
    linarith [hWlow u hu]
  obtain ⟨u₀, hu₀⟩ := hA
  constructor
  · apply le_antisymm
    · refine le_csInf (Set.Nonempty.image _ ⟨u₀, hu₀⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hlow u hu
    · refine le_csInf (Set.Nonempty.image _ ⟨u₀, hu₀⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hb : BddBelow ((fun u => J₁ u + W u) '' A) := by
        refine ⟨sInf (J '' A), ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        exact hlow u hu
      have h3 : sInf ((fun u => J₁ u + W u) '' A) ≤ J₁ u + W u := csInf_le hb ⟨u, hu, rfl⟩
      have h4 := hWup u hu
      have h5 := hsplit u hu
      linarith
  · intro u hu hmin
    apply le_antisymm
    · show J₂ u ≤ sInf (J₂ '' S u)
      refine le_csInf (Set.Nonempty.image _ ⟨u, hSu u hu⟩) ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, w, hw, hwJ⟩ := hglue u hu v hv
      have h4 := hmin w hw
      have h5 := hsplit u hu
      linarith
    · exact hWup u hu
