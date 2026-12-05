import OMAStatements.S_mo_234844
import Mathlib

open MeasureTheory Set OMA.S_mo_234844

theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hm₁ hm₂ hd hoU hoV hc h₁ h₂ A J₁ J₂ J S W hA hi hb
  let m := sInf (J '' A)
  have hsplit (u) (hu : u ∈ A) : J u = J₁ u + J₂ u := by
    exact setIntegral_union hd hm₂ ((hi u hu).mono_set subset_union_left)
      ((hi u hu).mono_set subset_union_right)
  have hself (u) (hu : u ∈ A) : u ∈ S u := ⟨hu, fun _ _ => rfl⟩
  have hglue (u) (hu : u ∈ A) (v) (hv : v ∈ S u) :
      ∃ w ∈ A, J w = J₁ u + J₂ v := by
    let w := U.piecewise u v
    have hwu : EqOn w u U := fun _ hx => piecewise_eq_of_mem U u v hx
    have hwv : EqOn w v V := by
      intro x hx
      by_cases h : x ∈ U
      · exact (hwu h).trans (hv.2 ⟨h, hx⟩).symm
      · exact piecewise_eq_of_notMem U u v h
    have hw : w ∈ A := by
      constructor
      · rw [contDiff_iff_contDiffAt]
        intro x
        have hx : x ∈ U ∪ V := by rw [hc]; trivial
        rcases hx with hx | hx
        · exact hu.1.contDiffAt.congr_of_eventuallyEq (hwu.eventuallyEq_of_mem (hoU.mem_nhds hx))
        · exact hv.1.1.contDiffAt.congr_of_eventuallyEq (hwv.eventuallyEq_of_mem (hoV.mem_nhds hx))
      · intro x hx
        by_cases h : x ∈ U
        · exact (hwu h).trans (hu.2 hx)
        · exact (piecewise_eq_of_notMem U u v h).trans (hv.1.2 hx)
    have hcongr (D O : Set (Space n)) (f : Space n → ℝ) (hm : MeasurableSet D)
        (hD : D ⊆ O) (ho : IsOpen O) (he : EqOn w f O) : energy L D w = energy L D f := by
      apply setIntegral_congr_fun hm
      intro x hx
      change L x (w x) (fderiv ℝ w x) = L x (f x) (fderiv ℝ f x)
      rw [he (hD hx), (he.eventuallyEq_of_mem (ho.mem_nhds (hD hx))).fderiv_eq]
    refine ⟨w, hw, ?_⟩
    rw [hsplit w hw, show J₁ w = J₁ u from hcongr D₁ U u hm₁ h₁ hoU hwu,
      show J₂ w = J₂ v from hcongr D₂ V v hm₂ h₂ hoV hwv]
  have hlow (u) (hu : u ∈ A) (v) (hv : v ∈ S u) : m ≤ J₁ u + J₂ v := by
    obtain ⟨w, hw, he⟩ := hglue u hu v hv
    rw [← he]
    exact csInf_le hb ⟨w, hw, rfl⟩
  have hbound (u) (hu : u ∈ A) : BddBelow (J₂ '' S u) := by
    refine ⟨m - J₁ u, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    change m - J₁ u ≤ J₂ v
    linarith [hlow u hu v hv]
  have hval (u) (hu : u ∈ A) : m ≤ J₁ u + W u := by
    have hh : m - J₁ u ≤ W u := by
      apply le_csInf (show (J₂ '' S u).Nonempty from ⟨J₂ u, ⟨u, hself u hu, rfl⟩⟩)
      rintro _ ⟨v, hv, rfl⟩
      linarith [hlow u hu v hv]
    linarith
  have hb' : BddBelow ((fun u => J₁ u + W u) '' A) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hval u hu
  have hupper (u) (hu : u ∈ A) : W u ≤ J₂ u :=
    csInf_le (hbound u hu) ⟨u, hself u hu, rfl⟩
  constructor
  · apply le_antisymm
    · apply le_csInf (hA.image _)
      rintro _ ⟨u, hu, rfl⟩
      exact hval u hu
    · apply le_csInf (hA.image _)
      rintro _ ⟨u, hu, rfl⟩
      calc
        _ ≤ J₁ u + W u := csInf_le hb' ⟨u, hu, rfl⟩
        _ ≤ J₁ u + J₂ u := by linarith [hupper u hu]
        _ = J u := (hsplit u hu).symm
  · intro u hu hmin
    apply le_antisymm _ (hupper u hu)
    apply le_csInf (show (J₂ '' S u).Nonempty from ⟨J₂ u, ⟨u, hself u hu, rfl⟩⟩)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := hglue u hu v hv
    have h := hmin w hw
    rw [hsplit u hu, he] at h
    linarith
