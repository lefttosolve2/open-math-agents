import OMAStatements.S_mo_413049
import Mathlib

/-!
Let `h = ‖f‖ - ‖g‖`, continuous on `G ⊇ closure D`, and `m` the infimum of `h` on the frontier.
The localization is a closed sublevel set of `h` inside the compact `closure D`, hence compact.
On the frontier `h > 0` and `h ≥ m`, so `h > m / 2` there: the localization avoids the frontier,
hence lies in `D`. A zero of `f + g` has `h = 0 ≤ m / 2` since `m ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g _ _ hK hDG hf hg hfr
  set h : ℂ → ℝ := OMA.S_mo_413049.modulusGap f g with hh
  set m : ℝ := sInf (h '' frontier D) with hm
  have hcont : ContinuousOn h (closure D) := by
    have hc : ContinuousOn (fun z => ‖f z‖ - ‖g z‖) G :=
      (hf.continuousOn.norm).sub hg.continuousOn.norm
    exact hc.mono hDG
  have hpos : ∀ z ∈ frontier D, 0 < h z := fun z hz => sub_pos.mpr (hfr z hz)
  have hbdd : BddBelow (h '' frontier D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hpos w hw).le
  have hm0 : 0 ≤ m := Real.sInf_nonneg (by
    rintro _ ⟨w, hw, rfl⟩
    exact (hpos w hw).le)
  have hfront : ∀ z ∈ frontier D, m / 2 < h z := by
    intro z hz
    have h1 : m ≤ h z := csInf_le hbdd ⟨z, hz, rfl⟩
    have h2 := hpos z hz
    rcases le_or_gt m 0 with h3 | h3
    · linarith
    · linarith
  refine ⟨?_, ?_, ?_⟩
  · have hcl : IsClosed (OMA.S_mo_413049.localization D f g) :=
      hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    exact hK.of_isClosed_subset hcl (fun z hz => hz.1)
  · intro z hz
    have hz1 : z ∈ closure D := hz.1
    have hz2 : h z ≤ m / 2 := hz.2
    rw [closure_eq_self_union_frontier] at hz1
    rcases hz1 with hz1 | hz1
    · exact hz1
    · exact absurd hz2 (not_le.mpr (hfront z hz1))
  · intro z hz hzero
    refine ⟨subset_closure hz, ?_⟩
    have hgz : g z = -f z := eq_neg_of_add_eq_zero_right hzero
    have h0 : h z = 0 := by
      rw [hh]
      unfold OMA.S_mo_413049.modulusGap
      rw [hgz, norm_neg, sub_self]
    change h z ≤ m / 2
    rw [h0]
    linarith
