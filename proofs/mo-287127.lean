import OMAStatements.S_mo_287127

open OMA.S_mo_287127

namespace OMA.P_mo_287127

def inv : (ℂ ⊕ OnePoint ℂ) → Prop := Sum.elim (fun z => 1 ≤ ‖z‖) (fun _ => False)

lemma inv_resp : ∀ a b : (ℂ ⊕ OnePoint ℂ), DiskIdentification a b → inv a = inv b := by
  intro a b h
  cases h with
  | identify z hz =>
    apply propext
    constructor
    · intro h1
      exact absurd hz (not_lt.mpr h1)
    · intro h1
      exact h1.elim

end OMA.P_mo_287127

theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  intro hT
  have hne : (Quot.mk DiskIdentification (Sum.inl (1:ℂ)) : GluedLine) ≠
      Quot.mk DiskIdentification (Sum.inr ((1:ℂ) : OnePoint ℂ)) := by
    intro h
    have := congrArg (Quot.lift OMA.P_mo_287127.inv OMA.P_mo_287127.inv_resp) h
    simp only [Quot.lift] at this
    have h1 : OMA.P_mo_287127.inv (Sum.inl (1:ℂ)) := by
      show (1:ℝ) ≤ ‖(1:ℂ)‖
      simp
    rw [this] at h1
    exact h1
  obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := t2_separation hne
  have hA : IsOpen ((fun z : ℂ => (Quot.mk DiskIdentification (Sum.inl z) : GluedLine)) ⁻¹' U) :=
    hU.preimage (continuous_quot_mk.comp continuous_inl)
  have hB : IsOpen ((fun z : ℂ =>
      (Quot.mk DiskIdentification (Sum.inr (z : OnePoint ℂ)) : GluedLine)) ⁻¹' V) :=
    hV.preimage (continuous_quot_mk.comp (continuous_inr.comp OnePoint.continuous_coe))
  have hcl : (1:ℂ) ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]
    simp
  obtain ⟨w, ⟨hwA, hwB⟩, hw⟩ :=
    (mem_closure_iff.mp hcl) _ (hA.inter hB) ⟨h1U, h2V⟩
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have heq : (Quot.mk DiskIdentification (Sum.inl w) : GluedLine) =
      Quot.mk DiskIdentification (Sum.inr (w : OnePoint ℂ)) :=
    Quot.sound (DiskIdentification.identify w hw')
  have hwA' : (Quot.mk DiskIdentification (Sum.inl w) : GluedLine) ∈ U := hwA
  have hwB' : (Quot.mk DiskIdentification (Sum.inr (w : OnePoint ℂ)) : GluedLine) ∈ V := hwB
  rw [heq] at hwA'
  exact Set.disjoint_left.mp hUV hwA' hwB'
