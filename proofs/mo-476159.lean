import OMAStatements.S_mo_476159
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

open MeasureTheory Set TopologicalSpace OMA.S_mo_476159
open scoped NNReal

private lemma compare_path {X Y : ℝ≥0 → ℝ} (hc : Continuous X)
    (hl : ∀ t, (∀ s < t, 0 < X s ∧ 0 < Y s) → X t = Y t)
    {t : ℝ≥0} (hy : ∀ s ≤ t, 0 < Y s) : X t = Y t := by
  apply hl
  intro s hs
  refine ⟨?_,hy s hs.le⟩
  by_contra! h
  let A := {r | X r ≤ 0}
  have closed : IsClosed A := isClosed_le hc continuous_const
  have least := closed.isLeast_csInf ⟨s,h⟩ ⟨0,fun _ _ => bot_le⟩
  have le : sInf A ≤ t := (least.2 h).trans hs.le
  have eq := hl (sInf A) fun r hr =>
    ⟨lt_of_not_ge (fun hn => hr.not_ge (least.2 hn)), hy r (hr.le.trans le)⟩
  have bad : X (sInf A) ≤ 0 := least.1
  exact (hy _ le).not_ge (eq ▸ bad)

theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  classical
  intro Ω _ P _ x₀ c I Y hx stop facts
  have eq : (fun s u => if 0 < kill Y s u then c s (kill Y s u) else 0) =
      fun s u => if Alive Y s u then c s (Y s u) else 0 := by
    funext s u
    by_cases h : Alive Y s u
    · simp [kill,h,h s le_rfl]
    · simp [kill,h]
  have sol : Sol P x₀ c I (kill Y) := by
    unfold Sol
    rw [eq]
    exact stop
  refine ⟨sol, ?_⟩
  intro X hX
  obtain ⟨ix,px⟩ := facts X hX
  obtain ⟨iy,py⟩ := facts _ sol
  have at_time (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = kill Y t ω := by
    have pos : 0 ≤ᵐ[P] (fun ω => X t ω - kill Y t ω) := by
      filter_upwards [px] with ω hw
      obtain ⟨hc,hn,hl⟩ := hw
      change 0 ≤ X t ω - kill Y t ω
      by_cases h : Alive Y t ω
      · have d := compare_path (X := fun s => X s ω) (Y := fun s => Y s ω) hc hl h
        simp [kill,h,d]
      · simp only [kill,if_neg h,sub_zero]
        by_contra! hh
        have hbad := hn t
        rw [max_eq_left (neg_nonneg.mpr hh.le),max_eq_right (neg_nonpos.mpr hx.le)] at hbad
        exact (pow_pos (neg_pos.mpr hh) 3).ne' (by simpa using hbad)
    have hz : (∫ ω, X t ω - kill Y t ω ∂P) = 0 := by
      rw [integral_sub (ix t).1 (iy t).1,(ix t).2,(iy t).2,sub_self]
    have h := (integral_eq_zero_iff_of_nonneg_ae pos ((ix t).1.sub (iy t).1)).mp hz
    filter_upwards [h] with ω hw
    exact sub_eq_zero.mp hw
  filter_upwards [px,py,ae_all_iff.mpr (fun n => at_time (denseSeq ℝ≥0 n))] with ω h₁ h₂ hd
  intro t
  exact (denseRange_denseSeq ℝ≥0).induction_on (p := fun s => X s ω = kill Y s ω)
    t (isClosed_eq h₁.1 h₂.1) hd
