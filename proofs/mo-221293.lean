import OMAStatements.S_mo_221293
import Mathlib

open MeasureTheory Set OMA.S_mo_221293

 theorem OMA.solution : type_of% @OMA.S_mo_221293.main := by
  intro n hn M _ _ _ _ _ _ _ _ g hsym hpos hsm μ _ hvol m T u u₀ hm hm1 hT hb hi hui hc hw t ht
  obtain ⟨S, hts, hsT⟩ := exists_between ht.2
  have hS : 0 < S := lt_of_le_of_lt ht.1 hts
  let F := fun s => ∫ x, u s x ∂μ
  let c := ∫ x, u₀ x ∂μ
  have hF : ContinuousOn F (Icc 0 S) := hc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hsT⟩)
  let q := fun s => F s - c
  have hq : ContinuousOn q (Icc 0 S) := hF.sub continuousOn_const
  have H := hw S ⟨hS, hsT⟩ (fun _ => 1) contMDiff_const q hq
  have H' : (∫ s in (0 : ℝ)..S, F s * q s) = c * ∫ r in (0 : ℝ)..S, q r := by
    simpa [F, c, lap] using H
  have h1 : IntervalIntegrable (fun s => F s * q s) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hS.le]
    exact hF.mul hq
  have h2 : IntervalIntegrable (fun s => c * q s) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hS.le]
    exact continuousOn_const.mul hq
  have hz : (∫ s in (0 : ℝ)..S, q s * q s) = 0 := calc
    _ = ∫ s in (0 : ℝ)..S, (F s * q s - c * q s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [q]
      ring
    _ = 0 := by rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, H', sub_self]
  change F t = c
  by_contra hne
  have hp : 0 < ∫ s in (0 : ℝ)..S, q s * q s := by
    apply intervalIntegral.integral_pos hS (hq.mul hq)
    · intro s _
      exact mul_self_nonneg _
    · exact ⟨t, ⟨ht.1, hts.le⟩, mul_self_pos.mpr (sub_ne_zero.mpr hne)⟩
  linarith
