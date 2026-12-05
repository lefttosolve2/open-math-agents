import OMAStatements.S_arxiv_2502_02989

section
open Filter Set
open scoped Topology
theorem pred_lemma_2 {z : ℝ} (hz : 0 < z) : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := z)).mul h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hz hr
end

open Filter Set MeasureTheory

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ hV
  let a : ℝ := n - d
  let V := OMA.S_arxiv_2502_02989.sausageVolume Ω
  change (fun r => V (z*r) - z^a * V r) =o[𝓝[>] 0] (fun r => r^a)
  change Tendsto (fun r => V r / r^a) (𝓝[>] 0) (𝓝 M) at hV
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [hp] with r hr; exact fun h => False.elim ((Real.rpow_pos_of_pos hr a).ne' h))]
  have hVz : Tendsto (fun r => V (z*r) / (z*r)^a) (𝓝[>] 0) (𝓝 M) := hV.comp (pred_lemma_2 hz)
  have hD := (hVz.sub hV).const_mul (z^a)
  simp only [sub_self, mul_zero] at hD
  apply hD.congr'
  filter_upwards [hp] with r hr
  change z^a * (V (z*r)/(z*r)^a - V r/r^a) = (V (z*r) - z^a * V r)/r^a
  rw [Real.mul_rpow hz.le hr.le]
  field_simp [(Real.rpow_pos_of_pos hz a).ne', (Real.rpow_pos_of_pos hr a).ne']
  <;> ring
