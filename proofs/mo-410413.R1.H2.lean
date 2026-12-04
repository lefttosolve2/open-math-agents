import OMAReductions.R_mo_410413_R1

open OMA.S_mo_410413 Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_410413_R1.H2 := by
  intro J w e clk g v hg s hs
  have invmem {y : ℝ} (hy : y ∈ ray) : e.symm y ∈ J := by
    rw [← clk.1]
    exact e.map_target (clk.2.1.symm ▸ hy)
  have changeTime {y : ℝ} (hy : y ∈ ray) : HasDerivAt e.symm (w (e.symm y))⁻¹ y := by
    obtain ⟨hw,he⟩ := clk.2.2.2.1 _ (invmem hy)
    exact e.hasDerivAt_symm (clk.2.1.symm ▸ hy) hw.ne' he
  have first {y : ℝ} (hy : y ∈ ray) : HasDerivAt (g ∘ e.symm) (v (e.symm y)) y := by
    have hw := (clk.2.2.2.1 _ (invmem hy)).1.ne'
    have h := (hg _ (invmem hy)).1.comp y (changeTime hy)
    have cancel : w (e.symm y) * v (e.symm y) * (w (e.symm y))⁻¹ = v (e.symm y) := by
      field_simp
    rw [cancel] at h
    exact h
  have locally : deriv (g ∘ e.symm) =ᶠ[𝓝 s] v ∘ e.symm := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
    exact (first hy).deriv
  obtain ⟨a,ha,hv⟩ := (hg _ (invmem hs)).2
  obtain ⟨hw,_⟩ := clk.2.2.2.1 _ (invmem hs)
  exact ⟨v (e.symm s), a*(w (e.symm s))⁻¹, first hs,
    (hv.comp s (changeTime hs)).congr_of_eventuallyEq locally, mul_pos ha (inv_pos.mpr hw)⟩
