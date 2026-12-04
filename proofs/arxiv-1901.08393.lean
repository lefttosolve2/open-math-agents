import OMAStatements.S_arxiv_1901_08393

open OMA.S_arxiv_1901_08393

namespace OMA.P_arxiv_1901_08393
end OMA.P_arxiv_1901_08393

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial e d c C hc hC hsym henergy hload hd hex hgal
  have hdd : energy d d = load d := hgal d hd
  have hde : energy d e = load d := by rw [hsym, hex]
  have hne : d ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := hload
    apply hw0
    rw [← hgal w hw, h0]
    simp
  have hpos : 0 < load d := by
    rw [← hdd]
    have hn : 0 < ‖d‖ := norm_pos_iff.mpr hne
    have h1 : 0 < c * ‖d‖ ^ 2 := mul_pos hc (pow_pos hn 2)
    exact lt_of_lt_of_le h1 (henergy d).1
  have hkey : energy (e - d) (e - d) = load e - load d := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hex e, hex d, hde, hdd]
    ring
  have hpi := Real.pi_pos
  have hle : load d ≤ load e := by
    have h1 := (henergy (e - d)).1
    rw [hkey] at h1
    have h2 : 0 ≤ c * ‖e - d‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  refine ⟨?_, ?_, ?_, (henergy _).1, (henergy _).2⟩
  · unfold capacity
    exact div_pos hpos (by positivity)
  · unfold capacity
    exact div_le_div_of_nonneg_right hle (by positivity)
  · unfold capacity
    rw [hkey]
    field_simp
