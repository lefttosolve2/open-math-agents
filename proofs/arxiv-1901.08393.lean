import OMAStatements.S_arxiv_1901_08393
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial ex d c C hc hC hsym henergy hload hdiscrete hex hgal
  unfold OMA.S_arxiv_1901_08393.capacity
  have hdd : energy d d = load d := hgal d hdiscrete
  have hxd : energy ex d = load d := hex d
  have hxx : energy ex ex = load ex := hex ex
  have hdx : energy d ex = load d := by rw [hsym, hxd]
  have he : energy (ex - d) (ex - d) = load ex - load d := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hdd, hxd, hxx, hdx]; ring
  have hpi : 0 < 4 * Real.pi := by positivity
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw, hlw⟩ := hload
    apply hlw
    rw [← hgal w hw]; simp
  have hdpos : 0 < load d := by
    rw [← hdd]
    have := (henergy d).1
    have h2 : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have h3 : 0 < c * ‖d‖ ^ 2 := by positivity
    linarith
  have he0 : 0 ≤ energy (ex - d) (ex - d) :=
    le_trans (by positivity) (henergy (ex - d)).1
  refine ⟨div_pos hdpos hpi, ?_, ?_, (henergy _).1, (henergy _).2⟩
  · apply div_le_div_of_nonneg_right _ hpi.le
    linarith
  · rw [he]; field_simp
