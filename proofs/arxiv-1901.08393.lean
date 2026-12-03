import OMAStatements.S_arxiv_1901_08393
import Mathlib

/-!
Testing the Galerkin equation with the discrete density and the exact equation with both
densities gives `energy (exact - discrete) (exact - discrete) = load exact - load discrete`.
The discrete density is nonzero because some trial vector has nonzero load, so its load, which
equals its energy, is positive by coercivity. Everything else follows from the energy bounds.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial ex di c C hc _ hsym henergy hload hdiscrete hex hgal
  have hpi : 0 < 4 * Real.pi := by positivity
  have h1 : energy di di = load di := hgal di hdiscrete
  have h2 : energy ex di = load di := hex di
  have h3 : energy ex ex = load ex := hex ex
  have h4 : energy di ex = load di := by rw [hsym, h2]
  have hee : energy (ex - di) (ex - di) = load ex - load di := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [h1, h2, h3, h4]
    ring
  have hdi : di ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hne⟩ := hload
    apply hne
    rw [← hgal w hw, h0]
    simp
  have hpos : 0 < load di := by
    rw [← h1]
    have hn : 0 < ‖di‖ := norm_pos_iff.mpr hdi
    linarith [mul_pos hc (pow_pos hn 2), (henergy di).1]
  have hge : load di ≤ load ex := by
    have h5 : 0 ≤ load ex - load di := by
      rw [← hee]
      linarith [(henergy (ex - di)).1, mul_nonneg hc.le (sq_nonneg ‖ex - di‖)]
    linarith
  unfold OMA.S_arxiv_1901_08393.capacity
  refine ⟨div_pos hpos hpi, ?_, ?_, (henergy _).1, (henergy _).2⟩
  · gcongr
  · rw [hee]
    field_simp
