import OMAStatements.S_mse_2484797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2484797.main := by
  intro G _ H g hk
  obtain ⟨k, hk⟩ := hk
  have hg : g ∈ (fun h => k * h) '' (H : Set G) := by
    rw [← hk]
    exact ⟨1, H.one_mem, one_mul g⟩
  obtain ⟨a, ha, hka⟩ := hg
  have hka' : k * a = g := hka
  have hkg : (fun h => k * h) '' (H : Set G) = (fun h => g * h) '' (H : Set G) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨a⁻¹ * b, H.mul_mem (H.inv_mem ha) hb, ?_⟩
      rw [← hka']
      group
    · rintro ⟨b, hb, rfl⟩
      refine ⟨a * b, H.mul_mem ha hb, ?_⟩
      rw [← hka']
      group
  have heq := hk.trans hkg
  refine ⟨heq, ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hm : g * h ∈ (fun h => h * g) '' (H : Set G) := by
      rw [heq]
      exact ⟨h, hh, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hm
    have hc'' : c * g = g * h := hc'
    have e : g * h * g⁻¹ = c := by
      rw [← hc'']
      group
    rw [e]
    exact hc
  · intro hh
    have hm : g * h * g⁻¹ * g ∈ (fun h => g * h) '' (H : Set G) := by
      rw [← heq]
      exact ⟨g * h * g⁻¹, hh, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hm
    have hc'' : g * c = g * h * g⁻¹ * g := hc'
    have e : h = c := mul_left_cancel (a := g) (by rw [hc'']; group)
    rw [e]
    exact hc
