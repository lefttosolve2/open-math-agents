import OMAStatements.S_mse_9939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_9939.main := by
  intro G _ H a b h
  have hb : b ∈ (fun x => a * x) '' (H : Set G) := by
    rw [h]
    exact ⟨1, H.one_mem, mul_one b⟩
  obtain ⟨k, hk, hkb⟩ := hb
  ext y
  constructor
  · rintro ⟨h1, hh1, rfl⟩
    refine ⟨h1 * k, H.mul_mem hh1 hk, ?_⟩
    show h1 * k * b⁻¹ = h1 * a⁻¹
    rw [← hkb]
    group
  · rintro ⟨h2, hh2, rfl⟩
    refine ⟨h2 * k⁻¹, H.mul_mem hh2 (H.inv_mem hk), ?_⟩
    show h2 * k⁻¹ * a⁻¹ = h2 * b⁻¹
    rw [← hkb]
    group
