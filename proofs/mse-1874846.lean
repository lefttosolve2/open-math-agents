import OMAStatements.S_mse_1874846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1874846.main := by
  intro f g L hg hL ht
  have hev : ∀ᶠ x in Filter.atTop, L / 2 < f x / g x := ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx.le
  have h2 : 0 < f x / g x := by linarith
  have h3 := mul_pos h2 (hg x)
  rwa [div_mul_cancel₀ _ (hg x).ne'] at h3
