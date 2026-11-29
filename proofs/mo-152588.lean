import OMAStatements.S_mo_152588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have h4 : OMA.S_mo_152588.X0_11.c₄ = 496 := by
    simp [OMA.S_mo_152588.X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hD : OMA.S_mo_152588.X0_11.Δ = -161051 := by
    simp [OMA.S_mo_152588.X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  refine ⟨h4, hD, ?_, ?_⟩
  · rw [h4, hD]; norm_num
  · rw [h4, hD]
    rintro ⟨n, hn⟩
    have h1 : (n : ℚ) * 161051 = -122023936 := by
      have : (496 : ℚ) ^ 3 / -161051 * 161051 = -122023936 := by norm_num
      rw [← hn]; linarith [this]
    have h2 : n * 161051 = -122023936 := by exact_mod_cast h1
    omega
