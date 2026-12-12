import OMAStatements.S_mo_152588
import Mathlib

open OMA.S_mo_152588 in
theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have h1 : X0_11.c₄ = 496 := by
    simp only [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have h2 : X0_11.Δ = -161051 := by
    simp only [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have h3 : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [h1, h2]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨n, hn⟩
  rw [h3] at hn
  have hd : ((-122023936 / 161051 : ℚ)).den = 161051 := by decide +kernel
  rw [hn, Rat.den_intCast] at hd
  omega
