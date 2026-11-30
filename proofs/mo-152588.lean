import OMAStatements.S_mo_152588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  norm_num [OMA.S_mo_152588.X0_11, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  intro n h
  have hq : (n : ℚ) * 161051 = -(122023936 : ℚ) := by
    rw [← h]
    norm_num
  have hi : n * 161051 = -122023936 := by exact_mod_cast hq
  omega
