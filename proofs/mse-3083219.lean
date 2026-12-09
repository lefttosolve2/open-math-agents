import OMAStatements.S_mse_3083219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3083219.main := by
  intro K V _ _ _ φ v w α β γ hv0 hw0 hvw0 hv hw hvw
  have h : α • v + β • w = γ • v + γ • w := by
    rw [← hv, ← hw, ← map_add, hvw, smul_add]
  have e : (α - γ) • v = (γ - β) • w := by
    have h1 : (α - γ) • v - (γ - β) • w = (α • v + β • w) - (γ • v + γ • w) := by
      simp only [sub_smul]
      abel
    rw [← h, sub_self] at h1
    exact sub_eq_zero.mp h1
  by_cases hag : α = γ
  · rw [hag, sub_self, zero_smul] at e
    have hb : γ - β = 0 := (smul_eq_zero.mp e.symm).resolve_right hw0
    have hb' : γ = β := sub_eq_zero.mp hb
    exact ⟨hag.trans hb', hb'.symm⟩
  · exfalso
    have e2 := congrArg φ e
    rw [map_smul, map_smul, hv, hw, smul_smul, smul_smul] at e2
    have e3 : ((α - γ) * (α - β)) • v = 0 := by
      have h3 : ((α - γ) * (α - β)) • v = ((α - γ) * α) • v - β • ((α - γ) • v) := by
        rw [smul_smul, ← sub_smul]
        congr 1
        ring
      rw [h3, e2, e, smul_smul, mul_comm β, sub_self]
    have hab : α = β := by
      rcases smul_eq_zero.mp e3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd (sub_eq_zero.mp h5) hag
        · exact sub_eq_zero.mp h5
      · exact absurd h4 hv0
    have e4 : (α - γ) • (v + w) = 0 := by
      rw [smul_add, e, hab, ← add_smul, show γ - β + (β - γ) = 0 by ring, zero_smul]
    rcases smul_eq_zero.mp e4 with h6 | h6
    · exact hag (sub_eq_zero.mp h6)
    · exact hvw0 h6
