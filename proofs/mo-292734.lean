import OMAStatements.S_mo_292734
import Mathlib

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.index H
  have key : ∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    intro g
    have hkey : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * g ^ k * g₀ ∈ H → g₀⁻¹ * g ^ k * g₀ = g ^ k := by
      intro k g₀ hmem
      have hc := hH hmem
      have h2 := Subgroup.mem_center_iff.mp hc g₀
      have h3 : g₀ * (g₀⁻¹ * g ^ k * g₀) = g ^ k * g₀ := by group
      rw [h3] at h2
      exact (mul_right_cancel h2).symm
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g hkey]
    show g ^ H.index = g ^ p ^ k
    rw [hk]
  refine ⟨k, hk, key, congrArg Set.range (funext key), ?_⟩
  intro hdiv
  refine MonoidHom.ext fun g => Subtype.ext ?_
  rw [key g, MonoidHom.one_apply, Subgroup.coe_one]
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hdiv g
