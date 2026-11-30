import OMAStatements.S_mo_168559
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fin.VecNotation

-- Problem: the image of a ↦ a², b ↦ b² has infinite index in F₂ (MathOverflow 168559)
-- Credit: @yhay81
-- Map F₂ onto the infinite dihedral group by a ↦ sr 0, b ↦ sr 1. Squares go to 1, so α(F₂) lies in
-- the kernel, while ab ↦ r 1 has infinite order; hence (ab)^-j (ab)^k ∉ α(F₂) for j ≠ k.

namespace OMA.P168559

open OMA.S_mo_168559 DihedralGroup

def φ : FreeGroup (Fin 2) →* DihedralGroup 0 := FreeGroup.lift ![sr 0, sr 1]

theorem φα : φ.comp α = 1 := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [φ, α, sq, sr_mul_self]

theorem range_le : α.range ≤ φ.ker := by
  rintro y ⟨x, rfl⟩
  rw [MonoidHom.mem_ker]
  exact DFunLike.congr_fun φα x

theorem φ_ab : φ ab = r 1 := by
  simp [φ, ab, sr_mul_sr]

theorem not_mem (j k : ℕ) (h : j ≠ k) : (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
  intro hm
  have := range_le hm
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, φ_ab, r_one_pow, r_one_pow,
    inv_r, r_mul_r, ← r_zero, r.injEq] at this
  have h2 : (-(j : ℤ) + (k : ℤ)) = 0 := this
  omega

end OMA.P168559

open OMA.S_mo_168559 OMA.P168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  refine ⟨not_mem, ?_⟩
  rw [Subgroup.index_eq_zero_iff_infinite]
  refine Infinite.of_injective (fun k : ℕ => ((ab ^ k : FreeGroup (Fin 2)) : FreeGroup (Fin 2) ⧸ α.range)) ?_
  intro j k hjk
  by_contra hne
  exact not_mem j k hne (QuotientGroup.eq.1 hjk)
