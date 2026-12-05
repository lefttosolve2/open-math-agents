import OMAStatements.S_mo_168559
import Mathlib

namespace OMA.S_mo_168559

def phi : FreeGroup (Fin 2) →* DihedralGroup 0 :=
  FreeGroup.lift fun i => DihedralGroup.sr ((i.val : ℕ) : ZMod 0)

lemma phi_alpha (x : FreeGroup (Fin 2)) : phi (α x) = 1 := by
  have h : phi.comp α = 1 := by
    ext i
    simp [phi, α, pow_two, DihedralGroup.sr_mul_self]
  have := DFunLike.congr_fun h x
  simpa using this

lemma phi_ab : phi ab = DihedralGroup.r 1 := by
  simp [phi, ab, DihedralGroup.sr_mul_sr]

lemma key (j k : ℕ) (h : j ≠ k) : (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
  rintro ⟨x, hx⟩
  have h1 := congrArg phi hx
  rw [phi_alpha] at h1
  simp only [map_mul, map_inv, map_pow, phi_ab, DihedralGroup.r_one_pow, DihedralGroup.inv_r,
    DihedralGroup.r_mul_r, DihedralGroup.one_def] at h1
  injection h1 with h2
  have h3 : ((j : ℕ) : ZMod 0) = ((k : ℕ) : ZMod 0) := by linear_combination h2
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff] at h3
  exact h h3

end OMA.S_mo_168559

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  refine ⟨OMA.S_mo_168559.key, ?_⟩
  rw [Subgroup.index_eq_zero_iff_infinite]
  refine Infinite.of_injective
    (fun k : ℕ => ((OMA.S_mo_168559.ab ^ k : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ OMA.S_mo_168559.α.range)) ?_
  intro j k hjk
  by_contra hne
  exact OMA.S_mo_168559.key j k hne (QuotientGroup.eq.mp hjk)
