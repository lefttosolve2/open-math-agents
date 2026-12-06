import OMAStatements.S_arxiv_2109_04938
import Mathlib

namespace P210904938
open OMA.S_arxiv_2109_04938 IsCyclotomicExtension

theorem key (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {n.succ} ℚ K]
    (e : K →ₐ[ℚ] ℂ) (z : K) :
    e (residueAut n K (-1) z) = (starRingEnd ℂ) (e z) := by
  have hζ : IsPrimitiveRoot (zeta n.succ ℚ K) n.succ := zeta_spec n.succ ℚ K
  have h1 : residueAut n K (-1) (zeta n.succ ℚ K) = (zeta n.succ ℚ K) ^ n := by
    have hs := hζ.autToPow_spec ℚ (residueAut n K (-1))
    have hu : hζ.autToPow ℚ (residueAut n K (-1)) = -1 := by
      have := (autEquivPow K
        (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).apply_symm_apply (-1)
      rw [autEquivPow_apply] at this
      exact this
    rw [hu, Units.val_neg, Units.val_one, ZMod.val_neg_one] at hs
    exact hs.symm
  have hω : IsPrimitiveRoot (e (zeta n.succ ℚ K)) n.succ :=
    hζ.map_of_injective (f := e) e.toRingHom.injective
  have hnorm : ‖e (zeta n.succ ℚ K)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one (Nat.succ_ne_zero n)
  have hconj : (starRingEnd ℂ) (e (zeta n.succ ℚ K)) = (e (zeta n.succ ℚ K)) ^ n := by
    rw [← Complex.inv_eq_conj hnorm]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hω.pow_eq_one
  have hext : e.comp (residueAut n K (-1)).toAlgHom =
      ((Complex.conjAe.toAlgHom).restrictScalars ℚ).comp e := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    show e (residueAut n K (-1) (zeta n.succ ℚ K)) = Complex.conjAe (e (zeta n.succ ℚ K))
    rw [h1, map_pow]
    exact hconj.symm
  have := AlgHom.congr_fun hext z
  simpa [Complex.conjAe_coe] using this

end P210904938

open OMA.S_arxiv_2109_04938 P210904938 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  have hk := key n K e
  have einj : Function.Injective e := e.toRingHom.injective
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · show ∀ g, residueAut n K (-1) (χ g) = χ g
    intro g
    apply einj
    rw [hk, hχ, Complex.conj_eq_iff_im.2 (h g)]
  · intro g
    have h1 : residueAut n K (-1) (χ g) = χ g := h g
    have h2 := hk (χ g)
    rw [h1, hχ] at h2
    exact Complex.conj_eq_iff_im.1 h2.symm
  · intro u hu
    show ∀ g, residueAut n K (-u) (χ g) = χ g
    intro g
    have hu' : residueAut n K u (χ g) = χ g := hu g
    have h' : residueAut n K (-1) (χ g) = χ g := h g
    rw [← neg_one_mul u, map_mul, AlgEquiv.mul_apply, hu', h']
  · have h1 : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := by
      show ∀ g, residueAut n K 1 (χ g) = χ g
      intro g
      rw [map_one]
      rfl
    exact h 1 h1
