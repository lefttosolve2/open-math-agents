import OMAStatements.S_mo_323166
import Mathlib

/-!
Part 1: a lift `f` gives the derivation `a ↦ (f a).snd` (Leibniz rule from `snd_mul`), and a
derivation `D` gives the lift `a ↦ (p a, D a)`; `D 1 = 0` and `D (algebraMap r) = 0` give the unit
and scalar axioms. The two constructions are mutually inverse.
Part 2: the differential assembled on the direct sum squares to zero, so `DualNumber.lift` sends
`ε` to it; uniqueness comes from `DualNumber.algHom_ext` and the ext lemma for direct sums.
-/

open scoped DirectSum in
theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ p
    have hD1 : ∀ D : OMA.S_mo_323166.DerivationAt p, D.1 1 = 0 := by
      intro D
      have h := D.2 1 1
      rw [mul_one, map_one p] at h
      linear_combination -h
    have hDalg : ∀ (D : OMA.S_mo_323166.DerivationAt p) (r : K), D.1 (algebraMap K A r) = 0 := by
      intro D r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1 D, smul_zero]
    refine ⟨{ toFun := fun f => ⟨(TrivSqZeroExt.sndHom K K).comp f.1.toLinearMap, fun a b => ?_⟩
              invFun := fun D => ⟨{ toFun := fun a => ((p a, D.1 a) : K × K)
                                    map_one' := TrivSqZeroExt.ext (map_one p) (hD1 D)
                                    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul p a b)
                                      ((D.2 a b).trans (DualNumber.snd_mul ((p a, D.1 a) : K × K)
                                        ((p b, D.1 b) : K × K)).symm)
                                    map_zero' := TrivSqZeroExt.ext (map_zero p) (map_zero D.1)
                                    map_add' := fun a b =>
                                      TrivSqZeroExt.ext (map_add p a b) (map_add D.1 a b)
                                    commutes' := fun r =>
                                      TrivSqZeroExt.ext (p.commutes r) (hDalg D r) },
                                  fun _ => rfl⟩
              left_inv := fun f => ?_
              right_inv := fun D => ?_ }⟩
    · show (f.1 (a * b)).snd = p a * (f.1 b).snd + (f.1 a).snd * p b
      rw [map_mul, DualNumber.snd_mul, f.2 a, f.2 b]
    · apply Subtype.ext
      apply AlgHom.ext
      intro a
      exact TrivSqZeroExt.ext (f.2 a).symm rfl
    · exact Subtype.ext (LinearMap.ext fun _ => rfl)
  · intro K _ M _ _ d hd
    let N : Module.End K (⨁ i, M i) :=
      DirectSum.toModule K ℤ (⨁ i, M i) (fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i))
    have hN : ∀ i (x : M i), N (DirectSum.lof K ℤ M i x) =
        DirectSum.lof K ℤ M (i - 1) (d i x) := by
      intro i x
      exact DirectSum.toModule_lof K i x
    have hNN : N * N = 0 := by
      apply DirectSum.linearMap_ext K
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Module.End.mul_apply, hN, hd, map_zero,
        LinearMap.zero_apply]
    refine ⟨DualNumber.lift ⟨(Algebra.ofId K _, N), hNN, fun a => (Algebra.commutes a N).symm⟩,
      ?_, ?_⟩
    · intro i x
      rw [DualNumber.lift_apply_eps]
      exact hN i x
    · intro ρ' hρ'
      apply DualNumber.algHom_ext
      rw [DualNumber.lift_apply_eps]
      apply DirectSum.linearMap_ext K
      intro i
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ' i x]
      exact (hN i x).symm
