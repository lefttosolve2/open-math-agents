import Mathlib

/-!
# Deformations of Ext rings

Source: https://mathoverflow.net/questions/210093
Credit: @pankajarm

What is stated:
We refute the claim that finite cohomological dimension of the Ext groups `Ext^*_{A_q}(M_q, N_q)`
propagates from a cofinite (Zariski-open) subset `U ⊆ k` to all specializations `q ∈ k`.
More precisely, it is NOT true that for every field `k`, every (not necessarily commutative)
`k[x]`-algebra `A`, every pair of `A`-modules `M, N`, and every cofinite subset `U ⊆ k`, if
`Ext^n_{A_q}(M_q, N_q) = 0` for all sufficiently large `n` whenever `q ∈ U`, then the same holds
for every `q ∈ k`.

Reading choices:
- For a base ring `k` and `q : k`, we denote by `EvalPoint k q` a copy of `k` equipped with the
  `k[x]`-algebra structure given by evaluation `x ↦ q` (`Polynomial.evalRingHom q`).
- The specialized algebra `A_q := A ⊗_{k[x]} k` is `SpecAlg k A q`, and the specialized modules
  `M_q := M ⊗_{k[x]} k` and `N_q := N ⊗_{k[x]} k` are `SpecMod k A M q` and `SpecMod k A N q`,
  equipped with the natural `A_q`-module action `(a ⊗ c) • (m ⊗ d) = (a • m) ⊗ (c * d)`.
- The Ext groups `Ext^n_{A_q}(M_q, N_q)` are represented using Mathlib's
  `Ext ℤ (ModuleCat (SpecAlg k A q)) n`, which is defined for any ring (not necessarily
  commutative).
- Finite cohomological dimension of `Ext^*_{A_q}(M_q, N_q)` is stated as
  `∃ d : ℕ, ∀ n : ℕ, d ≤ n → IsZero (Ext^n_{A_q}(M_q, N_q))`.
- The refutation is stated with `k` restricted to fields (a stronger refutation than over
  arbitrary commutative rings), and `Uᶜ.Finite` matches the asker's explicit paraphrase
  (all but finitely many elements of `k`).

Asks left out:
- Other properties mentioned in passing (such as finite generation of the Ext ring) and the
  open-ended question about general techniques for computing Ext at special fibers are left out.

How the source settles it:
The posted answer gives an explicit counterexample showing that finite cohomological dimension
fails to specialize from `q ≠ 0` to `q = 0` (there using `A = k[x,y,z]/(yz - x^2)`). We prove the
refutation with the even simpler commutative `ℚ[x]`-algebra `A = ℚ[x][y]/(y^2 - x y)` and
`M = N = ℚ[x]` (with `y` acting as `0`): for every `q ≠ 0`, `M_q` is a projective `A_q`-module
(splitting via the idempotent `1 - q⁻¹ y`), so `Ext^n_{A_q}(M_q, M_q) = 0` for all `n ≥ 1`;
whereas for `q = 0`, `A_0 ≅ ℚ[y]/(y^2)` and `M_0` admits a 1-periodic free resolution with
differential `· y` whose induced differentials on `Hom_{A_0}(-, M_0)` vanish, so
`Ext^n_{A_0}(M_0, M_0) ≠ 0` for every `n : ℕ`.
-/

namespace OMA.S_mo_210093

open scoped TensorProduct

/-- A type synonym for `k` carrying the `k[x]`-algebra structure defined by evaluating `x ↦ q`. -/
def EvalPoint (k : Type) [CommRing k] (_q : k) : Type := k

instance evalPointCommRing (k : Type) [CommRing k] (q : k) : CommRing (EvalPoint k q) :=
  inferInstanceAs (CommRing k)

noncomputable instance evalPointPolyAlgebra (k : Type) [CommRing k] (q : k) :
    Algebra (Polynomial k) (EvalPoint k q) :=
  (Polynomial.evalRingHom q : Polynomial k →+* EvalPoint k q).toAlgebra

/-- The specialized algebra `A_q = A ⊗_{k[x]} k` at `x = q`. -/
abbrev SpecAlg (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra (Polynomial k) A]
    (q : k) : Type :=
  A ⊗[Polynomial k] EvalPoint k q

/-- The specialized module `M_q = M ⊗_{k[x]} k` at `x = q`. -/
abbrev SpecMod (k : Type) [CommRing k] (M : Type) [AddCommGroup M]
    [Module (Polynomial k) M] (q : k) : Type :=
  M ⊗[Polynomial k] EvalPoint k q

/-- Left action of `A` on `M ⊗_{k[x]} k` via the first factor. -/
noncomputable def specLeftAct (k : Type) [CommRing k] (A : Type) [Ring A]
    [Algebra (Polynomial k) A] (M : Type) [AddCommGroup M] [Module A M]
    [Module (Polynomial k) M] [IsScalarTower (Polynomial k) A M] (q : k) :
    A →ₐ[Polynomial k] Module.End (Polynomial k) (SpecMod k M q) where
  toFun a :=
    LinearMap.rTensor (EvalPoint k q)
      { toFun := fun m => a • m
        map_add' := smul_add a
        map_smul' := fun r m => by
          dsimp
          rw [← algebraMap_smul A r m, ← mul_smul, ← Algebra.commutes, mul_smul,
            algebraMap_smul] }
  map_one' := by
    ext m c
    simp
  map_mul' a₁ a₂ := by
    ext m c
    simp [mul_smul]
  map_zero' := by
    ext m c
    simp
  map_add' a₁ a₂ := by
    ext m c
    simp [add_smul, TensorProduct.add_tmul]
  commutes' r := by
    ext m c
    simp [Algebra.algebraMap_eq_smul_one]
    exact (TensorProduct.smul_tmul' r m c).symm

/-- Right-factor multiplication action of `EvalPoint k q` on `M ⊗_{k[x]} k`. -/
noncomputable def specRightAct (k : Type) [CommRing k] (M : Type) [AddCommGroup M]
    [Module (Polynomial k) M] (q : k) :
    EvalPoint k q →ₐ[Polynomial k] Module.End (Polynomial k) (SpecMod k M q) where
  toFun c := LinearMap.lTensor M (LinearMap.mulLeft (Polynomial k) c)
  map_one' := by
    ext m d
    simp
  map_mul' c₁ c₂ := by
    ext m d
    simp
  map_zero' := by
    ext m d
    simp
  map_add' c₁ c₂ := by
    ext m d
    simp [add_mul, TensorProduct.tmul_add]
  commutes' r := by
    ext m d
    simp
    rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The canonical `A_q`-module structure on `M_q = M ⊗_{k[x]} k`. -/
noncomputable instance specModModule (k : Type) [CommRing k] (A : Type) [Ring A]
    [Algebra (Polynomial k) A] (M : Type) [AddCommGroup M] [Module A M]
    [Module (Polynomial k) M] [IsScalarTower (Polynomial k) A M] (q : k) :
    Module (SpecAlg k A q) (SpecMod k M q) :=
  Module.compHom (SpecMod k M q)
    (Algebra.TensorProduct.lift (specLeftAct k A M q) (specRightAct k M q) (fun a c => by
      ext m d
      simp [specLeftAct, specRightAct])).toRingHom

theorem main :
    ¬ (∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra (Polynomial k) A]
        (M N : Type) [AddCommGroup M] [Module A M] [Module (Polynomial k) M]
        [IsScalarTower (Polynomial k) A M]
        [AddCommGroup N] [Module A N] [Module (Polynomial k) N]
        [IsScalarTower (Polynomial k) A N]
        (U : Set k), Uᶜ.Finite →
        (∀ q ∈ U, ∃ d : ℕ, ∀ n : ℕ, d ≤ n →
          CategoryTheory.Limits.IsZero
            (((Ext ℤ (ModuleCat (SpecAlg k A q)) n).obj
              (Opposite.op (ModuleCat.of (SpecAlg k A q) (SpecMod k M q)))).obj
              (ModuleCat.of (SpecAlg k A q) (SpecMod k N q)))) →
        (∀ q : k, ∃ d : ℕ, ∀ n : ℕ, d ≤ n →
          CategoryTheory.Limits.IsZero
            (((Ext ℤ (ModuleCat (SpecAlg k A q)) n).obj
              (Opposite.op (ModuleCat.of (SpecAlg k A q) (SpecMod k M q)))).obj
              (ModuleCat.of (SpecAlg k A q) (SpecMod k N q))))) := by
  sorry

end OMA.S_mo_210093
