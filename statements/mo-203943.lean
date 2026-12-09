import Mathlib

/-!
# End of the Ext functors

Source: https://mathoverflow.net/questions/203943

Let `R` be a ring and consider the derived functors
`Ext^n : Mod(R)^op × Mod(R) → Ab` (and `→ Mod(R)` when `R` is commutative).
For `n = 0`, the categorical end `∫_M Hom_R(M, M)` is canonically isomorphic to the center `Z(R)`
(the endomorphisms of the identity functor on `Mod(R)`). The question asks what the categorical
end `∫_M Ext^n_R(M, M)` is for `n ≥ 1`.

We formalize the categorical end `ExtEnd R n` over `ModuleCat R` (and `ExtEndFG R n` over finitely
generated `R`-modules) directly using Mathlib's `CategoryTheory.Abelian.Ext`, together with the
canonical degree-1 Hochschild comparison map `derExtClass : Derivation k R R → ExtEnd R 1` for
any commutative `k`-algebra `R`, and state a theorem determining the behavior of `∫_M Ext^n(M, M)`:
1. For every ring `R`, `ExtEnd R 0 ≃+ Subring.center R`.
2. For `R = ℤ` and every `n ≥ 2`, `ExtEnd ℤ n` is trivial (subsingleton).
3. Over finitely generated `ℤ`-modules, `ExtEndFG ℤ 1 ≃+ ∏_{p prime} ∏_{k ≥ 1} ZMod p`.
4. Over all `ℤ`-modules, `⨁_{p prime} ⨁_{k ≥ 1} ZMod p` embeds into `ExtEnd ℤ 1` (whereas
   `HH^1(ℤ) = 0`).
5. For the dual numbers `R = DualNumber k = k[ε]/(ε²)` over any field `k` and every `n ≥ 1`,
   `ExtEnd (DualNumber k) n ≃+ k`.
6. For every commutative `k`-algebra `R`, `derExtClass` defines a dinatural family in `ExtEnd R 1`,
   yet for `R = DualNumber k` with `char k ≠ 2`, `Derivation k R R` is nontrivial while
   `derExtClass` vanishes identically (so the Hochschild comparison map
   `HH^1_k(R) → ∫_M Ext^1_R(M, M)` is neither surjective in general, as seen for `R = ℤ`, nor
   injective in general, as seen for `R = k[ε]/(ε²)`).
-/

namespace OMA.S_mo_203943

open CategoryTheory CategoryTheory.Abelian

universe u

/-- The categorical end `∫_{M ∈ Mod(R)} Ext^n_R(M, M)` of the bifunctor `Ext^n` on
`ModuleCat.{u} R`, realized as the additive subgroup of dinatural families
`α : ∀ M, Ext M M n` satisfying `φ^* (α N) = φ_* (α M)` for every `R`-linear map `φ : M ⟶ N`. -/
noncomputable def ExtEnd (R : Type u) [Ring R] (n : ℕ) :
    AddSubgroup (∀ M : ModuleCat.{u} R, Ext M M n) where
  carrier := {α | ∀ {M N : ModuleCat.{u} R} (φ : M ⟶ N),
    (Ext.mk₀ φ).comp (α N) (zero_add n) = (α M).comp (Ext.mk₀ φ) (add_zero n)}
  zero_mem' := fun {M N} φ =>
    (Ext.comp_zero (Ext.mk₀ φ) N n n (zero_add n)).trans
      (Ext.zero_comp M n (Ext.mk₀ φ) n (add_zero n)).symm
  add_mem' := fun {α β} hα hβ {M N} φ =>
    (Ext.comp_add (Ext.mk₀ φ) (α N) (β N) (zero_add n)).trans
      ((congrArg₂ (· + ·) (hα φ) (hβ φ)).trans
        (Ext.add_comp (α M) (β M) (Ext.mk₀ φ) (add_zero n)).symm)
  neg_mem' := fun {α} hα {M N} φ =>
    (Ext.comp_neg (Ext.mk₀ φ) (α N) (zero_add n)).trans
      ((congrArg Neg.neg (hα φ)).trans
        (Ext.neg_comp (α M) (Ext.mk₀ φ) (add_zero n)).symm)

/-- The categorical end `∫_{M ∈ Mod_fg(R)} Ext^n_R(M, M)` restricted to finitely generated
`R`-modules. -/
noncomputable def ExtEndFG (R : Type u) [Ring R] (n : ℕ) :
    AddSubgroup (∀ M : {M : ModuleCat.{u} R // Module.Finite R M}, Ext M.1 M.1 n) where
  carrier := {α | ∀ {M N : {M : ModuleCat.{u} R // Module.Finite R M}} (φ : M.1 ⟶ N.1),
    (Ext.mk₀ φ).comp (α N) (zero_add n) = (α M).comp (Ext.mk₀ φ) (add_zero n)}
  zero_mem' := fun {M N} φ =>
    (Ext.comp_zero (Ext.mk₀ φ) N.1 n n (zero_add n)).trans
      (Ext.zero_comp M.1 n (Ext.mk₀ φ) n (add_zero n)).symm
  add_mem' := fun {α β} hα hβ {M N} φ =>
    (Ext.comp_add (Ext.mk₀ φ) (α N) (β N) (zero_add n)).trans
      ((congrArg₂ (· + ·) (hα φ) (hβ φ)).trans
        (Ext.add_comp (α M) (β M) (Ext.mk₀ φ) (add_zero n)).symm)
  neg_mem' := fun {α} hα {M N} φ =>
    (Ext.comp_neg (Ext.mk₀ φ) (α N) (zero_add n)).trans
      ((congrArg Neg.neg (hα φ)).trans
        (Ext.neg_comp (α M) (Ext.mk₀ φ) (add_zero n)).symm)

/-- Canonical evaluation surjection `(M →₀ R) →ₗ[R] M` from the free `R`-module on `M`. -/
noncomputable def freeEval {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    (M →₀ R) →ₗ[R] M :=
  Finsupp.linearCombination R (fun m : M => m)

/-- Given a `k`-derivation `D : Derivation k R R`, applying `D` coordinatewise on `M →₀ R`
and projecting to `M` restricts to an `R`-linear map `ker (freeEval M) →ₗ[R] M`. -/
noncomputable def derKerMap {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (M : ModuleCat.{u} R) :
    LinearMap.ker (freeEval M) →ₗ[R] M where
  toFun x := freeEval M (Finsupp.mapRange D D.map_zero x.1)
  map_add' x y :=
    ((freeEval M).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom D.toAddMonoidHom)).map_add x.1 y.1
  map_smul' r x :=
    (congrArg (freeEval M) (Finsupp.ext fun m =>
      (Finsupp.mapRange_apply (f := D) (hf := D.map_zero) (g := r • x.1) (a := m)).trans
        ((congrArg D (Finsupp.smul_apply r x.1 m)).trans
          ((D.leibniz r (x.1 m)).trans
            ((congrArg₂ (· + ·)
                ((congrArg (r • ·)
                  (Finsupp.mapRange_apply (f := D) (hf := D.map_zero)
                    (g := x.1) (a := m)).symm).trans
                  (Finsupp.smul_apply r _ m).symm)
                ((smul_eq_mul (x.1 m) (D r)).trans
                  ((mul_comm (x.1 m) (D r)).trans
                    ((smul_eq_mul (D r) (x.1 m)).symm.trans
                      (Finsupp.smul_apply (D r) x.1 m).symm)))).trans
              (Finsupp.add_apply _ _ m).symm))))).trans
      (((freeEval M).map_add _ _).trans
        ((congrArg₂ (· + ·) ((freeEval M).map_smul r _)
            (((freeEval M).map_smul (D r) x.1).trans
              ((congrArg (D r • ·) x.2).trans (smul_zero (D r))))).trans
          (add_zero _)))

/-- The canonical degree-1 Hochschild comparison class in `Ext M M 1` associated to a
`k`-derivation `D : Derivation k R R`, obtained by pushing out the canonical free presentation
`0 → ker (freeEval M) → (M →₀ R) → M → 0` along `derKerMap D M`. -/
noncomputable def derExtClass {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (M : ModuleCat.{u} R) : Ext M M 1 :=
  (LinearMap.shortExact_shortComplexKer (fun m =>
    ⟨Finsupp.single m 1,
      (Finsupp.linearCombination_single R (1 : R) m).trans (one_smul R m)⟩)).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (derKerMap D M))) (add_zero 1)

theorem main :
    (∀ (R : Type) [Ring R], Nonempty (ExtEnd R 0 ≃+ Subring.center R)) ∧
    (∀ n : ℕ, 2 ≤ n → Subsingleton (ExtEnd ℤ n)) ∧
    Nonempty (ExtEndFG ℤ 1 ≃+ (∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1)) ∧
    (∃ Ψ : DFinsupp (fun pk : {p : ℕ // p.Prime} × ℕ => ZMod pk.1.1) →+ ExtEnd ℤ 1,
      Function.Injective Ψ) ∧
    (∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n → Nonempty (ExtEnd (DualNumber k) n ≃+ k)) ∧
    (∀ (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R),
      derExtClass D ∈ ExtEnd R 1) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      Nontrivial (Derivation k (DualNumber k) (DualNumber k)) ∧
      ∀ (D : Derivation k (DualNumber k) (DualNumber k)) (M : ModuleCat.{0} (DualNumber k)),
        derExtClass D M = 0) := by
  sorry

end OMA.S_mo_203943
