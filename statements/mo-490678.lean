import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.FieldTheory.Perfect

/-!
# MathOverflow 490678: Non-nilpotent elements in Hochschild cohomology of `k(x_1, x_2, ...)`

For a perfect field `k` and the function field `F = k(x_0, x_1, ...)` of countably infinite
transcendence degree over `k`, Fernando Muro (`https://mathoverflow.net/questions/490678`) asks
for the Hochschild cohomology algebra `HH*(F, F) = Ext*_{F (x)_k F}(F, F)` and asks whether it
contains non-nilpotent elements of positive degree.
-/

namespace OMA.S_mo_490678

open CategoryTheory
open scoped DirectSum

universe u

/-- The diagonal `(F (x)_k F)`-module structure on a field extension `F` of `k`, induced by the
multiplication homomorphism `F (x)_k F ->_k F`. -/
noncomputable def diagonalModule (k F : Type u) [Field k] [Field F] [Algebra k F] :
    ModuleCat.{u} (TensorProduct k F F) :=
  @ModuleCat.of (TensorProduct k F F) _ F _
    (Module.compHom F (Algebra.TensorProduct.lmul' k (S := F)).toRingHom)

/-- The `n`-th Hochschild cohomology group `HH^n(F, F) = Ext^n_{F (x)_k F}(F, F)`. -/
abbrev HH (k F : Type u) [Field k] [Field F] [Algebra k F] (n : ℕ) : Type u :=
  Abelian.Ext.{u} (diagonalModule k F) (diagonalModule k F) n

/-- Multiplicative identity in `HH^0(F, F)`. -/
noncomputable instance instGOneHH (k F : Type u) [Field k] [Field F] [Algebra k F] :
    GradedMonoid.GOne (HH k F) where
  one := Abelian.Ext.mk₀ (𝟙 (diagonalModule k F))

/-- Yoneda multiplication `HH^i(F, F) -> HH^j(F, F) -> HH^{i + j}(F, F)`. -/
noncomputable instance instGMulHH (k F : Type u) [Field k] [Field F] [Algebra k F] :
    GradedMonoid.GMul (HH k F) where
  mul a b := a.comp b rfl

/-- The graded Yoneda ring structure on `HH*(F, F) = DirectSum n, Ext^n_{F (x)_k F}(F, F)`. -/
noncomputable instance instGRingHH (k F : Type u) [Field k] [Field F] [Algebra k F] :
    DirectSum.GRing (HH k F) where
  one := GradedMonoid.GOne.one
  mul a b := GradedMonoid.GMul.mul a b
  mul_zero a := a.comp_zero _ _ _ rfl
  zero_mul {i j} b := Abelian.Ext.zero_comp (X := diagonalModule k F) (n := i) b (i + j) rfl
  mul_add a b c := a.comp_add b c rfl
  add_mul a b c := Abelian.Ext.add_comp a b c rfl
  one_mul := fun ⟨i, a⟩ =>
    (Eq.rec (motive := fun m (hm : 0 + i = m) =>
        GradedMonoid.mk (0 + i) ((Abelian.Ext.mk₀ (𝟙 (diagonalModule k F))).comp a rfl) =
          GradedMonoid.mk m ((Abelian.Ext.mk₀ (𝟙 (diagonalModule k F))).comp a hm))
      rfl (zero_add i)).trans (congrArg (GradedMonoid.mk i) a.mk₀_id_comp)
  mul_one := fun ⟨i, a⟩ => congrArg (GradedMonoid.mk i) a.comp_mk₀_id
  mul_assoc := fun ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ =>
    (Eq.rec (motive := fun m (hm : i + j + l = m) =>
        GradedMonoid.mk (i + j + l) ((a.comp b rfl).comp c rfl) =
          GradedMonoid.mk m ((a.comp b rfl).comp c hm))
      rfl (add_assoc i j l)).trans
      (congrArg (GradedMonoid.mk (i + (j + l))) (a.comp_assoc b c rfl rfl (add_assoc i j l)))
  natCast n := n • Abelian.Ext.mk₀ (𝟙 (diagonalModule k F))
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • Abelian.Ext.mk₀ (𝟙 (diagonalModule k F))
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The function field `k(x_0, x_1, ...)` of countably infinite transcendence degree over `k`. -/
abbrev InfRatFunc (k : Type u) [Field k] : Type u :=
  FractionRing (MvPolynomial ℕ k)

/-- Over every perfect field `k`, does the Hochschild cohomology ring `HH*(F, F)` of
`F = k(x_0, x_1, ...)` contain a non-nilpotent element with vanishing degree-zero component? -/
theorem main :
    ∀ (k : Type u) [Field k] [PerfectField k],
      ∃ x : ⨁ n : ℕ, HH k (InfRatFunc k) n, x 0 = 0 ∧ ¬ IsNilpotent x := by
  sorry

end OMA.S_mo_490678
