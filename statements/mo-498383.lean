import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Relationship between Ext functors and adjunctions

Source: https://mathoverflow.net/questions/498383
Given an adjunction `F ⊣ G` between module categories `ModuleCat R` and `ModuleCat S`, we ask
whether `Ext^i(F d, c)` and `Ext^i(d, G c)` are isomorphic in general, and under what conditions
on `F` and `G` they are isomorphic.

We formalize both parts:
1. In general they are not isomorphic (even as additive groups).
2. For any adjunction `F ⊣ G` between `ModuleCat R` and `ModuleCat S`, `Ext^i(F d, c)` is
   isomorphic to `Ext^i(d, G c)` for all `d, c, i` if and only if both `F` and `G` are exact
   (`PreservesFiniteLimits F ∧ PreservesFiniteColimits G`, as `F` already preserves finite
   colimits and `G` already preserves finite limits).
-/

namespace OMA.S_mo_498383

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

/-- `Ext^i(F d, c)` and `Ext^i(d, G c)` are not isomorphic in general for adjunctions between
module categories, and they are isomorphic for all `d, c, i` if and only if both `F` and `G` are
exact. -/
theorem main :
    (¬ ∀ (R S : Type) [Ring R] [Ring S]
        (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) (G : ModuleCat.{0} S ⥤ ModuleCat.{0} R),
        Nonempty (F ⊣ G) →
          ∀ (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (i : ℕ),
            Nonempty (Ext.{0} (F.obj d) c i ≃+ Ext.{0} d (G.obj c) i)) ∧
    (∀ (R S : Type) [Ring R] [Ring S]
        (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) (G : ModuleCat.{0} S ⥤ ModuleCat.{0} R),
        Nonempty (F ⊣ G) →
          ((∀ (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (i : ℕ),
              Nonempty (Ext.{0} (F.obj d) c i ≃+ Ext.{0} d (G.obj c) i)) ↔
            (PreservesFiniteLimits F ∧ PreservesFiniteColimits G))) := by
  sorry

end OMA.S_mo_498383
