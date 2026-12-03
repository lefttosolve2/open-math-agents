import Mathlib

/-!
# Is every Grothendieck category with a generator a category of sheaves?

Source: https://mathoverflow.net/questions/333955
Credit: @pankajarm

What is stated:
We settle Part 1 of the question in the negative: it is NOT true that every Grothendieck
abelian category `𝒞` with a generator is equivalent to the category `CommGrp 𝒳` of abelian
group objects in some Grothendieck topos `𝒳`.

Reading choices:
- A Grothendieck category with a generator is modeled by Mathlib's `Abelian 𝒞` together with
  `IsGrothendieckAbelian.{0} 𝒞` (locally small, AB5, and possessing a separator/generator) for
  `𝒞 : Type 1`, `[Category.{0} 𝒞]`.
- A Grothendieck topos `𝒳` is a locally small category equivalent to `Sheaf J Type` for some
  small category `D : Type` and Grothendieck topology `J` on `D`.
- The category `Ab(𝒳)` of abelian group objects in `𝒳` is Mathlib's `CommGrp 𝒳`, with respect
  to a `CartesianMonoidalCategory 𝒳` and `BraidedCategory 𝒳` structure on `𝒳`.

Asks left out:
- Parts 2 and 3 (whether `𝒞` is equivalent to the category of modules over a ringed or locally
  ringed Grothendieck topos) are left out; Part 1 is the first part of the multi-part question.

How the source settles it:
The MathOverflow post has no posted answer. We refute Part 1 directly using `𝒞 = ModuleCat (ZMod 2)`,
which is a Grothendieck abelian category with a generator (`ZMod 2`). If `ModuleCat (ZMod 2)` were
equivalent to `CommGrp 𝒳` for a Grothendieck topos `𝒳 ≃ Sheaf J Type`, then `ModuleCat (ZMod 2)`
would be equivalent to `CommGrp (Sheaf J Type)`. Since `𝟙 M + 𝟙 M = 0` for every `ZMod 2`-module `M`,
every abelian group object in `Sheaf J Type` would have exponent 2. Applying this to the
sheafification of the constant presheaf `ℤ` shows that `2` and `0` coincide locally everywhere,
forcing the empty sieve to cover every object of `D`. Consequently every sheaf in `Sheaf J Type`
is subsingleton-valued, so `CommGrp (Sheaf J Type)` has subsingleton hom-sets, contradicting
`0 ≠ 𝟙 (ZMod 2)` in `ModuleCat (ZMod 2)`.
-/

namespace OMA.S_mo_333955

open CategoryTheory

/-- A locally small category is a Grothendieck topos if it is equivalent to the category of
sheaves of small sets on some small site. -/
def IsGrothendieckTopos (𝒳 : Type 1) [Category.{0} 𝒳] : Prop :=
  ∃ (D : Type) (_ : SmallCategory D) (J : GrothendieckTopology D),
    Nonempty (𝒳 ≌ Sheaf J Type)

theorem main :
    ¬ (∀ (𝒞 : Type 1) [Category.{0} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{0} 𝒞],
        ∃ (𝒳 : Type 1) (_ : Category.{0} 𝒳) (_ : CartesianMonoidalCategory 𝒳)
          (_ : BraidedCategory 𝒳),
          IsGrothendieckTopos 𝒳 ∧ Nonempty (𝒞 ≌ CommGrp 𝒳)) := by
  sorry

end OMA.S_mo_333955
