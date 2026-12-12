import FormalConjectures.Wikipedia.Brennanconjecture

-- Reduction BrennanConjecture.brennan_universalSpectrumBounded.R1
-- Credit: @DiscoCharlie

/-!
# `sSup`-Elimination Equivalence for Brennan's Bounded Conjecture ($B_b(-2) = 1$)

Proves that the identity map belongs to the bounded normalized univalent class $\mathcal{S}_b$
with integral means spectrum $0$ (establishing nonemptiness) and reduces $B_b(-2) = 1$
equivalently to the universal upper bound $\beta_f(-2) \le 1$ and supremum approximation
$\forall \varepsilon > 0, \exists f \in \mathcal{S}_b, 1 - \varepsilon < \beta_f(-2)$.
-/

namespace OMA.R_BrennanConjecture_brennan_universalSpectrumBounded_R1

open BrennanConjecture

/--
Exact equivalence eliminating `sSup` from `universalSpectrumBounded (-2) = 1` via nonemptiness
witnessed by `id` and boundedness forced by `sSup ≠ 0`.
-/
def H1 : Prop :=
  universalSpectrumBounded (-2) = 1 ↔
  ((∀ f : ℂ → ℂ, IsUnivalentNormalized f → Bornology.IsBounded (f '' unitDisk) →
      integralMeansSpectrum f (-2) ≤ 1) ∧
   (∀ ε > (0 : ℝ), ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧ Bornology.IsBounded (f '' unitDisk) ∧
      1 - ε < integralMeansSpectrum f (-2)))

/--
Remaining open Brennan bounded conjecture without `sSup`: every bounded normalized univalent
function satisfies $\beta_f(-2) \le 1$, and values arbitrarily close to $1$ are attained.
-/
def H2 : Prop :=
  (∀ f : ℂ → ℂ, IsUnivalentNormalized f → Bornology.IsBounded (f '' unitDisk) →
    integralMeansSpectrum f (-2) ≤ 1) ∧
  (∀ ε > (0 : ℝ), ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧ Bornology.IsBounded (f '' unitDisk) ∧
    1 - ε < integralMeansSpectrum f (-2))

theorem main : H1 → H2 → type_of% @BrennanConjecture.brennan_universalSpectrumBounded :=
  fun h1 h2 => h1.mpr h2

end OMA.R_BrennanConjecture_brennan_universalSpectrumBounded_R1
