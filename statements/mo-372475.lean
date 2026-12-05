import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Tropicalization can gain automorphisms

Source: https://mathoverflow.net/questions/372475

This formalizes a counterexample to the group-containment question using a
punctured projective line over trivially valued `ℂ`. The affine coordinate `z`
embeds it in a three-dimensional torus by `z - aᵢ` for three distinct finite
punctures `aᵢ`; the fourth puncture is infinity. Hahn series over `ℂ` supply
all real valuation exponents. The four primitive ray directions have weight one,
so the abstract metric star has all `4!` ray permutations as automorphisms.
An algebraic automorphism of the punctured line extends to a Möbius
transformation of the projective line. Its action on the four punctures is
faithful, since a Möbius transformation fixing three distinct points is the
identity.
-/

namespace OMA.S_mo_372475

abbrev Series := HahnSeries ℝ ℂ

/-- The valuation vectors of the torus coordinates over the Hahn extension. -/
def tropicalization (a : Fin 3 → ℂ) : Set (Fin 3 → ℝ) :=
  {w | ∃ z : Series, ∀ i, (z - HahnSeries.C (a i)).orderTop = (w i : WithTop ℝ)}

/-- The three coordinate rays and the common negative ray. -/
noncomputable def ray (i : Fin 4) (r : ℝ) : Fin 3 → ℝ :=
  if h : i.val < 3 then Pi.single ⟨i.val, h⟩ r else fun _ => -r

/-- Projective representatives of the finite punctures and infinity. -/
def puncture (a : Fin 3 → ℂ) (i : Fin 4) : Fin 2 → ℂ :=
  if h : i.val < 3 then ![a ⟨i.val, h⟩, 1] else ![1, 0]

/-- Permutations of the punctures induced by invertible projective matrices. -/
def liftedPermutations (a : Fin 3 → ℂ) : Set (Equiv.Perm (Fin 4)) :=
  {σ | ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧ ∀ i,
    let p := puncture a i
    let q := puncture a (σ i)
    (A * p 0 + B * p 1) * q 1 = (C * p 0 + D * p 1) * q 0}

/-- The path metric on a star, using distance from its common origin. -/
noncomputable def rayDistance (i j : Fin 4) (r s : ℝ) : ℝ :=
  if i = j then |r - s| else r + s

theorem main :
    ∃ a : Fin 3 → ℂ, Function.Injective a ∧
      tropicalization a = {w | ∃ (i : Fin 4) (r : ℝ), 0 ≤ r ∧ ray i r = w} ∧
      (∀ (i j : Fin 4) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (ray i r = ray j s ↔ r = s ∧ (i = j ∨ r = 0))) ∧
      (∀ (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) (r s : ℝ),
        rayDistance (σ i) (σ j) r s = rayDistance i j r s) ∧
      (liftedPermutations a).ncard < (4 : ℕ).factorial := by
  sorry

end OMA.S_mo_372475
