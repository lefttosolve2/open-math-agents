import Mathlib

/-!
# Coherence of the polynomial sheaf via flat neighbourhood rings

Lozio
Source https://mathoverflow.net/questions/195744 by ittocg.

We answer the general question by a sufficient condition for a
commutative ringed space. Around each point, restriction to a smaller
open factors through a Noetherian ring R flatly mapping to every stalk
of that smaller open. No Noetherian hypothesis on rings of sections of
open sets is needed.

For the complex-manifold application take a closed coordinate polydisc
inside the given open, R the ring of holomorphic germs along that compact
polydisc, and V its interior. Noetherianity and flatness of restriction
to a point are the analytic inputs (see Clausen and Scholze, Condensed
Mathematics and Complex Geometry, Theorems 10.10 (Frisch) and 10.5(3),
https://people.mpim-bonn.mpg.de/scholze/Complex.pdf#page=95).
These analytic inputs are external to the formal theorem.

Use the local relations criterion for coherence of the polynomial sheaf.
Any finite row of sections is locally a row of polynomials in sections
by sheafification. Stalks are polynomial rings over the original stalks,
since polynomials commute with filtered colimits. Kernel generation is
tested at every stalk in a single neighbourhood, using the same finite
list of polynomial relations throughout. This is stronger than coherence
of the individual stalk rings.
-/

namespace OMA.S_mo_195744

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial

universe u

variable (Y : RingedSpace.{u,u})

abbrev Sec (U : Opens Y) := ↥(Y.presheaf.obj (op U))

def HasFlatModels : Prop :=
  ∀ (U : Opens Y) (x : Y), x ∈ U →
    ∃ (V : Opens Y) (_ : x ∈ V) (i : V ⟶ U) (R : CommRingCat.{u}),
      IsNoetherianRing R ∧
      ∃ (a : Sec Y U →+* R) (b : R →+* Sec Y V),
        b.comp a = (Y.presheaf.map i.op).hom ∧
        ∀ (y : Y) (hy : y ∈ V), ((Y.presheaf.germ V y hy).hom.comp b).Flat

def relations {R : Type u} [CommRing R] {n : ℕ} (p : Fin n → R) :
    Submodule R (Fin n → R) where
  carrier := {t | ∑ j, p j * t j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ j, p j * x j = 0 at hx
    change ∑ j, p j * y j = 0 at hy
    simp [mul_add, Finset.sum_add_distrib, hx, hy]
  smul_mem' := by
    intro c x hx
    change ∑ j, p j * x j = 0 at hx
    change ∑ j, p j * (c * x j) = 0
    simp_rw [mul_left_comm (p _) c, ← Finset.mul_sum, hx, mul_zero]

def PolynomialCoherent : Prop :=
  ∀ (U : Opens Y) (x : Y), x ∈ U →
    ∀ (n : ℕ) (p : Fin n → Polynomial (Sec Y U)),
    ∃ (V : Opens Y) (_ : x ∈ V) (i : V ⟶ U)
      (m : ℕ) (q : Fin m → Fin n → Polynomial (Sec Y V)),
      (∀ k, q k ∈ relations (mapRingHom (Y.presheaf.map i.op).hom ∘ p)) ∧
      ∀ (y : Y) (hy : y ∈ V),
        Submodule.span (Polynomial (Y.presheaf.stalk y))
          (Set.range fun k => mapRingHom (Y.presheaf.germ V y hy).hom ∘ q k) =
        relations (mapRingHom (Y.presheaf.germ U y (i.le hy)).hom ∘ p)

theorem main : ∀ (X : RingedSpace.{u,u}), HasFlatModels X → PolynomialCoherent X := by
  sorry

end OMA.S_mo_195744
