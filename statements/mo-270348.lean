import Mathlib

/-!
# Perfect Complexes on Tangent Bundle

Source: https://mathoverflow.net/questions/270348 (CC BY-SA 3.0).

Let `X` be an integral affine variety of finite type over an algebraically closed field `k`
of characteristic `0`, of Krull dimension `d`, and let `TX = Spec(Sym_{O_X}(Omega^1_{X/k}))` be
its Zariski tangent bundle. Is it true that even when `X` is singular, for every point `p` of `X`
there exists a Zariski open neighborhood `U` of `p` such that the triangulated category `Perf(TU)`
of perfect complexes on the preimage `TU` of `U` in `TX` is triangulated-equivalent to
`Perf(U x A^d)`? We state the affirmative claim.
-/

namespace OMA.S_mo_270348

open CategoryTheory

/-- Functions on a Zariski open subset `U` of `Spec A` for an integral domain `A` over `k`. -/
def sectionRing (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (U : TopologicalSpace.Opens (PrimeSpectrum A)) : Subalgebra k (FractionRing A) where
  carrier := {x : FractionRing A | ∀ q ∈ U, ∃ a s : A, s ∉ q.asIdeal ∧
    algebraMap A (FractionRing A) s * x = algebraMap A (FractionRing A) a}
  mul_mem' {x y} hx hy q hq := by
    obtain ⟨a₁, s₁, hs₁, h₁⟩ := hx q hq
    obtain ⟨a₂, s₂, hs₂, h₂⟩ := hy q hq
    refine ⟨a₁ * a₂, s₁ * s₂, q.asIdeal.primeCompl.mul_mem hs₁ hs₂, ?_⟩
    calc algebraMap A (FractionRing A) (s₁ * s₂) * (x * y)
        = (algebraMap A (FractionRing A) s₁ * x) * (algebraMap A (FractionRing A) s₂ * y) := by
            rw [map_mul]; ring
      _ = algebraMap A (FractionRing A) (a₁ * a₂) := by rw [h₁, h₂, map_mul]
  one_mem' q _ := ⟨1, 1, q.asIdeal.primeCompl.one_mem, by simp⟩
  add_mem' {x y} hx hy q hq := by
    obtain ⟨a₁, s₁, hs₁, h₁⟩ := hx q hq
    obtain ⟨a₂, s₂, hs₂, h₂⟩ := hy q hq
    refine ⟨s₂ * a₁ + s₁ * a₂, s₁ * s₂, q.asIdeal.primeCompl.mul_mem hs₁ hs₂, ?_⟩
    calc algebraMap A (FractionRing A) (s₁ * s₂) * (x + y)
        = algebraMap A (FractionRing A) s₂ * (algebraMap A (FractionRing A) s₁ * x) +
          algebraMap A (FractionRing A) s₁ * (algebraMap A (FractionRing A) s₂ * y) := by
            rw [map_mul]; ring
      _ = algebraMap A (FractionRing A) (s₂ * a₁ + s₁ * a₂) := by
            rw [h₁, h₂, map_add, map_mul, map_mul]
  zero_mem' q _ := ⟨0, 1, q.asIdeal.primeCompl.one_mem, by simp⟩
  algebraMap_mem' c q _ := ⟨algebraMap k A c, 1, q.asIdeal.primeCompl.one_mem, by
    rw [map_one, one_mul, ← IsScalarTower.algebraMap_apply]⟩

/-- Perfect complexes over a commutative ring `R`, defined as the thick triangulated envelope
of `R` placed in degree `0` inside the homotopy category of `R`-modules. -/
noncomputable def perfProp (R : Type) [CommRing R] :
    ObjectProperty (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
  (ObjectProperty.singleton ((HomotopyCategory.singleFunctor (ModuleCat.{0} R) 0).obj
    (ModuleCat.of R R))).triangEnvelope

/-- The object property `perfProp R` defines a triangulated subcategory. -/
noncomputable instance perfProp_isTriangulated (R : Type) [CommRing R] :
    (perfProp R).IsTriangulated := by
  have : (ObjectProperty.singleton ((HomotopyCategory.singleFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R))).Nonempty :=
    ⟨_, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  dsimp only [perfProp]
  infer_instance

/-- The triangulated category `Perf(R)` of perfect complexes over `R`. -/
abbrev Perf (R : Type) [CommRing R] := (perfProp R).FullSubcategory

/-- MathOverflow 270348 (affirmative reading): locally on `X = Spec A`, `Perf(TU)` is
triangulated-equivalent to `Perf(U x A^d)`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (A : Type)
      [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A],
      ringKrullDim A = d →
      ∀ (p : PrimeSpectrum A),
        ∃ (U : TopologicalSpace.Opens (PrimeSpectrum A)), p ∈ U ∧
          ∃ (e : Perf (SymmetricAlgebra (sectionRing k A U)
                (KaehlerDifferential k (sectionRing k A U))) ≌
              Perf (MvPolynomial (Fin d) (sectionRing k A U)))
            (_ : e.functor.CommShift ℤ) (_ : e.inverse.CommShift ℤ) (_ : e.CommShift ℤ),
            e.IsTriangulated := by
  sorry

end OMA.S_mo_270348
