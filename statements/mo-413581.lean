import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.Finiteness.Defs

namespace OMA.S_mo_413581

/-- Generators `σ_i, σ_i⁻¹, τ_i` (`0 ≤ i < n - 1`) of the `n`-strand quartic tangle algebra. -/
inductive TangleGen (n : ℕ) : Type
  | σ : Fin (n - 1) → TangleGen n
  | σInv : Fin (n - 1) → TangleGen n
  | τ : Fin (n - 1) → TangleGen n

/-- Defining braid, Temperley-Lieb, Kauffman-skein hook-slide, and cubic-skein relations of the
`n`-strand quartic tangle algebra (where `(σ_i - w)(σ_i - a)(σ_i - b)(σ_i - c) = 0`). -/
inductive QuarticTangleRel (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :
    FreeAlgebra R (TangleGen n) → FreeAlgebra R (TangleGen n) → Prop
  | σ_mul_σInv (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σInv i)) 1
  | σInv_mul_σ (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σInv i) * FreeAlgebra.ι R (.σ i)) 1
  | σ_comm_far {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σ j))
        (FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.σ i))
  | braid_rel {i j : Fin (n - 1)} (h : j.1 = i.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.σ i))
        (FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σ j))
  | τ_sq (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.τ i)) (delta • FreeAlgebra.ι R (.τ i))
  | τ_comm_far {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.τ j))
        (FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.τ i))
  | τ_adj {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.τ i))
        (FreeAlgebra.ι R (.τ i))
  | σ_τ_comm_far {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.τ j))
        (FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.σ i))
  | σ_mul_τ (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.τ i)) ((w : R) • FreeAlgebra.ι R (.τ i))
  | τ_mul_σ (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.σ i)) ((w : R) • FreeAlgebra.ι R (.τ i))
  | τ_σ_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.τ i))
        (((w⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (.τ i))
  | τ_σInv_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.σInv j) * FreeAlgebra.ι R (.τ i))
        ((w : R) • FreeAlgebra.ι R (.τ i))
  | τ_τ_σ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.σ i))
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.σInv j))
  | τ_τ_σInv {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.σInv i))
        (FreeAlgebra.ι R (.τ i) * FreeAlgebra.ι R (.σ j))
  | σ_τ_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.τ i))
        (FreeAlgebra.ι R (.σInv j) * FreeAlgebra.ι R (.τ i))
  | σInv_τ_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σInv i) * FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.τ i))
        (FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.τ i))
  | σ_σ_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σ j) * FreeAlgebra.ι R (.τ i))
        (FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.σ i) * FreeAlgebra.ι R (.σ j))
  | σInv_σInv_τ {i j : Fin (n - 1)} (h : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) :
      QuarticTangleRel R n a b c w mu delta
        (FreeAlgebra.ι R (.σInv i) * FreeAlgebra.ι R (.σInv j) * FreeAlgebra.ι R (.τ i))
        (FreeAlgebra.ι R (.τ j) * FreeAlgebra.ι R (.σInv i) * FreeAlgebra.ι R (.σInv j))
  | cubic_skein (i : Fin (n - 1)) :
      QuarticTangleRel R n a b c w mu delta
        ((FreeAlgebra.ι R (.σ i) - algebraMap R _ (a : R)) *
          (FreeAlgebra.ι R (.σ i) - algebraMap R _ (b : R)) *
          (FreeAlgebra.ι R (.σ i) - algebraMap R _ (c : R)))
        (mu • FreeAlgebra.ι R (.τ i))

/-- The `n`-strand quartic tangle algebra over `R` with crossing roots `a, b, c`, writhe `w`,
skein coupling `mu`, and loop parameter `delta`. -/
abbrev QuarticTangleAlgebra (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :=
  RingQuot (QuarticTangleRel R n a b c w mu delta)

/-- The four-strand quartic tangle algebra is finite-dimensional over every field `K` for all
invertible crossing roots `a, b, c ∈ Kˣ`, writhe `w ∈ Kˣ`, and skein parameters `mu, delta ∈ K`. -/
theorem main :
    ∀ (K : Type) [Field K] (a b c w : Kˣ) (mu delta : K),
      Module.Finite K (QuarticTangleAlgebra K 4 a b c w mu delta) := by
  sorry

end OMA.S_mo_413581
