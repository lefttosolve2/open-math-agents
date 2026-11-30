import Mathlib

/-!
# Spectrum of multiplicative morphisms

Source: https://mathoverflow.net/questions/348805
Credit: @pankajarm

What is stated:
There does not exist a continuous map T : [0, 1] -> [0, 1] which is neither
surjective nor injective such that the associated Koopman (composition) operator
Phi(f) = f o T on the complex Banach space C([0, 1], C) satisfies
0 < dist(sigma_ph(Phi), sigma(Phi) \ sigma_ph(Phi)) < 1,
where sigma_ph(Phi) denotes the peripheral spectrum of Phi.

Reading choices:
- C([0, 1]) is read as the complex Banach space C(Set.Icc (0 : R) 1, C) of
  complex-valued continuous functions on [0, 1] with the supremum norm, as is
  standard for spectral theory and as confirmed by the peripheral spectrum
  condition sigma_ph(Phi) strictly containing {1} and the answer's discussion
  of the complex unit disk and unit circle.
- The peripheral spectrum sigma_ph(Phi) is the standard subset of spectrum C Phi
  consisting of spectral values whose norm equals the spectral radius of Phi.
- The distance dist(A, B) between two subsets of C is the standard infimum
  sInf (Set.image2 dist A B) of distances between pairs of points in A and B.

Asks left out:
The second part asks for an example satisfying the additional condition
sigma_ph(Phi) strictly containing {1}; because no example satisfies the first
condition at all, the second part is also settled negatively as an immediate
consequence.

How it is settled:
Disproved (negative existence result) via Scheffold's dichotomy for Koopman
operators on C(K, C): either every z in C with |z| < 1 lies in the spectrum
(giving distance 0), or the spectrum is contained in the unit circle union {0}
(giving distance 1 since 0 lies in the spectrum and 1 lies in the peripheral
spectrum).
-/

namespace OMA.S_mo_348805

/-- The Koopman (composition) operator `f ↦ f ∘ T` on `C([0, 1], ℂ)`. -/
noncomputable def koopmanOp
    (T : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1)) :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp T
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
    1
    (fun f => by
      rw [one_mul]
      refine ContinuousMap.norm_le _ (norm_nonneg f) |>.2 fun x => ?_
      exact ContinuousMap.norm_coe_le_norm f (T x))

/-- The peripheral spectrum of a bounded linear operator on `C([0, 1], ℂ)`. -/
def peripheralSpectrum
    (Φ : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ)) : Set ℂ :=
  {z ∈ spectrum ℂ Φ | (‖z‖₊ : ENNReal) = spectralRadius ℂ Φ}

/-- The infimum distance between two subsets of `ℂ`. -/
noncomputable def setDist (A B : Set ℂ) : ℝ :=
  sInf (Set.image2 dist A B)

theorem main :
    ¬ ∃ T : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1),
      ¬ Function.Surjective T ∧
      ¬ Function.Injective T ∧
      0 < setDist (peripheralSpectrum (koopmanOp T))
        (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ∧
      setDist (peripheralSpectrum (koopmanOp T))
        (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) < 1 := by
  sorry

end OMA.S_mo_348805
