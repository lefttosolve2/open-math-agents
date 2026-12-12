import Mathlib

/-!
# When do the powers of an ideal preserve the initial depth asymptotically?

Source https://mathoverflow.net/questions/118091 (Mahdi Majidi-Zolbanin).
Formalization by Lozio.

We answer the request for a criterion in a Noetherian local ring, with
no hypotheses on the associated graded ring. For a generating list x of
the maximal ideal we use the Koszul cohomology definition of depth.
The i-th group with coefficients in R/J vanishes exactly when every
cochain sent into J times the next free module belongs to the sum of
the integral boundaries and J times the current free module. Thus its
first nonvanishing index is the depth of R/J. The sentinel m+1 encodes
infinite depth for the zero module, where m is the length of x.

The proposed test uses the integral matrices over R. For each image D
take an Artin-Rees level c. Test exactness over R and whether the defect
at c is killed after multiplying into the corresponding higher ideal
power of D. The first failing degree is compared with the initial depth.
-/

namespace OMA.S_mo_118091

open Filter

universe u

variable {R : Type u} [CommRing R] {m : ℕ}

abbrev Faces (m i : ℕ) := {s : Finset (Fin m) // s.card = i}

abbrev Cochains (R : Type u) (m i : ℕ) := Faces m i → R

/-- Left exterior multiplication by the vector of generators. -/
noncomputable def differential (x : Fin m → R) (i : ℕ) :
    Cochains R m i →ₗ[R] Cochains R m (i+1) :=
  Matrix.toLin' (fun t s =>
    ∑ j : Fin m, if j ∉ s.val ∧ insert j s.val = t.val
      then (-1 : R) ^ (s.val.filter (fun k => k < j)).card * x j else 0)

/-- Integral boundaries inside the cocycles, including degree zero. -/
noncomputable def boundaries (x : Fin m → R) :
    (i : ℕ) → Submodule R (Cochains R m i)
  | 0 => ⊥
  | i + 1 => LinearMap.range (differential x i) ⊓ LinearMap.ker (differential x (i+1))

def vanishes (x : Fin m → R) (J : Ideal R) (i : ℕ) : Prop :=
  Submodule.comap (differential x i) (J • ⊤) ≤ boundaries x i ⊔ J • ⊤

noncomputable def firstFailure (m : ℕ) (P : ℕ → Prop) : ℕ :=
  sInf (insert (m+1) {i : ℕ | i ≤ m ∧ ¬ P i})

noncomputable def depthOfQuotient (x : Fin m → R) (J : Ideal R) : ℕ :=
  firstFailure m (vanishes x J)

def artinReesLevel {F : Type u} [AddCommGroup F] [Module R F]
    (I : Ideal R) (D : Submodule R F) (c : ℕ) : Prop :=
  ∀ n ≥ c, I ^ n • ⊤ ⊓ D = I ^ (n-c) • (I ^ c • ⊤ ⊓ D)

/-- Saturation test on the image submodule D in its ambient free module. -/
def saturated {F : Type u} [AddCommGroup F] [Module R F]
    (I : Ideal R) (D : Submodule R F) : Prop :=
  ∃ c : ℕ, artinReesLevel I D c ∧
    ∃ q : ℕ, I ^ q • (I ^ c • ⊤ ⊓ D) ≤ I ^ (q+c) • D

def passes (x : Fin m → R) (I : Ideal R) (i : ℕ) : Prop :=
  LinearMap.ker (differential x i) ≤ boundaries x i ∧
    saturated I (LinearMap.range (differential x i))

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (m : ℕ) (x : Fin m → R), Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R →
      ∀ I : Ideal R,
        (∀ᶠ n : ℕ in atTop, depthOfQuotient x (I ^ n) = depthOfQuotient x I) ↔
          I = ⊤ ∨ firstFailure m (passes x I) = depthOfQuotient x I := by
  sorry

end OMA.S_mo_118091
