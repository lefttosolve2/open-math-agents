import Mathlib

/-!
# Geometric automorphism of free group with respect to a nonorientable surface

Source: https://mathoverflow.net/questions/195079

An outer automorphism `[φ] ∈ Out(F_n)` is geometric if it is induced by a
homeomorphism `h : M → M` of a compact connected surface `M` with nonempty
boundary and `π₁(M) ≅ F_n`. By the classification of compact surfaces with
nonempty boundary and the Dehn-Nielsen-Baer theorem for bounded surfaces
(Zieschang-Vogt-Coldewey, Theorem 5.7.1):

* Every compact connected orientable surface with nonempty boundary is
  homeomorphic to `S_{g, m+1}` (genus `g ≥ 0`, `m + 1 ≥ 1` boundary
  components, `π₁ ≅ F_{2g+m}`), and an outer automorphism `[φ] ∈ Out(F_n)`
  is induced by a homeomorphism of `S_{g, m+1}` iff, under some marking
  `α : F_{2g+m} ≃* F_n`, `α⁻¹ ∘ φ ∘ α` permutes the `m + 1` standard
  oriented boundary conjugacy classes with a uniform global sign `±1`.
* Every compact connected nonorientable surface with nonempty boundary is
  homeomorphic to `N_{k+1, m+1}` (`k + 1 ≥ 1` crosscaps, `m + 1 ≥ 1`
  boundary components, `π₁ ≅ F_{k+1+m}`), and `[φ] ∈ Out(F_n)` is induced
  by a homeomorphism of `N_{k+1, m+1}` iff, under some marking
  `α : F_{k+1+m} ≃* F_n`, `α⁻¹ ∘ φ ∘ α` permutes the `m + 1` standard
  boundary conjugacy classes up to independent signs `±1`.

Both predicates depend only on the outer automorphism class `[φ] ∈ Out(F_n)`.
The question asks whether every `[φ] ∈ Out(F_n)` that is geometric with
respect to a nonorientable surface is also geometric with respect to some
orientable surface.
-/

namespace OMA.S_mo_195079

/-- Group commutator `x * y * x⁻¹ * y⁻¹`. -/
def comm {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

/-- Conjugacy relation in a group. -/
def IsConjugate {G : Type*} [Group G] (u v : G) : Prop :=
  ∃ g : G, u = g * v * g⁻¹

/-- Element `x` (if `b = true`) or its inverse `x⁻¹` (if `b = false`). -/
def signedPow {G : Type*} [Group G] (b : Bool) (x : G) : G :=
  if b then x else x⁻¹

/-- The `m + 1` standard boundary words of the compact connected orientable
surface `S_{g, m+1}` of genus `g` with `m + 1` boundary components inside
`π₁(S_{g, m+1}) ≅ F_{g + g + m}`. -/
def orientableBoundary (g m : ℕ) : Fin (m + 1) → FreeGroup (Fin (g + g + m)) :=
  Fin.lastCases
    ((((List.finRange g).map fun i =>
        comm (FreeGroup.of (Fin.castAdd m (Fin.castAdd g i)))
          (FreeGroup.of (Fin.castAdd m (Fin.natAdd g i)))).prod *
      ((List.finRange m).map fun j =>
        FreeGroup.of (Fin.natAdd (g + g) j)).prod)⁻¹)
    (fun j => FreeGroup.of (Fin.natAdd (g + g) j))

/-- The `m + 1` standard boundary words of the compact connected
nonorientable surface `N_{k+1, m+1}` with `k + 1` crosscaps and `m + 1`
boundary components inside `π₁(N_{k+1, m+1}) ≅ F_{(k + 1) + m}`. -/
def nonorientableBoundary (k m : ℕ) :
    Fin (m + 1) → FreeGroup (Fin ((k + 1) + m)) :=
  Fin.lastCases
    ((((List.finRange (k + 1)).map fun i =>
        FreeGroup.of (Fin.castAdd m i) *
          FreeGroup.of (Fin.castAdd m i)).prod *
      ((List.finRange m).map fun j =>
        FreeGroup.of (Fin.natAdd (k + 1) j)).prod)⁻¹)
    (fun j => FreeGroup.of (Fin.natAdd (k + 1) j))

/-- `φ ∈ Aut(F_n)` represents an outer automorphism geometric with respect
to some compact connected orientable surface with nonempty boundary. -/
def IsOrientableGeometric (n : ℕ)
    (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) : Prop :=
  ∃ (g m : ℕ) (_ : g + g + m = n)
    (α : FreeGroup (Fin (g + g + m)) ≃* FreeGroup (Fin n))
    (σ : Equiv.Perm (Fin (m + 1))) (ε : Bool),
    ∀ j : Fin (m + 1),
      IsConjugate (α.symm (φ (α (orientableBoundary g m j))))
        (signedPow ε (orientableBoundary g m (σ j)))

/-- `φ ∈ Aut(F_n)` represents an outer automorphism geometric with respect
to some compact connected nonorientable surface with nonempty boundary. -/
def IsNonorientableGeometric (n : ℕ)
    (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) : Prop :=
  ∃ (k m : ℕ) (_ : (k + 1) + m = n)
    (α : FreeGroup (Fin ((k + 1) + m)) ≃* FreeGroup (Fin n))
    (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Bool),
    ∀ j : Fin (m + 1),
      IsConjugate (α.symm (φ (α (nonorientableBoundary k m j))))
        (signedPow (ε j) (nonorientableBoundary k m (σ j)))

/-- Question of MO 195079: is every outer automorphism of `F_n` that is
geometric with respect to a nonorientable surface also geometric with
respect to some orientable surface? -/
theorem main :
    ∀ (n : ℕ) (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)),
      IsNonorientableGeometric n φ → IsOrientableGeometric n φ := by
  sorry

end OMA.S_mo_195079
