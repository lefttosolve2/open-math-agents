import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
https://mathoverflow.net/questions/500770/extended-dynkin-quivers-and-their-regular-modules

The first question asks: Why does such a unique preinjective module I exist
for each extending vertex e? Here I is required to satisfy dim P_e + dim I = δ
in the acyclic extended Dynkin setting of the cited lecture notes.
The second asks how the resulting Ext parametrization agrees with the cokernel
parametrization. The universal existence claim is the prerequisite for that
construction at every extending vertex.

The arrow multiplicities describe a finite quiver. A connected quiver is of
extended Dynkin type when its symmetric Cartan matrix has a strictly positive
null vector. At an extending vertex the primitive null vector has entry one,
which also fixes its normalization. The projective dimension vector counts
paths from e, using the last-arrow recurrence. An indecomposable
representation is preinjective precisely when its Euler defect is positive.
-/

namespace OMA.S_mo_500770

/-- A finite-dimensional representation with a basis at each vertex. -/
structure Rep (K : Type) [Field K] {n : ℕ} (arrows : Fin n → Fin n → ℕ) where
  dim : Fin n → ℕ
  map : ∀ i j, Fin (arrows i j) → (Fin (dim i) → K) →ₗ[K] (Fin (dim j) → K)

variable {K : Type} [Field K] {n : ℕ} {arrows : Fin n → Fin n → ℕ}

def Rep.Indecomposable (X : Rep K arrows) : Prop :=
  (∃ i, 0 < X.dim i) ∧
    ∀ f : ∀ i, (Fin (X.dim i) → K) →ₗ[K] (Fin (X.dim i) → K),
      (∀ i j a, (f j).comp (X.map i j a) = (X.map i j a).comp (f i)) →
      (∀ i, (f i).comp (f i) = f i) →
      (∀ i, f i = 0) ∨ (∀ i, f i = LinearMap.id)

def Rep.Preinjective (X : Rep K arrows) (δ : Fin n → ℕ) : Prop :=
  X.Indecomposable ∧
    (∑ i, ∑ j, arrows i j * δ i * X.dim j) < ∑ i, δ i * X.dim i

structure Rep.Iso (X Y : Rep K arrows) where
  atVertex : ∀ i, (Fin (X.dim i) → K) ≃ₗ[K] (Fin (Y.dim i) → K)
  commutes : ∀ i j a, (atVertex j).toLinearMap.comp (X.map i j a) =
    (Y.map i j a).comp (atVertex i).toLinearMap

def Acyclic (arrows : Fin n → Fin n → ℕ) : Prop :=
  ∃ order : Fin n → ℕ, ∀ i j, 0 < arrows i j → order i < order j

def Connected (arrows : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun u v => 0 < arrows u v + arrows v u) i j

def NullRoot (arrows : Fin n → Fin n → ℕ) (δ : Fin n → ℕ) : Prop :=
  (∀ i, 0 < δ i) ∧
    ∀ i, 2 * δ i = ∑ j, (arrows i j + arrows j i) * δ j

def ProjectiveDimension (arrows : Fin n → Fin n → ℕ) (e : Fin n)
    (p : Fin n → ℕ) : Prop :=
  ∀ j, p j = (if j = e then 1 else 0) + ∑ i, p i * arrows i j


theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (arrows : Fin n → Fin n → ℕ),
      Acyclic arrows → Connected arrows →
      ∀ (δ : Fin n → ℕ), NullRoot arrows δ →
      ∀ (e : Fin n), δ e = 1 →
      ∀ (p : Fin n → ℕ), ProjectiveDimension arrows e p →
      ∃ I : Rep K arrows,
        I.Preinjective δ ∧ (∀ i, p i + I.dim i = δ i) ∧
        ∀ J : Rep K arrows, J.Preinjective δ → (∀ i, p i + J.dim i = δ i) →
          Nonempty (I.Iso J) := by
  sorry

end OMA.S_mo_500770
