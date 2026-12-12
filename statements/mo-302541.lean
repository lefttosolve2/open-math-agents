import Mathlib

/-!
# Parabolic regularity for a matrix multiple of the componentwise Laplacian

Source: https://mathoverflow.net/questions/302541
Credit: @treybeathard-jpg

The coefficient and solution classes are the anisotropic Sobolev space
`H¹_t L²_x ∩ L²_t H²_x`. The spectral Petrovskii condition
requires a uniform positive lower bound for the real parts of the eigenvalues
of the coefficient matrix in `u_t = A Δu`. The counterexample even uses
bounded coefficients with both eigenvalues one. The sharp dimension bounds
also include the scalar obstruction in dimension two without boundedness.
Joint continuity on the closed cylinder gives well-posedness in every
dimension.
-/

namespace OMA.S_mo_302541

open MeasureTheory Set
open scoped ENNReal BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev SpaceTime (n : ℕ) := ℝ × E n
abbrev Coefficients (n m : ℕ) := SpaceTime n → Matrix (Fin m) (Fin m) ℝ
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

structure SmoothDomain (n : ℕ) where
  defining : E n → ℝ
  smoothDefining : ContDiff ℝ smooth defining
  connected : IsConnected {x | defining x < 0}
  compactClosure : IsCompact {x | defining x ≤ 0}
  regularBoundary : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0

def SmoothDomain.interior {n : ℕ} (D : SmoothDomain n) : Set (E n) :=
  {x | D.defining x < 0}

def cylinder {n : ℕ} (T : ℝ) (Ω : Set (E n)) : Set (SpaceTime n) :=
  Ioo 0 T ×ˢ Ω

def Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) : Prop :=
  ContDiff ℝ smooth ψ ∧ HasCompactSupport ψ

noncomputable def coordinate {n : ℕ} (j : Fin n) : E n :=
  EuclideanSpace.single j 1

/-- Distributional derivative, with both functions in L², in a constant direction. -/
def WeakDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] (U : Set F) (e : F) (f g : F → ℝ) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ MemLp g 2 (volume.restrict U) ∧
    ∀ ψ : F → ℝ, Test ψ → tsupport ψ ⊆ U →
      (∫ p in U, f p * fderiv ℝ ψ p e) = -(∫ p in U, g p * ψ p)

structure ParabolicJet (n m : ℕ) where
  val : SpaceTime n → E m
  dt : SpaceTime n → E m
  dx : Fin n → SpaceTime n → E m
  dxx : Fin n → Fin n → SpaceTime n → E m

def ParabolicL2 {n m : ℕ} (U : Set (SpaceTime n)) (u : ParabolicJet n m) : Prop :=
  (∀ i : Fin m,
    WeakDerivative U (1, 0) (fun p => u.val p i) (fun p => u.dt p i)) ∧
  (∀ i : Fin m, ∀ j : Fin n,
    WeakDerivative U (0, coordinate j) (fun p => u.val p i) (fun p => u.dx j p i)) ∧
  (∀ i : Fin m, ∀ j k : Fin n,
    WeakDerivative U (0, coordinate k) (fun p => u.dx j p i) (fun p => u.dxx j k p i))

def CoefficientRegularity {n m : ℕ} (U : Set (SpaceTime n)) (A : Coefficients n m) : Prop :=
  ∀ i j, ∃ u : ParabolicJet n 1,
    (∀ p, u.val p 0 = A p i j) ∧ ParabolicL2 U u

noncomputable def laplacian {n m : ℕ} (u : ParabolicJet n m) (p : SpaceTime n) (i : Fin m) : ℝ :=
  ∑ j : Fin n, u.dxx j j p i

def InitialH1 {n m : ℕ} (Ω : Set (E n)) (u₀ : E n → E m)
    (g : Fin n → E n → E m) : Prop :=
  MemLp u₀ 2 (volume.restrict Ω) ∧
    ∀ i : Fin m, ∀ j : Fin n,
      WeakDerivative Ω (coordinate j) (fun x => u₀ x i) (fun x => g j x i)

def HasInitialTrace {n m : ℕ} (T : ℝ) (Ω : Set (E n)) (u₀ : E n → E m)
    (u : ParabolicJet n m) : Prop :=
  ∃ h : MemLp u₀ 2 (volume.restrict Ω),
    ∃ v : ℝ → Lp (E m) 2 (volume.restrict Ω),
      ContinuousOn v (Icc 0 T) ∧ v 0 = h.toLp u₀ ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω),
        v t x = u.val (t, x)

def HomogeneousNeumann {n m : ℕ} (T : ℝ) (Ω : Set (E n)) (u : ParabolicJet n m) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (i : Fin m) (ψ : E n → ℝ), Test ψ →
    (∫ x in Ω, ∑ j : Fin n, u.dx j (t, x) i * fderiv ℝ ψ x (coordinate j)) =
      -(∫ x in Ω, laplacian u (t, x) i * ψ x)

def InteriorSolution {n m : ℕ} (T : ℝ) (Ω : Set (E n)) (A : Coefficients n m)
    (u₀ : E n → E m) (u : ParabolicJet n m) : Prop :=
  ParabolicL2 (cylinder T Ω) u ∧ HasInitialTrace T Ω u₀ u ∧
    ∀ᵐ p ∂(volume.restrict (cylinder T Ω)), ∀ i : Fin m,
      u.dt p i = ∑ j : Fin m, A p i j * laplacian u p j

def NeumannSolution {n m : ℕ} (T : ℝ) (Ω : Set (E n)) (A : Coefficients n m)
    (u₀ : E n → E m) (u : ParabolicJet n m) : Prop :=
  InteriorSolution T Ω A u₀ u ∧ HomogeneousNeumann T Ω u

def Petrovskii {n m : ℕ} (U : Set (SpaceTime n)) (A : Coefficients n m) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ U, ∀ z : ℂ,
    ((A p).map Complex.ofReal).charpoly.eval z = 0 → δ ≤ z.re

noncomputable def parabolicNorm {n m : ℕ} (U : Set (SpaceTime n))
    (u : ParabolicJet n m) : ℝ≥0∞ :=
  let μ := volume.restrict U
  eLpNorm u.val 2 μ + eLpNorm u.dt 2 μ + (∑ j, eLpNorm (u.dx j) 2 μ) +
    ∑ j, ∑ k, eLpNorm (u.dxx j k) 2 μ

noncomputable def initialNorm {n m : ℕ} (Ω : Set (E n)) (u₀ : E n → E m)
    (g : Fin n → E n → E m) : ℝ≥0∞ :=
  let μ := volume.restrict Ω
  eLpNorm u₀ 2 μ + ∑ j, eLpNorm (g j) 2 μ

def WellPosed {n m : ℕ} (T : ℝ) (Ω : Set (E n)) (A : Coefficients n m) : Prop :=
  let U := cylinder T Ω
  ∃ C : ℝ, 0 < C ∧ ∀ u₀ g, InitialH1 Ω u₀ g →
    (∃ u, NeumannSolution T Ω A u₀ u ∧
      parabolicNorm U u ≤ ENNReal.ofReal C * initialNorm Ω u₀ g) ∧
    ∀ u v, NeumannSolution T Ω A u₀ u → NeumannSolution T Ω A u₀ v →
      u.val =ᵐ[volume.restrict U] v.val

def BoundedCoefficients {n m : ℕ} (U : Set (SpaceTime n)) (A : Coefficients n m) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂(volume.restrict U), ∀ i j, |A p i j| ≤ C

def BoundedCounterexample (n : ℕ) : Prop :=
  let Ω : Set (E n) := Metric.ball 0 1
  let U := cylinder 1 Ω
  ∃ (A : Coefficients n 2) (u₀ : E n → E 2) (g : Fin n → E n → E 2),
    CoefficientRegularity U A ∧ BoundedCoefficients U A ∧
    (∀ p ∈ U, (A p).charpoly = (Polynomial.X - 1)^2) ∧
    InitialH1 Ω u₀ g ∧ ∀ u, ¬ InteriorSolution 1 Ω A u₀ u

def ScalarCounterexample (n : ℕ) : Prop :=
  let Ω : Set (E n) := Metric.ball 0 1
  let U := cylinder 1 Ω
  ∃ (A : Coefficients n 1) (u₀ : E n → E 1) (g : Fin n → E n → E 1),
    CoefficientRegularity U A ∧ (∀ p ∈ U, 1 ≤ A p 0 0) ∧
    InitialH1 Ω u₀ g ∧ ∀ u, ¬ InteriorSolution 1 Ω A u₀ u

theorem main :
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ (D : SmoothDomain n) (T : ℝ), 0 < T →
      ∀ A : Coefficients n m,
        CoefficientRegularity (cylinder T D.interior) A →
        Petrovskii (cylinder T D.interior) A →
        (n = 1 ∨ (n ≤ 2 ∧ BoundedCoefficients (cylinder T D.interior) A) ∨
          ContinuousOn A (Icc 0 T ×ˢ closure D.interior)) →
        WellPosed T D.interior A) ∧
    (∀ n : ℕ, 2 ≤ n → ScalarCounterexample n) ∧
    (∀ n : ℕ, 3 ≤ n → BoundedCounterexample n) := by
  sorry

end OMA.S_mo_302541
