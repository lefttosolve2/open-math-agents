import Mathlib

/-!
Title: Spherical harmonic expansion of a power function
Source: https://mathoverflow.net/questions/391226

The real spherical harmonic system is specified by its harmonics and the
weak reconstruction identity (the polarized Parseval formula). The result is
ordered/iterated summation, not an assertion of absolute convergence of the
multiple series in all indices at once.
-/
namespace OMA.S_mo_391226
open MeasureTheory

abbrev Sphere (n : ℕ) := {x : Fin n → ℝ // ∑ i, x i ^ 2 = 1}

noncomputable def antipode {n : ℕ} (x : Sphere n) : Sphere n :=
  ⟨fun i => -x.1 i, by simp [x.2]⟩

def IsSphericalHarmonic (n : ℕ) (Y : Sphere n → ℝ) : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial (Fin n) ℝ),
    (∀ x, Y x = P.eval x.1) ∧
    (∀ m ∈ P.support, m.sum (fun _ e => e) = d) ∧
    (∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0

noncomputable def coefficient {n : ℕ} (μ : Measure (Sphere n))
    (Y : ℕ → C(Sphere n, ℝ)) (f : Sphere n → ℝ) (i : ℕ) : ℝ :=
  ∫ x, f x * Y i x ∂μ

noncomputable def prodY {n : ℕ} (Y : ℕ → C(Sphere n, ℝ)) : List ℕ → C(Sphere n, ℝ)
  | [] => 1
  | i :: l => Y i * prodY Y l

noncomputable def contract (a : ℕ → ℝ) (G : List ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, l => G l
  | k+1, l => ∑' i, a i * contract a G k (i :: l)

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (μ : Measure (Sphere n)), IsProbabilityMeasure μ →
    ∀ (Y : ℕ → C(Sphere n, ℝ)), (∀ i, IsSphericalHarmonic n (Y i)) →
    (∀ i j, coefficient μ Y (Y i) j = if i = j then 1 else 0) →
    (∀ u v : C(Sphere n, ℝ), HasSum (fun i => coefficient μ Y u i * coefficient μ Y v i)
      (∫ x, u x * v x ∂μ)) →
    ∀ (f : C(Sphere n, ℝ)), (∀ x, f (antipode x) = f x) → ∀ j,
    let a := coefficient μ Y f
    let G := fun l => coefficient μ Y (prodY Y l) j
    coefficient μ Y (fun x => f x ^ n) j = contract a G n [] ∧
    ∀ k < n, ∀ l, HasSum (fun i => a i * contract a G k (i :: l)) (contract a G (k+1) l) := by
  sorry

end OMA.S_mo_391226
