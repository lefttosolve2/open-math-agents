import Mathlib

/-!
# An error-controlled wavenumber sweep for a two-path wave integral

Question by Tom Steiglitz, https://mathoverflow.net/questions/247840 (CC BY-SA 4.0).
Formalization: @thomasharvey94.

The source asks for faster repeated numerical evaluation. This result treats
repeated wavelengths at fixed geometry and strip half-width. The constants
d₁ and d₂ are the positive squared heights in the original square roots.
Signed lateral shifts are allowed. The product strip measure uses coordinates
(y,x), with y between -B and B and x on the full real line.

At fixed k₀, compute the n+1 complex coefficients once by integration.
Each new wavenumber k = 2π/wavelength requires only evaluating their
polynomial in k-k₀. The final inequality bounds the absolute truncation
error when using exact coefficient integrals. Any numerical error in a
coefficient must be accounted for separately.

The phase-difference bound D is the distance between the two source points
in three dimensions. The positive integrable majorant has explicit strip
mass M. These two quantities determine the bound at every new wavelength.
-/
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace OMA.S_mo_247840

def path (d x y : ℝ) := Real.sqrt (d+x^2+y^2)
def delay (d₁ d₂ a b x y : ℝ) := path d₁ x y - path d₂ (x-a) (y-b)
def separation (d₁ d₂ a b : ℝ) := Real.sqrt (a^2+b^2+(Real.sqrt d₁-Real.sqrt d₂)^2)
def attenuation (d x y : ℝ) := (d+x^2+y^2)^(-(3:ℝ)/4)
def amplitude (d₁ d₂ a b x y : ℝ) := attenuation d₁ x y * attenuation d₂ (x-a) (y-b)
def envelope (d : ℝ) := (min d 1 * Real.sqrt d)⁻¹
def majorant (d₁ d₂ a x : ℝ) :=
  (envelope d₁*(1+x^2)⁻¹ + envelope d₂*(1+(x-a)^2)⁻¹)/2
def massBound (B d₁ d₂ : ℝ) := B * Real.pi * (envelope d₁ + envelope d₂)

structure Geometry where
  d₁ : ℝ
  d₂ : ℝ
  x₀ : ℝ
  y₀ : ℝ

def Geometry.positive (g : Geometry) := 0 < g.d₁ ∧ 0 < g.d₂
def Geometry.D (g : Geometry) := separation g.d₁ g.d₂ g.x₀ g.y₀
def Geometry.M (g : Geometry) (B : ℝ) := massBound B g.d₁ g.d₂
def Geometry.dt (g : Geometry) (x y : ℝ) := delay g.d₁ g.d₂ g.x₀ g.y₀ x y
def Geometry.amp (g : Geometry) (x y : ℝ) := amplitude g.d₁ g.d₂ g.x₀ g.y₀ x y

def stripMeasure (B : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Set.Icc (-B) B)).prod volume
def lifted (g : Geometry) (q : ℝ → ℂ) (z : ℝ × ℝ) : ℂ := (g.amp z.2 z.1 : ℂ) * q (g.dt z.2 z.1)
def weighted (g : Geometry) (B : ℝ) (q : ℝ → ℂ) : ℂ := ∫ z, lifted g q z ∂stripMeasure B
def oscill (k t : ℝ) : ℂ := Complex.exp (((k*t:ℝ):ℂ)*Complex.I)
def response (g : Geometry) (B k : ℝ) := weighted g B (oscill k)
def wavelengthResponse (g : Geometry) (B wavelength : ℝ) := response g B (2*Real.pi/wavelength)
def coefficient (g : Geometry) (B k₀ : ℝ) (j : ℕ) :=
  weighted g B (fun t => oscill k₀ t * (((t:ℂ)*Complex.I)^j / (j.factorial:ℂ)))
def approximation (g : Geometry) (B k₀ k : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), (((k-k₀):ℝ):ℂ)^j * coefficient g B k₀ j

theorem main :
    ∀ (g : Geometry), g.positive → ∀ B : ℝ, 0 ≤ B →
      (∀ x y : ℝ, 0 < g.amp x y ∧ g.amp x y ≤ majorant g.d₁ g.d₂ g.x₀ x ∧
        |g.dt x y| ≤ g.D) ∧
      Integrable (fun z : ℝ × ℝ => majorant g.d₁ g.d₂ g.x₀ z.2) (stripMeasure B) ∧
      (∫ z : ℝ × ℝ, majorant g.d₁ g.d₂ g.x₀ z.2 ∂stripMeasure B) = g.M B ∧
      (0 < B → 0 < g.M B) ∧
      (∀ wavelength : ℝ, 0 < wavelength →
        Integrable (lifted g (oscill (2*Real.pi/wavelength))) (stripMeasure B) ∧
        wavelengthResponse g B wavelength =
          ∫ y in Set.Icc (-B) B, ∫ x : ℝ, (g.amp x y : ℂ)*oscill (2*Real.pi/wavelength) (g.dt x y)) ∧
      ∀ (k₀ k : ℝ) (n : ℕ), ‖response g B k - approximation g B k₀ k n‖ ≤
        g.M B*((g.D*|k-k₀|)^(n+1)/((n+1).factorial:ℝ)) := by
  sorry

end OMA.S_mo_247840
