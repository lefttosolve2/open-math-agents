import Mathlib

/-!
# Equal-volume cells in concentric layers with a uniform surface bound

Source: https://mathoverflow.net/questions/153187 (Andrei Kucharavy)
Credit: @asternberg

The question asks for a low-area approximate foam filling a Euclidean
ball in layers. Take as many complete shells as desired. The spherical
interfaces are exact. Within a shell the pattern has a common threefold
axis, reflection in a meridian and reflection across the equator.

The kth shell runs from R(k−1) to R(k), where R(k)^3=k(k+1)(k+1/2).
From EACH pole use u = √(1−cos θ), where θ is the polar angle from that
pole. Split [0,1] into k equal u-intervals. Divide band i (counting from
zero) into 3(2i+1) equal longitudes. The other coordinate w is longitude
in turns. Use closures for boundary points, as usual for foam cells.
The half-open convention below records the tiling off the seams.

We use spherical-coordinate formulas. The angular rectangle has solid
angle equal to its longitude width times the drop in cos θ. A spherical
face has area R² times solid angle. Radial faces are sectors on cones or
planes, with combined area equal to the unit-sphere perimeter times
(R_outer²−R_inner²)/2. Hence 'walls' sums HALF the angular perimeters
in one hemisphere. 'mean' counts complete cell surfaces, including both
spherical faces and charging internal interfaces to both incident cells.

Every shell separately has mean surface divided by cell volume to the
power 2/3 below 6.15. We cube this to avoid fractional exponents. This is
a construction for the layered approximation request, with no optimality
or Plateau equilibrium claim. The discrete symmetry allows finite cells.
-/

namespace OMA.S_mo_153187
open Real
noncomputable section

def R (k : ℕ) : ℝ :=
  ((k:ℝ)*(k+1)*(k+1/2))^((1:ℝ)/3)

def M (i : ℕ) := 3*(2*i+1)
def x (k i : ℕ) : ℝ := (i:ℝ)/k
def y (a : ℝ) := √(2-a^2)
def theta (a : ℝ) := 2*arcsin (a/√2)
def rho (a : ℝ) := a*y a
def band (k i : ℕ) := theta (x k (i+1)) - theta (x k i)
def cell (k : ℕ) (u w : ℝ) (p : ℕ × ℕ) :=
  p.1 < k ∧ p.2 < M p.1 ∧
  (p.1:ℝ) ≤ k*u ∧ k*u < p.1+1 ∧ (p.2:ℝ) ≤ M p.1*w ∧ M p.1*w < p.2+1

def solid (k i : ℕ) :=
  (2*π/M i) * (cos (theta (x k i)) - cos (theta (x k (i+1))))
def volume (k i : ℕ) := solid k i * (R k^3 - R (k-1)^3) / 3
def walls (k : ℕ) := ∑ i ∈ Finset.range k,
  ((M i:ℝ) * band k i + π*(rho (x k i) + rho (x k (i+1))))
def mean (k : ℕ) :=
  (2*π*(R k^2+R (k-1)^2) + (R k^2-R (k-1)^2)*walls k)/(3*(k:ℝ)^2)

theorem main :
    R 0 = 0 ∧ StrictMono R ∧
    ∀ k : ℕ, 1 ≤ k →
    (∀ r : ℝ, 0 ≤ r → r < R k → ∃! j : ℕ, j < k ∧ R j ≤ r ∧ r < R (j+1)) ∧
    2 * (∑ i ∈ Finset.range k, M i) = 6*k^2 ∧
    (∀ u w : ℝ, 0 ≤ u → u < 1 → 0 ≤ w → w < 1 → ∃! p, cell k u w p) ∧
    (∀ i < k, 0 < band k i ∧
      sin (theta (x k i)) = rho (x k i) ∧
      sin (theta (x k (i+1))) = rho (x k (i+1)) ∧
      solid k i = 2*π/(3*(k:ℝ)^2) ∧ volume k i = 2*π/3) ∧
    mean k ^ 3 < (6.15:ℝ)^3 * (2*π/3)^2 := by
  sorry
end
end OMA.S_mo_153187
