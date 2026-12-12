import Mathlib

/-!
# Roots and equatorial waists of coefficient spheres

Source: https://mathoverflow.net/questions/182688 (Joseph O'Rourke)
Credit: @asternberg

The source asks for a relation to Gromov's waist theorem and a projection
interpretation of the root picture. We distinguish an incidence projection
with a moving equator from a single linear projection of a fixed equator.
We use the model waists of the theorem, the great subspheres obtained by
intersecting linear kernels with the unit sphere. No inequality for general
nonlinear maps is assumed.

Identify complex coefficients with a real Euclidean space of twice the
complex dimension. Evaluation at z has complex codimension-one kernel.
For any family of polynomials, project the incident pairs of normalized
coefficients and evaluation parameters to the parameter plane to obtain
the roots. The angle to the equator is measured by its sine, the distance
to the linear span of the equator. An exact identity expresses the total
log-radius error in terms of these distances. In particular the two fixed
coordinate equators for the end coefficients alone bound the error.

The plot cited in the source (https://mathoverflow.net/questions/182412)
uses coefficients between 27 and 42. We give a deterministic uniform bound
for that entire ensemble, allowing even complex coefficients of these
magnitudes. The mean absolute log-radius error tends to zero. In contrast
a single linear image of a great sphere of dimension at least two always
hits zero, a definite distance away from every root in this ensemble.
-/

namespace OMA.S_mo_182688
open Filter Topology
open scoped InnerProductSpace
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
def vec (n : ℕ) (p : Polynomial ℂ) : V n := WithLp.toLp 2 fun i => p.coeff i.val
def point (n : ℕ) (p : Polynomial ℂ) : V n := ((‖vec n p‖:ℂ)⁻¹) • vec n p
def normal (n : ℕ) (z : ℂ) : V n := WithLp.toLp 2 fun i => star (z ^ i.val)
def last (n : ℕ) : V n := EuclideanSpace.single (Fin.last n) 1
def plane {n : ℕ} (u : V n) := LinearMap.ker (innerₛₗ ℂ u)
def waist {n : ℕ} (u : V n) : Set (V n) := {x | ‖x‖ = 1 ∧ x ∈ plane u}
def height {n : ℕ} (x u : V n) := ‖⟪u,x⟫_ℂ‖ / ‖u‖

def incidence (n : ℕ) (S : Set (Polynomial ℂ)) : Set (V n × ℂ) :=
  {v | (∃ p ∈ S, point n p = v.1) ∧ v.1 ∈ waist (normal n v.2)}

def spread (p : Polynomial ℂ) := (p.roots.map (fun z => |Real.log ‖z‖|)).sum

def average (n : ℕ) (x : V n) :=
  Real.circleAverage (fun z => Real.log (Real.sqrt ((n:ℝ)+1) * height x (normal n z))) 0 1

def ensemble (n : ℕ) (p : Polynomial ℂ) : Prop :=
  p.natDegree = n ∧ ∀ i ≤ n, 27 ≤ ‖p.coeff i‖ ∧ ‖p.coeff i‖ ≤ 42

def budget (n : ℕ) := Real.log (((n:ℝ)+1) * (42 / 27)^2)

theorem main :
    (∀ n : ℕ, 0 < n →
      (∀ u : V n, u ≠ 0 → Module.finrank ℂ (plane u) = n ∧
        ∀ x : V n, IsLeast {r : ℝ | ∃ y ∈ plane u, dist x y = r} (height x u)) ∧
      (∀ S : Set (Polynomial ℂ), (∀ p ∈ S, p.natDegree = n) →
        Prod.snd '' incidence n S = {z | ∃ p ∈ S, p.eval z = 0}) ∧
      (∀ p : Polynomial ℂ, p.natDegree = n → p.coeff 0 ≠ 0 →
        let x := point n p
        let b := -Real.log (height x (normal n 0)) - Real.log (height x (last n))
        spread p = b + 2 * average n x ∧ spread p ≤ b) ∧
      (∀ p, ensemble n p → spread p ≤ budget n ∧
        ∀ z : ℂ, p.eval z = 0 → 1/3 < ‖z‖)) ∧
    (∀ p : ℕ → Polynomial ℂ, (∀ n, 0 < n → ensemble n (p n)) →
      Tendsto (fun n => spread (p n) / (n:ℝ)) atTop (𝓝 0)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      2 < Module.finrank ℝ E → ∀ T : E →ₗ[ℝ] ℂ, ∃ x, ‖x‖ = 1 ∧ T x = 0 ∧
        ∀ n : ℕ, 0 < n → ∀ p, ensemble n p → ∀ z : ℂ, p.eval z = 0 → 1/3 < dist (T x) z) := by
  sorry

end
end OMA.S_mo_182688
