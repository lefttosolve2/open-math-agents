import Mathlib

/-!
# Reflection spectrum from a Fibonacci quasicrystal

Source: https://mathoverflow.net/questions/70757 (Robin Saunders, CC BY-SA).
Credit: @SimonkingCat

We use the post's literal convention: path weights are products of the
five reflection/transmission probabilities. The carrier is a cosine and
each layer contributes its stated propagation phase. A finite prefix has
an absorbing far end. Its histories exhaust all finite returns from the
semi-infinite stack. A perfectly reflecting reverse interface cannot
transmit back to the exterior and has a constant projective matrix.
-/

open Filter Topology Real MeasureTheory
open scoped Interval BigOperators
noncomputable section
namespace OMA.S_mo_70757

/-- Reflection probability in each direction and the round-trip phasor of the layer on the right. -/
structure Interface where
  f : ℝ
  b : ℝ
  z : ℂ
  f0 : 0 ≤ f
  f1 : f ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  phase : ‖z‖ = 1

namespace Interface

def coeff (e : Interface) : ℝ := (1-e.f)*(1-e.b)

end Interface

/-- Ordered excursions, pairing a distinguished first excursion with all later ones. -/
def Tuple (α : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => α × Tuple α n

def tupleWeight {α : Type} (f : α → ℂ) : (n : ℕ) → Tuple α n → ℂ
  | 0, _ => 1
  | n+1, (u,v) => f u * tupleWeight f n v

/-- A history at the first interface records the number of round trips into
the layer to its right, and the ordered returning history for each round trip.
Zero trips denotes immediate reflection. An absorbing far end has no history. -/
def History : List Interface → Type
  | [] => Empty
  | _::w => Σ n : ℕ, Tuple (History w) n

def factor (e : Interface) : ℕ → ℂ
  | 0 => e.f
  | n+1 => e.coeff * e.z * ((e.b:ℂ) * e.z)^n

def ray : (w : List Interface) → History w → ℂ
  | [], x => x.elim
  | e::w, ⟨n,x⟩ => factor e n * tupleWeight (ray w) n x

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def Interface.matrix (e : Interface) : Mat :=
  if e.b = 1 then !![0,(e.f:ℂ);0,1]
  else !![((1-e.f-e.b):ℂ)*e.z,(e.f:ℂ);-(e.b:ℂ)*e.z,1]

def product (w : List Interface) : Mat := (w.map Interface.matrix).prod

inductive Medium where | air | zero | one
  deriving DecidableEq

/-- The five probabilities in the order air→0, 0→1, 1→0, 0→0 and 0→air.
The other interfaces do not occur in the Fibonacci medium. -/
def index : Medium → Medium → Fin 5
  | .air,.zero => 0 | .zero,.one => 1 | .one,.zero => 2
  | .zero,.zero => 3 | .zero,.air => 4 | _,_ => 0

abbrev Probabilities := Fin 5 → Set.Icc (0:ℝ) 1

def roundPhase (Λ lam : ℝ) (m : Medium) : ℂ :=
  Complex.exp (((2 * (if m = .zero then (1+Real.sqrt 5)/2 else 1)*Λ/lam : ℝ) : ℂ)*Complex.I)

def interface (P : Probabilities) (Λ lam : ℝ) (a b : Medium) : Interface where
  f := P (index a b)
  b := P (index b a)
  z := roundPhase Λ lam b
  f0 := (P (index a b)).2.1
  f1 := (P (index a b)).2.2
  b0 := (P (index b a)).2.1
  b1 := (P (index b a)).2.2
  phase := Complex.norm_exp_ofReal_mul_I _

def interfaces (I : Medium → Medium → Interface) : Medium → List Medium → List Interface
  | _, [] => []
  | a, b::w => I a b :: interfaces I b w

def lastFrom : Medium → List Medium → Medium
  | a,[] => a
  | _,b::w => lastFrom b w

/-- Index zero is W₁=0 and index one is W₂=01 in the original post. -/
def fib : ℕ → List Medium
  | 0 => [.zero]
  | 1 => [.zero,.one]
  | n+2 => fib (n+1) ++ fib n

def fibBlock (I : Medium → Medium → Interface) (n : ℕ) (a : Medium) :=
  product (interfaces I a (fib n))

def amp (M : Mat) : ℂ := M 0 1 / M 1 1

/-- The phase variable ranges over one period; θ=2πcτ/λ. -/
def waveform (a : ℂ) (θ : ℝ) : ℝ := a.re * cos θ - a.im * sin θ

/-- RMS in the original time coordinates, integrated over the carrier period. -/
def timeRms (a : ℂ) (speed lam : ℝ) : ℝ :=
  sqrt ((∫ τ in (0:ℝ)..(lam/speed), (waveform a ((2*π*speed/lam)*τ))^2)/(lam/speed))

/-- The two-by-two recursion computes the absolutely summable finite returns, their
semi-infinite limit, a truncation bound, and the RMS in physical time. -/
theorem main : ∀ (P : Probabilities) (Λ : ℝ) (lam : Set.Ioi (0:ℝ)),
    let I := interface P Λ lam.val
    let W := fun n => interfaces I .air (fib n)
    (∀ n a, fibBlock I (n+2) a =
      fibBlock I (n+1) a * fibBlock I n (lastFrom a (fib (n+1)))) ∧
    (∀ n, Summable (fun h => ‖ray (W n) h‖) ∧
      (∑' h, ‖ray (W n) h‖) ≤ 1 ∧ (fibBlock I n .air) 1 1 ≠ 0 ∧
      (∑' h, ray (W n) h) = amp (fibBlock I n .air)) ∧
    ∃ R : ℂ, Tendsto (fun n => ∑' h, ray (W n) h) atTop (𝓝 R) ∧
      Tendsto (fun n => amp (fibBlock I n .air)) atTop (𝓝 R) ∧
      (∀ n, ‖R - amp (fibBlock I n .air)‖ ≤ 1 - ∑' h, ‖ray (W n) h‖) ∧
      ∀ speed : Set.Ioi (0:ℝ), timeRms R speed.val lam.val = ‖R‖ / Real.sqrt 2 := by
  sorry

end OMA.S_mo_70757
