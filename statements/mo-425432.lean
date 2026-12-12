import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Online computational optimality of the Kalman filter

Source: Diego Méndez, https://mathoverflow.net/questions/425432
Credit: @MacChan1203

The question concerns online cost after arbitrary model-specific preprocessing.
We answer the universal optimality question by an unbounded separation for the
usual dense, row-by-row mean update, and an exact optimum for the same family.
This concerns evaluation of the update, not the statistical optimality of its value.

At each step the transition is zero. The state is X = 2 K U and the observation
is Y = H X + V = U + V. The fresh U,V are independent, each uniform on the
signed coordinate vectors. The model is linear with full-rank noise. Indeed H
inverts 2 K, and Cov(U) = Cov(V) = I/n. Thus Cov(X,Y) = 2 K/n and
Cov(Y) = 2 I/n, giving Kalman gain K. We also test optimality against every
nonlinear estimator, directly by squared loss, with no Gaussian assumption.

One gate computes one real scalar from two available scalars by any fixed
function. Constants, fan-out and model-dependent preprocessing are free.
Wires denote functions on the finite sample space. Only observations and
constants are initially available. The comparison permits a separate arbitrary circuit for each output,
with no intermediate wires shared across different outputs. Even just the
additions of separate dense dot products would cost n times (n-1).
An optimized implementation of the same Kalman mean can share work.
-/

namespace OMA.S_mo_425432

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Atom (n : ℕ) := Fin n × Bool
abbrev Wire (n : ℕ) := Atom n → Atom n → ℝ

def unitVec {n : ℕ} (u : Atom n) (i : Fin n) : ℝ :=
  if u.1 = i then (if u.2 then 1 else -1) else 0

def reading {n : ℕ} (u v : Atom n) (i : Fin n) : ℝ :=
  unitVec u i + unitVec v i

def gain {n : ℕ} (r : Fin n) (y : Vec n) (i : Fin n) : ℝ :=
  (∑ j, y j) + if i = r then 0 else y i

noncomputable def sensor {n : ℕ} (r : Fin n) (x : Vec n) (i : Fin n) : ℝ :=
  if i = r then (x r - ∑ j, (x j - x r)) / 2 else (x i - x r) / 2

def state {n : ℕ} (r : Fin n) (u : Atom n) (i : Fin n) : ℝ :=
  2 * gain r (unitVec u) i

/-- Unnormalized risk. Every atom pair has the same positive mass. -/
def risk {n : ℕ} (r : Fin n) (f : Vec n → Vec n) : ℝ :=
  ∑ u : Atom n, ∑ v : Atom n, ∑ i : Fin n, (f (reading u v) i - state r u i)^2

def input {n : ℕ} (j : Fin n) : Wire n := fun u v => reading u v j

def initial (n : ℕ) : Set (Wire n) :=
  {w | (∃ j, w = input j) ∨ ∃ c : ℝ, w = fun _ _ => c}

inductive Program (n : ℕ) : ℕ → Set (Wire n) → Prop
  | start : Program n 0 (initial n)
  | step {k : ℕ} {F : Set (Wire n)} (prev : Program n k F)
      {x y : Wire n} (hx : x ∈ F) (hy : y ∈ F) (op : ℝ → ℝ → ℝ) :
      Program n (k + 1) (insert (fun u v => op (x u v) (y u v)) F)

def cost {n : ℕ} (f : Vec n → Vec n) (k : ℕ) : Prop :=
  ∃ F, Program n k F ∧ ∀ i : Fin n, (fun u v => f (reading u v) i) ∈ F

/-- Online cost when the output coordinates are evaluated independently. -/
def separate {n : ℕ} (f : Vec n → Vec n) (t : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∃ F, Program n (t i) F ∧ (fun u v => f (reading u v) i) ∈ F

/-- The dense update can be beaten by an unbounded factor. Even arbitrary
nonlinear binary gates cannot improve on the optimum of 2n-2. -/
theorem main : ∀ (n : ℕ) (r : Fin n), 3 ≤ n →
    (∀ y : Vec n, sensor r (fun i => 2 * gain r y i) = y) ∧
    (∀ y : Vec n, ∀ i : Fin n, gain r y i =
      ∑ j, (if i ≠ r ∧ j = i then (2 : ℝ) else 1) * y j) ∧
    (∀ f : Vec n → Vec n, risk r (gain r) ≤ risk r f) ∧
    cost (gain r) (2 * n - 2) ∧
    (∀ f : Vec n → Vec n, risk r f ≤ risk r (gain r) →
      ∀ k : ℕ, cost f k → 2 * n - 2 ≤ k) ∧
    (∀ f : Vec n → Vec n, risk r f ≤ risk r (gain r) →
      ∀ t : Fin n → ℕ, separate f t → n * (n - 1) ≤ ∑ i, t i) ∧
    2 * n - 2 < n * (n - 1) := by
  sorry

end OMA.S_mo_425432
