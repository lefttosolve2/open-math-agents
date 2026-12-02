import Mathlib

namespace OMA.S_mo_366817
open Finset
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
def Pos {n : ℕ} (q : Vec n) := ∀ j, 0 < q j
def Simplex {n : ℕ} (q : Vec n) := (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

def objective {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n) (p : Vec m) : ℝ :=
  (∑ j, p j) - ∑ i, b i * Real.log (univ.inf' univ_nonempty (fun j => p j / V i j))

def Opt {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n) (p : Vec m) : Prop :=
  Pos p ∧ ∀ y, Pos y → objective V b p ≤ objective V b y

def spend {n m : ℕ} (E : Fin n → Vec m) (q : Vec m) : Vec n :=
  fun i => ∑ j, E i j * q j

def dist₁ {n : ℕ} (x y : Vec n) : ℝ := ∑ i, |x i-y i|

def val3 (i j : Fin 3) : ℝ := if i=j then 4/5 else 1/10
def end3 : Fin 3 → Vec 3 := ![![0,1,1],![1/2,0,0],![1/2,0,0]]
def unif : Vec 3 := fun _ => 1/3
def other : Vec 3 := ![2/3,1/6,1/6]

abbrev State (m : ℕ) := {x : PiLp 1 (fun _ : Fin m => ℝ) // Simplex x.ofLp}
def point {m : ℕ} (q : State m) : Vec m := q.val.ofLp

/-- Positive-preference, positive-endowment convergence together with a rate
depending only on the common lower bounds for the rows of E. -/
def PositiveCase : Prop := ∀ (n m : ℕ) [NeZero n] [NeZero m]
    (V E : Fin n → Vec m), (∀ i j, 0<V i j) → (∀ i j, 0<E i j) →
    (∀ j, ∑ i, E i j = 1) →
    ∃ F : State m → State m,
      (∀ q y, Opt V (spend E (point q)) y ↔ y=point (F q)) ∧
      (∀ h : Vec n, (∀ i, 0 ≤ h i) → (∀ i j, h i ≤ E i j) →
        ∀ q s, dist₁ (point (F q)) (point (F s)) ≤ (1-∑ i, h i)*dist₁ (point q) (point s)) ∧
      ∃ s, F s = s ∧ (∀ t, F t = t → t=s) ∧
        ∀ q, Filter.Tendsto (fun k : ℕ => F^[k] q) Filter.atTop (nhds s)

/-- A sufficient convergence and uniqueness condition for the exact minimization
update, and a three-good period-two orbit with the prescribed uniform start. -/
theorem main : PositiveCase ∧ unif ≠ other ∧
    (∀ p, Opt val3 (spend end3 unif) p ↔ p=other) ∧
    (∀ p, Opt val3 (spend end3 other) p ↔ p=unif) := by
  sorry

end
end OMA.S_mo_366817
