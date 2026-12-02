import Mathlib

/-! Mathias, “Edit distance vs. canonical adjacency matrix distance”, MathOverflow 221066.
https://mathoverflow.net/questions/221066

A graph is a Boolean vector indexed by unordered vertex pairs. Hamming distance
counts each changed edge once, as does half the entrywise matrix distance. A
selector may depend on the input graph, so the statements apply to the output
of any deterministic canonical vertex labeling. The original question does not
fix a law. The first clause computes the gap for every joint law by summing
threshold events. The remaining clauses concern two independent uniform graphs.
-/

noncomputable section
namespace OMA.S_mo_221066
open Finset
open scoped Classical

abbrev Bits (E : Type*) := E → Bool

def mean {α : Type*} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α

def sign (b : Bool) : ℝ := if b then 1 else -1

def bias {E : Type*} [Fintype E] [DecidableEq E] (C : Bits E → Bits E) (i : E) :=
  mean (fun x => sign (C x i))

def hamming {E : Type*} [Fintype E] (x y : Bits E) : ℝ :=
  ∑ i, if x i = y i then 0 else 1

def best {E Γ : Type*} [Fintype E] [Fintype Γ] [Nonempty Γ] (π : Γ → Equiv.Perm E)
    (x y : Bits E) : ℝ := univ.inf' univ_nonempty (fun g => hamming (fun i => x (π g i)) y)

abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

abbrev Graph (n : ℕ) := Bits (Edge n)

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) :=
  σ.finsetCongr.subtypeEquiv (fun _ => by simp)

def distance {n : ℕ} (x y : Graph n) := best relabel x y

def expectation {n : ℕ} (f : Graph n → Graph n → ℝ) := mean (fun x => mean (f x))

def expectedGap {n : ℕ} (C : Graph n → Graph n) :=
  expectation (fun x y => hamming (C x) (C y)) - expectation (n:=n) distance

def orbitBall {n : ℕ} (x : Graph n) (r : ℕ) : Finset (Graph n) :=
  univ.filter (fun y => ∃ g : Equiv.Perm (Fin n), hamming (fun i => x (relabel g i)) y ≤ (r : ℝ))

def layer {n : ℕ} (C : Graph n → Graph n) (r : ℕ) (x y : Graph n) : Prop :=
  y ∈ orbitBall x r ∧ (r : ℝ) < hamming (C x) (C y)

def weighted {n : ℕ} (w : Graph n → Graph n → ℝ) (f : Graph n → Graph n → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * f x y

theorem main : ∀ (n : ℕ) (C : Graph n → Graph n),
    (∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i)) →
    (∀ w : Graph n → Graph n → ℝ,
      weighted w (fun x y => hamming (C x) (C y) - distance x y) =
        ∑ r ∈ range (n.choose 2), weighted w (fun x y => if layer C r x y then 1 else 0)) ∧
    let N : ℝ := n.choose 2
    let H := Real.log (n.factorial : ℝ)
    0 ≤ expectedGap C ∧ expectedGap C ≤ Real.sqrt (N*H/2) ∧
    N/2 - expectation (n:=n) distance - H ≤ expectedGap C ∧
    expectedGap C = N/2 - expectation (n:=n) distance - (∑ i, (bias C i)^2)/2 := by
  sorry

end OMA.S_mo_221066
