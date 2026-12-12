import Mathlib

/-!
# Fuzzy layers from root distances in a finite directed graph

Source: https://mathoverflow.net/questions/254379 (Hans-Peter Stricker)
Credit: @asternberg

The question invites a precise overlap score. Compare the log moment generating
functions at +1 and −1. For a normal layer these are μ+σ²/2 and −μ+σ²/2.
Use the squared discrepancy of their half-difference and sum. Thus each node
has weight one, regardless of how many roots reach it. This compares two
statistics of a distribution, without claiming it is normally distributed.
Normal means may be real in [0,L]. Width zero denotes a point mass.

Only finite distances from roots enter a node's histogram. We assume every
node has at least one such root, precisely the domain where normalization is
defined. L may be any bound on the finite distances, including their maximum.
-/

namespace OMA.S_mo_254379

open Finset Real
noncomputable section

variable {n k : ℕ}

def walk (G : Fin n → Fin n → Prop) (x : Fin n) : ℕ → Fin n → Prop
  | 0, v => x = v
  | t+1, v => ∃ w, walk G x t w ∧ G w v

def roots (G : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun x => (∀ y, ¬ G y x) ∧ ∃ t, walk G x t v)

def depth (G : Fin n → Fin n → Prop) (v x : Fin n) : ℝ :=
  ((sInf {t : ℕ | walk G x t v} : ℕ) : ℝ)

def avg {ι : Type} (s : Finset ι) (x : ι → ℝ) := (∑ i ∈ s, x i) / s.card

def feature (G : Fin n → Fin n → Prop) (v : Fin n) : ℝ × ℝ :=
  let p := log (avg (roots G v) fun i => exp (depth G v i))
  let q := log (avg (roots G v) fun i => exp (-depth G v i))
  ((p-q)/2,p+q)

def valid (L : ℝ) (c : Fin k → ℝ × ℝ) : Prop :=
  ∀ j, 0 ≤ (c j).1 ∧ (c j).1 ≤ L ∧ 0 ≤ (c j).2

def cluster (a : Fin n → Fin k) (j : Fin k) := univ.filter fun v => a v = j

/-- The two parameters of a layer are its mean and standard deviation. -/
def fit (G : Fin n → Fin n → Prop) (a : Fin n → Fin k) (j : Fin k) : ℝ × ℝ :=
  (avg (cluster a j) (fun v => (feature G v).1),
    sqrt (avg (cluster a j) (fun v => (feature G v).2)))

def loss (G : Fin n → Fin n → Prop) (a : Fin n → Fin k) (c : Fin k → ℝ × ℝ) :=
  ∑ v, (((feature G v).1 - (c (a v)).1)^2 +
    ((feature G v).2 - (c (a v)).2^2)^2)

def strictLayers (G : Fin n → Fin n → Prop) : Prop :=
  ∀ v, ∃! d : ℝ, ∀ x ∈ roots G v, depth G v x = d

theorem main : ∀ (n : ℕ) (G : Fin n → Fin n → Prop) (L : ℝ),
    0 ≤ L → (∀ v, (roots G v).Nonempty) →
    (∀ v, ∀ x ∈ roots G v, depth G v x ≤ L) →
    (∀ (k : ℕ) (a : Fin n → Fin k), valid L (fit G a) ∧
      ∀ c, loss G a (fit G a) ≤ loss G a c) ∧
    (∀ k : ℕ, 0 < k → ∃ a : Fin n → Fin k, valid L (fit G a) ∧
      ∀ (b : Fin n → Fin k) (c : Fin k → ℝ × ℝ), loss G a (fit G a) ≤ loss G b c) ∧
    (strictLayers G ↔ ∃ (a : Fin n → Fin n) (c : Fin n → ℝ × ℝ), valid L c ∧
      (∀ j, (c j).2 = 0) ∧ loss G a c = 0) := by
  sorry

end
end OMA.S_mo_254379
