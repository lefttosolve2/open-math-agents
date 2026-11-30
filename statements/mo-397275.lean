import Mathlib

/-!
# Discrete-time Feynman–Kac formula on a finite state space

Question 1 of PPR, Feynman-Kac formula for the GFF.
https://mathoverflow.net/questions/397275

Each step applies the free transition kernel with an exponential weight at
the departure state, as in the answer. The ordered product of these weighted
kernels sums over paths pinned at both endpoints. Dividing the path mass by
the free endpoint mass gives the conditional expectation when that mass is nonzero.
-/

open scoped BigOperators

namespace OMA.S_mo_397275

noncomputable section

def kernel {S : Type*} [Fintype S] (P : ℕ → Matrix S S ℝ) :
    ℕ → Matrix S S ℝ
  | 0 => P 0
  | n + 1 => P 0 * kernel (fun k => P (k + 1)) n

def pinned {S : Type*} {n : ℕ} (x y : S) (p : Fin n → S) :
    Fin (n + 2) → S :=
  Fin.cons x (Fin.snoc p y)

def step {S : Type*} (P : ℕ → Matrix S S ℝ) (V : S → ℝ) (dt : ℕ → ℝ)
    (k : ℕ) : Matrix S S ℝ :=
  fun x y => Real.exp (-(dt k * V x)) * P k x y

def pathMass {S : Type*} (P : ℕ → Matrix S S ℝ) {n : ℕ} (p : Fin (n + 2) → S) : ℝ :=
  ∏ i : Fin (n + 1), P i.val (p i.castSucc) (p i.succ)

def pathPotential {S : Type*} (V : S → ℝ) (dt : ℕ → ℝ) {n : ℕ}
    (p : Fin (n + 2) → S) : ℝ :=
  ∑ i : Fin (n + 1), dt i.val * V (p i.castSucc)

theorem main : ∀ {S : Type*} [Fintype S] (P : ℕ → Matrix S S ℝ)
    (V : S → ℝ) (dt : ℕ → ℝ) (n : ℕ) (x y : S),
    let weightedMass := ∑ p : Fin n → S,
      Real.exp (-(pathPotential V dt (pinned x y p))) * pathMass P (pinned x y p)
    let freeMass := ∑ p : Fin n → S, pathMass P (pinned x y p)
    kernel (step P V dt) n x y = weightedMass ∧
      (freeMass ≠ 0 →
        kernel (step P V dt) n x y / kernel P n x y = weightedMass / freeMass) := by
  sorry

end
end OMA.S_mo_397275
