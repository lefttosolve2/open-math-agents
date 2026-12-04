import Mathlib

/-!
Victor S. Miller, "Certain subgroup of automorphism groups of binary codes" (2013).
Source: https://mathoverflow.net/questions/151567
Credit: @sarveshkapre

Count the pairs of permutations preserving a binary generator matrix. For the random
experiment, visit the columns in uniform random order and take the reduced row
echelon basis. Its pivot columns are precisely the rank increases. On these columns
each reduced row has a single 1, which characterizes the unordered reduced row basis
within the original row span. The experiment uses all column permutations, including
those whose first k columns are dependent. The Golay code here is the length-23
code in the source (automorphism group M23).
-/

namespace OMA.S_mo_151567

open scoped BigOperators
noncomputable section

abbrev Gen (k n : ℕ) := Matrix (Fin k) (Fin n) (ZMod 2)

def col {k n : ℕ} (M : Gen k n) (j : Fin n) : Fin k → ZMod 2 := fun i => M i j

def fixedOrder {k n : ℕ} (M : Gen k n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin n) =>
    ∀ i j, M (p.1 i) (p.2 j) = M i j)).card

def multiplicity {k n : ℕ} (M : Gen k n) (v : Fin k → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => col M j = v)).card

def fromMultiplicities {k n : ℕ} (M : Gen k n) : ℕ := by
  classical
  exact (∏ v : Fin k → ZMod 2, (multiplicity M v).factorial) *
    (Finset.univ.filter (fun s : Equiv.Perm (Fin k) =>
      ∀ v, multiplicity M (v ∘ s) = multiplicity M v)).card

def colSpan {k n : ℕ} (M : Gen k n) (T : Set (Fin n)) :=
  Submodule.span (ZMod 2) (col M '' T)

def pivots {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => col M j ∉ colSpan M {t | π.symm t < π.symm j}

def infoSets {k n : ℕ} (M : Gen k n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B => B.card = k ∧ colSpan M (B : Set (Fin n)) = ⊤

def basisOrder {k n : ℕ} (M : Gen k n) (B : Finset (Fin n)) : ℕ := by
  classical
  let rows : Set (Fin n → ZMod 2) := {w | w ∈ Submodule.span (ZMod 2) (Set.range M) ∧
    (B.filter fun j => w j = 1).card = 1}
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ w, w ∈ rows ↔ w ∘ σ ∈ rows)).card

/-- Number of orders respecting all fundamental-circuit precedence constraints. -/
def extensionCount {k n : ℕ} (M : Gen k n) (B : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∀ j ∉ B, ∀ b ∈ B, col M j ∉ colSpan M (↑(B.erase b) : Set (Fin n)) →
      π.symm b < π.symm j)).card

def frequency {k n : ℕ} (M : Gen k n) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    basisOrder M (pivots M π) = t)).card

/-- Row i is the i-th shift of x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1. -/
def golay : Gen 12 23 := fun i j =>
  if i.val ≤ j.val ∧ j.val - i.val ∈ ([0, 2, 4, 5, 6, 10, 11] : List ℕ) then 1 else 0

/-- The general histogram determines its maximum attained order and expectation.
For the Golay experiment the last clause gives the full law, including zero elsewhere. -/
theorem main :
    (∀ {k n : ℕ} (M : Gen k n), LinearIndependent (ZMod 2) M →
      fixedOrder M = fromMultiplicities M ∧
      ∀ t, frequency M t =
        ∑ B ∈ (infoSets M).filter (fun B => basisOrder M B = t), extensionCount M B) ∧
    (∀ t, (frequency golay t : ℚ) / (Nat.factorial 23 : ℚ) =
      if t = 20 then 957 / 1292 else if t = 60 then 2137 / 9044 else
      if t = 660 then 52 / 2261 else 0) := by sorry

end
end OMA.S_mo_151567
