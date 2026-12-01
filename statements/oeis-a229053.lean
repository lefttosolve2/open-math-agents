import Mathlib

/-!
# A229053: Number of standard Young tableaux of n cells and height <= 11.

Source: https://oeis.org/A229053
Credit: @Maticfu

The entry states the sequence in three equivalent ways and records the conjecture for a general
height bound `k`, to be specialised at `k = 11` here:

  "Conjecture: a(n) ~ k^n/Pi^(k/2)*(k/n)^(k*(k-1)/4) * prod(j=1,k,Gamma(j/2))."

For the sequence itself we use the characterization the entry states as a fact (it is not part of
the conjecture):

  "Also the number of n-length words w over 11-ary alphabet {a1,a2,...,a11} such that for every
   prefix z of w we have #(z,a1) >= #(z,a2) >= ... >= #(z,a11)."

Reading "prefix" as "first `m` letters" and writing the letters as `0,...,k-1`, these are the
lattice (Yamanouchi) words on `k` letters; they are in bijection with the standard Young tableaux
with `n` cells and at most `k` rows, by recording the row in which each box `1,2,...,n` is
inserted in the saturated chain of Young diagrams. So `a 11 n` below is the sequence.

The conjecture at `k = 11` is stated below in the ratio form `a(n)/R(n) -> 1` with

  R(n) = k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * prod (j in 1..k) Gamma (j/2),  k = 11,

cleared of the division by `(k/n)^(...)`: `a(n) * Pi^(k/2) * (n/k)^(k*(k-1)/4) / (k^n * prod ...)`
tends to `1`, which is the same assertion.
-/

namespace OMA.S_oeis_a229053

open Finset
open scoped Topology BigOperators

/-- `counts w m i` is the number of letters equal to `i` among the first `m` letters of `w`. -/
def counts {n k : ℕ} (w : Fin n → Fin k) (m : ℕ) (i : Fin k) : ℕ :=
  (univ.filter fun t : Fin n => (t : ℕ) < m ∧ w t = i).card

/-- `w` is a lattice (Yamanouchi) word: in every prefix the letter counts are non-increasing. -/
def IsLatticeWord {n k : ℕ} (w : Fin n → Fin k) : Prop :=
  ∀ m ∈ range (n + 1), ∀ i j : Fin k, i ≤ j → counts w m j ≤ counts w m i

instance {n k : ℕ} (w : Fin n → Fin k) : Decidable (IsLatticeWord w) := by
  unfold IsLatticeWord
  infer_instance

/-- `a k n` is the number of `n`-letter lattice words on a `k`-letter alphabet, that is, the
number of standard Young tableaux with `n` cells and at most `k` rows. -/
def a (k n : ℕ) : ℕ := Fintype.card { w : Fin n → Fin k // IsLatticeWord w }

/-- The conjecture at `k = 11`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a 11 n : ℝ) * Real.pi ^ ((11 : ℝ) / 2) * ((n : ℝ) / 11) ^ ((11 : ℝ) * 10 / 4)
        / ((11 : ℝ) ^ (n : ℝ) * ∏ j ∈ (Finset.Icc 1 11 : Finset ℕ), Real.Gamma ((j : ℝ) / 2)))
      Filter.atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a229053
