import Mathlib

/-!
# A212916: Number of standard Young tableaux of n cells and height <= 10.

Source: https://oeis.org/A212916
Credit: @Maticfu

The entry states the sequence in three equivalent ways. The conjecture is stated for the
general height bound `k` and then specialised here to `k = 10`:

  "Conjecture: generally (for tableaux with height <= k),
   a(n) ~ k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * prod(j=1..k,Gamma(j/2));
   set k=10 for this sequence."

For the sequence itself we use the characterization given in the same entry (it is stated as
a fact there, not as a conjecture):

  "Also the number of n-length words w over 10-ary alphabet {a1,a2,...,a10} such that for
   every prefix z of w we have #(z,a1) >= #(z,a2) >= ... >= #(z,a10)."

Reading "prefix" as "first `m` letters" and writing the letters as `0,...,k-1`, these are the
lattice (Yamanouchi) words on `k` letters; they are in bijection with the standard Young
tableaux with `n` cells and at most `k` rows, by recording in which row each box `1,2,...,n`
is inserted in the saturated chain of Young diagrams. So `a 10 n` below is the sequence.

Specialising the conjecture at `k = 10`: `prod (j in 1..10) Gamma (j/2) = (42525/32) * Pi^(5/2)`
and `k*(k-1)/4 = 45/2`, so the assertion `a(n) ~ 10^n/Pi^5 * (10/n)^(45/2) * (42525/32) * Pi^(5/2)`
is the same statement as

  a(n) ~ (42525/32) * 10^(n+45/2) / (Pi^(5/2) * n^(45/2)),

which is the form used below (`Pi^5` cancels against `Pi^(5/2)` because `(10/n)^(45/2)` carries
`10^(45/2)` and `n^(-45/2)`). This is also the form recorded in the entry's formula line.
-/

namespace OMA.S_oeis_a212916

open Finset
open scoped Topology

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

/-- The conjecture at `k = 10`: the number of standard Young tableaux with `n` cells and height
at most `10` is asymptotic to `k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * prod (j in 1..k) Gamma (j/2)`
at `k = 10`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a 10 n : ℝ) * Real.pi ^ (5 / 2 : ℝ) * (n : ℝ) ^ ((45 : ℝ) / 2)
        / ((42525 / 32 : ℝ) * (10 : ℝ) ^ ((n : ℝ) + (45 : ℝ) / 2)))
      Filter.atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a212916
