import Mathlib

/-!
# Walsh-Hadamard phase retrieval with binary alphabet: existence of a polynomial algorithm

Source: https://mathoverflow.net/questions/512654
Credit: @bufoproover

Let m be a nonnegative integer and let M = 2^m. Draw x from the i.i.d.
Rademacher model with the source's normalization x(0) = +1: condition on
that coordinate being +1, leaving all other coordinates independent and
uniform on {-1, +1}. For k = 0, ..., M - 1, the unnormalized
Walsh-Hadamard coefficient is the sum over t = 0, ..., M - 1 of
x(t) times (-1) raised to the bitwise inner product of k and t. This
inner product is taken modulo two on the m binary digits, numbered from
the least significant digit starting at zero. The observation S(k) is
the sign of that coefficient, with the sign of zero defined to be +1.

Is there a single classical polynomial-time algorithm, with running
time polynomial in M, that reconstructs x from S alone with probability
tending to 1 as M tends to infinity through powers of two? Success means
recovering every entry of the original normalized x, not merely finding
a vector consistent with S. The algorithm is modeled by a deterministic
finite Turing machine. Its input and output words list coordinates in
increasing index order, using true for +1 and false for -1, with no
separate input for m. Success probability is the fraction of normalized
vectors recovered exactly.
-/

namespace OMA.S_mo_512654

open scoped BigOperators

def indexBits {m : ℕ} (k : Fin (2 ^ m)) (i : Fin m) : ZMod 2 :=
  if Nat.testBit k.val i.val then 1 else 0

noncomputable def walshEntry {m : ℕ} (k t : Fin (2 ^ m)) : ℤ :=
  let parity : ZMod 2 := ∑ i : Fin m, indexBits k i * indexBits t i
  (-1 : ℤ) ^ parity.val

noncomputable def walshTransform {m : ℕ} (x : Fin (2 ^ m) → Bool)
    (k : Fin (2 ^ m)) : ℤ :=
  ∑ t : Fin (2 ^ m), (if x t then (1 : ℤ) else -1) * walshEntry k t

noncomputable def signWord {m : ℕ} (x : Fin (2 ^ m) → Bool) : List Bool :=
  List.ofFn (fun k : Fin (2 ^ m) => decide (0 ≤ walshTransform x k))

noncomputable def successProbability (decode : List Bool → List Bool) (m : ℕ) : ℝ := by
  classical
  let zeroIndex : Fin (2 ^ m) := ⟨0, by positivity⟩
  let inputs := (Finset.univ : Finset (Fin (2 ^ m) → Bool)).filter
    (fun x => x zeroIndex = true)
  exact ((inputs.filter (fun x => decode (signWord x) = List.ofFn x)).card : ℝ) /
    (inputs.card : ℝ)

theorem main :
    ∃ decode : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime
        (id : List Bool → List Bool) (id : List Bool → List Bool) decode) ∧
      Filter.Tendsto (successProbability decode) Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_512654
