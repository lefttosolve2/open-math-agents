import Mathlib

/-!
# Number of solutions to x₁x₂ = x₃x₄ modulo n
Source: https://mathoverflow.net/questions/239503
Credit: @jaredwilder

READING CHOICES:
- The first explicit question is whether the source's prime-modulus asymptotic
  |B|/p + O(sqrt(|B|) log² p) remains valid with composite modulus n.
- The O constant is uniform over moduli and interval endpoints, as in the
  displayed prime-modulus estimate. C may be an arbitrary nonnegative real.
- Four intervals are contiguous integer intervals [a_i,b_i] with
  1 ≤ a_i < b_i ≤ n. This is the standard complete-representative regime
  of the cited theorem; full intervals [1,n] are admitted.
- Fin n is the residue system. Its representative 0 denotes the natural n;
  other residues r denote natural r. Thus each interval really is in [1,n].
- Counting is performed by residue fibers: for each r, multiply the number
  of (x₁,x₂) in its residue fiber by the number of (x₃,x₄) in its fiber and
  sum over r. This is exactly the number of congruent quadruples.
- The source also asks for extra pairwise-coprimality conditions on some
  potential solutions. Those are a separate strengthened existence request,
  not a hypothesis on the displayed FOUR-VARIABLE COUNTING FORMULA here.
- The asymptotic claim for composite moduli is stated as a universal finite
  constant C for all composite n≥4, including unbounded n.
-/

namespace OMA.S_mo_239503

def representative {n : ℕ} (x : Fin n) : ℕ :=
  if x.val = 0 then n else x.val

def intInterval (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => a ≤ representative x ∧ representative x ≤ b)

def residuePairs (n a b c d : ℕ) (r : Fin n) : ℕ :=
  (((intInterval n a b).product (intInterval n c d)).filter
    (fun xy => (xy.1.val * xy.2.val) % n = r.val)).card

/-- The exact number of solutions from four contiguous intervals,
    grouped by the common residue of the two products. -/
def solutionCount (n : ℕ) (I : Fin 4 → ℕ × ℕ) : ℕ :=
  ∑ r : Fin n,
    residuePairs n (I 0).1 (I 0).2 (I 1).1 (I 1).2 r *
    residuePairs n (I 2).1 (I 2).2 (I 3).1 (I 3).2 r

def boxCard (n : ℕ) (I : Fin 4 → ℕ × ℕ) : ℕ :=
  ∏ i : Fin 4, (intInterval n (I i).1 (I i).2).card

/-- The proposed extension of the Cochrane–Shi prime-modulus estimate to
    arbitrary composite moduli, with the same main term and error order. -/
theorem main :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 4 ≤ n → ¬ Nat.Prime n →
      ∀ I : Fin 4 → ℕ × ℕ,
        (∀ i, 1 ≤ (I i).1 ∧ (I i).1 < (I i).2 ∧ (I i).2 ≤ n) →
        |(solutionCount n I : ℝ) - (boxCard n I : ℝ) / n| ≤
          C * Real.sqrt (boxCard n I : ℝ) * (Real.log (n : ℝ))^2 := by
  sorry

end OMA.S_mo_239503
