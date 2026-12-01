import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Bilinear exponential sums with rational polynomial phase

Source: https://mathoverflow.net/questions/509842
Credit: @pq321

Write the phase as P/q and reduce P modulo q. Consecutive summation
indices may start at arbitrary residues. For q=1 the sum is M*N.
-/

namespace OMA.S_mo_509842
noncomputable section
variable {q : ℕ} [NeZero q]

def frequencies {L : ℕ} (u : Fin L → ZMod q) (x : ZMod q) : ℝ :=
  ∑ i, if u i = x then 1 else 0

def meanAway (a : ZMod q → ℝ) : ℝ := ((∑ x, a x) - a 0) / ((q : ℝ) - 1)
def centered (a : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  if x = 0 then 0 else a x - meanAway a
def energy (a : ZMod q → ℝ) : ℝ := ∑ x, (centered a x)^2

def mainTerm (a b : ZMod q → ℝ) : ℝ :=
  a 0 * (∑ y, b y) + meanAway a * ((q : ℝ) * b 0 - ∑ y, b y)

def bilinearSum {M N : ℕ} (u : Fin M → ZMod q) (v : Fin N → ZMod q) : ℂ :=
  ∑ i, ∑ j, ZMod.stdAddChar (u i * v j)

theorem main (hq : 1 < q) (M N : ℕ) (startM startN : ZMod q) (P : Polynomial (ZMod q)) :
    let u := fun i : Fin M => startM + (i.val : ZMod q)
    let v := fun j : Fin N => P.eval (startN + (j.val : ZMod q))
    let a := frequencies u
    let b := frequencies v
    ‖bilinearSum u v - (mainTerm a b : ℂ)‖ ^ 2 ≤ q * energy a * energy b ∧
    ‖bilinearSum u v‖ ^ 2 ≤ q * (∑ x, a x ^ 2) * (∑ y, b y ^ 2) ∧
    (q.Prime → M ≤ q → N ≤ q → 0 < P.natDegree →
      ‖bilinearSum u v‖ ^ 2 ≤ (q : ℝ) * M * P.natDegree * N) := by
  sorry

end
end OMA.S_mo_509842
