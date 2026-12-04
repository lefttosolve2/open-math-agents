import Mathlib

/-!
# Continuity of the set of critical points of a Morse function when the function varies

Source: https://mathoverflow.net/questions/471592
Credit: @bufoproover

Let d be a positive integer, let f be a real-valued C² Morse function on the
closed cube [0,1]^d, and let (f_n), indexed by the natural numbers starting
at 0, be a sequence of real-valued C² functions on that cube. Assume that f_n
converges to f in W^{2,2}. Must Y_k(f_n) converge to Y_k(f) for indices
0 ≤ k ≤ d? The source expects a negative answer in general.

Derivatives are taken within the closed cube. A critical point is a point
of the cube, including its boundary, at which the full first derivative
vanishes. The Morse condition on f requires a nonsingular Hessian at every
such point. There is no Morse assumption on f_n. The Hessian index counts
strictly negative eigenvalues with multiplicity, even when the Hessian is
singular. Following the definition in terms of critical values, Y_k(g)
contains the values g(x) at critical points x of index k; repeated values
are counted only once.

For these C² functions, W^{2,2} convergence is expressed as L² convergence
of the derivatives of orders 0, 1, and 2 on the cube with Lebesgue measure.
Convergence of the critical-value sets means that, for every ε > 0, for
all sufficiently large n there is a bijection from Y_k(f) to Y_k(f_n)
whose matched values are all at distance less than ε. In particular, the
sets must eventually have equal cardinality.
-/

namespace OMA.S_mo_471592

open Filter MeasureTheory

abbrev Ambient (d : ℕ) := Fin d → ℝ

def cube (d : ℕ) : Set (Ambient d) :=
  Set.Icc 0 1

noncomputable def hessian {d : ℕ} (g : Ambient d → ℝ) (x : Ambient d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    iteratedFDerivWithin ℝ 2 g (cube d) x
      ![(Pi.single i 1 : Ambient d), (Pi.single j 1 : Ambient d)]

def IsMorseOnCube {d : ℕ} (g : Ambient d → ℝ) : Prop :=
  ∀ x ∈ cube d, fderivWithin ℝ g (cube d) x = 0 → (hessian g x).det ≠ 0

def Y {d : ℕ} (k : ℕ) (g : Ambient d → ℝ) : Set ℝ :=
  {y | ∃ x ∈ cube d, g x = y ∧ fderivWithin ℝ g (cube d) x = 0 ∧
    ∃ h : (hessian g x).IsHermitian,
      Nat.card {i : Fin d // h.eigenvalues i < 0} = k}

def SobolevConverges {d : ℕ} (fSeq : ℕ → Ambient d → ℝ)
    (f : Ambient d → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    Tendsto
      (fun n => eLpNorm
        (fun x => iteratedFDerivWithin ℝ j (fSeq n) (cube d) x -
          iteratedFDerivWithin ℝ j f (cube d) x)
        2 (volume.restrict (cube d)))
      atTop (nhds 0)

def ConvergesByMatching (s : ℕ → Set ℝ) (t : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ e : ↥t ≃ ↥(s n), ∀ x : ↥t, dist (↑(e x) : ℝ) (↑x : ℝ) < ε

theorem main :
    ¬ (∀ (d : ℕ) (k : Fin (d + 1)) (f : Ambient d → ℝ)
      (fSeq : ℕ → Ambient d → ℝ),
      0 < d →
      ContDiffOn ℝ 2 f (cube d) →
      IsMorseOnCube f →
      (∀ n, ContDiffOn ℝ 2 (fSeq n) (cube d)) →
      SobolevConverges fSeq f →
      ConvergesByMatching (fun n => Y k.val (fSeq n)) (Y k.val f)) := by
  sorry

end OMA.S_mo_471592
