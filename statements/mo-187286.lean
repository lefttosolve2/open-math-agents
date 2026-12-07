import Mathlib

/-!
# A polynomial-time search for bounded splitting perturbations

Source: Turbo, https://mathoverflow.net/questions/187286
Formalization: @momiji555, assisted by codex (gpt-6.1-sol).

The polynomials f and g are fixed parameters; the source bounds running time
only in terms of the binary length of B. The finite machine and the constants
may depend on f and g, but not on B. Polynomial time in the length of the
explicit signed binary input below is equivalent to O(log^c |B|), with the
usual harmless adjustment at B = 0, 1, -1. A natural exponent and a constant
factor express the same polynomial-time class as a fixed real exponent.

Use Mathlib's deterministic Post-Turing machine, with five tape symbols and
finitely many states. A move or a write is one step. This model and ordinary
Turing machines define the same polynomial-time class. Blank is 0; the two
binary digits are 1 and 2; 3 separates integers; 4 marks a negative integer.
Bits are little endian. A successful output starts with 1 and lists all the
coefficients of h from degree zero through natDegree h. Failure is [2]. The
whole nonblank right-hand output is specified, as in Mathlib's TM0.eval.

The standard factorization reading of 'splits in Z[x]' is used: a constant
times a product of linear polynomials with integer coefficients. The linear
factors need not be monic; f and g in the question are not assumed monic.
There is no restriction to bounded degree, monic inputs, nonzero g, positive
B, or instances for which a valid h exists. Failure must be reported correctly.
-/

namespace OMA.S_mo_187286

open Polynomial

abbrev Symbol := Fin 5

def binaryDigits (n : ℕ) : List Symbol :=
  (Nat.digits 2 n).map (fun d => if d = 0 then 1 else 2)

def encodeInteger (z : ℤ) : List Symbol :=
  [if z < 0 then 4 else 3] ++ binaryDigits z.natAbs ++ [3]

def encodePolynomial (h : Polynomial ℤ) : List Symbol :=
  [1] ++ (List.range (h.natDegree + 1)).flatMap
    (fun i => encodeInteger (h.coeff i))

def SplitsOverIntegers (P : Polynomial ℤ) : Prop :=
  ∃ c : ℤ, ∃ factors : List (ℤ × ℤ),
    (∀ a ∈ factors, a.1 ≠ 0) ∧
    P = C c * (factors.map (fun a => C a.1 * X + C a.2)).prod

def ValidPerturbation (f g h : Polynomial ℤ) (B : ℤ) : Prop :=
  (∀ i : ℕ, (h.coeff i).natAbs ≤ B.natAbs) ∧
    (f + g * h).degree = f.degree ∧ SplitsOverIntegers (f + g * h)

def correctOutput (f g : Polynomial ℤ) (B : ℤ)
    (out : Turing.ListBlank Symbol) : Prop :=
  (∃ h : Polynomial ℤ, ValidPerturbation f g h B ∧
    out = Turing.ListBlank.mk (encodePolynomial h)) ∨
  ((¬ ∃ h : Polynomial ℤ, ValidPerturbation f g h B) ∧
    out = Turing.ListBlank.mk [2])

def advance {q : ℕ} (M : Turing.TM0.Machine Symbol (Fin (q + 1)))
    (c : Turing.TM0.Cfg Symbol (Fin (q + 1))) :
    Turing.TM0.Cfg Symbol (Fin (q + 1)) :=
  (Turing.TM0.step M c).getD c

def run {q : ℕ} (M : Turing.TM0.Machine Symbol (Fin (q + 1)))
    (t : ℕ) (input : List Symbol) : Turing.TM0.Cfg Symbol (Fin (q + 1)) :=
  (advance M)^[t] (Turing.TM0.init input)

theorem main :
    ∀ f g : Polynomial ℤ, g.degree < f.degree →
      ∃ q : ℕ, ∃ M : Turing.TM0.Machine Symbol (Fin (q + 1)),
        ∃ C k : ℕ, 0 < C ∧
          ∀ B : ℤ, ∃ t : ℕ, t ≤ C * (encodeInteger B).length ^ k ∧
            let c := run M t (encodeInteger B)
            Turing.TM0.step M c = none ∧ correctOutput f g B c.Tape.right₀ := by
  sorry

end OMA.S_mo_187286
