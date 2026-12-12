import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing theta functions of lattices in practice

Source: https://mathoverflow.net/questions/391926 (Justin Kulp)
Credit: @woud420

We take the computational questions in the sense of formal q-expansions.
A series is specified by its indexed terms. A bijection preserving exponent
and sign matches every coefficient, without a truncation or convergence
assumption. Products use independent indices, sums use disjoint unions.
Arbitrary weights can always be pulled back along the bijections. For a
character the sign factors, which need not be the case for an arbitrary
function on lattice points.

1A. In simple roots with arms (x,y), (u,v), (z) at c, give a direct signed
E₆ calculation. Record three times the exponent to allow q^(1/3).
Write A for the A₂ series and U for its restriction at τ/3 to pairs with
sum nonzero mod 3. The zero residue bijection below says U = A(τ/3) − A(τ)
in the unsigned case. Thus the dissection reads 4E = 4A³ + U³. The plus
inside f in the post cannot hold, since it gives constant term 3 instead
of 1. For the known unsigned decomposition see Ito et al., arXiv:1104.0765,
(2.10) and Appendix B. Here the explicit sign parameters give a product
formula for every parity character, directly from the six coordinates.
The final binary split evaluates all the A₂ factors by unary sums.
-/

namespace OMA.S_mo_391926

abbrev Hex := ℤ × ℤ
abbrev Root := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Triple := Hex × Hex × Hex

def hexQ (p : Hex) : ℤ := p.1^2 - p.1*p.2 + p.2^2

def rootQ : Root → ℤ
  | (c,x,y,u,v,z) => c^2 + hexQ (x,y) + hexQ (u,v) + z^2 - c*(x+u+z)

def res (p : Hex) : ℤ := (p.1+p.2) % 3

abbrev Off := {p : Hex // res p ≠ 0}
abbrev Four := Bool × Bool
abbrev Products := (Four × Triple) ⊕ (Off × Off × Off)

def dotH (s p : Hex) : ℤ := s.1*p.1 + s.2*p.2

def dotE : Root → Root → ℤ
  | (a,b,d,e,f,g), (c,x,y,u,v,z) => a*c + b*x + d*y + e*u + f*v + g*z

def factors : Root → Triple
  | (a,b,d,e,f,g) => ((b+d,b), (e+f,e), (a+d+f,g))

def twist (s : Hex) : Hex := (2*s.1+s.2, s.2-s.1)

def exponent : Products → ℤ
  | .inl (_,p,q,r) => 3*(hexQ p + hexQ q + hexQ r)
  | .inr (p,q,r) => hexQ p.val + hexQ q.val + hexQ r.val

def character (s : Triple) : Products → ℤ
  | .inl (_,p,q,r) =>
      dotH (twist s.1) p + dotH (twist s.2.1) q + dotH (twist s.2.2) r
  | .inr (p,q,r) => dotH s.1 p.val + dotH s.2.1 q.val + dotH s.2.2 r.val

def signedFormula : Prop :=
  (∃ h : Four × Root ≃ Products, ∀ b t,
    exponent (h (b,t)) = 3 * rootQ t ∧
    ∀ s, character (factors s) (h (b,t)) ≡ dotE s t [ZMOD 2]) ∧
  (∃ h : Hex ≃ {p : Hex // res p = 0}, ∀ p,
    hexQ (h p).val = 3 * hexQ p ∧ ∀ s, dotH s (h p).val = dotH (twist s) p) ∧
  (∃ h : (Bool × ℤ × ℤ) ≃ Hex, ∀ (b : Bool) (k l : ℤ),
    let i : ℤ := if b then 1 else 0
    hexQ (h (b,k,l)) = 3*k^2 + 3*k*i + i^2 + l^2 - i*l ∧
    ∀ s, dotH s (h (b,k,l)) = (2*s.1+s.2)*k + s.2*l + s.1*i)

/-- Question 2. The block is an ordinary square series on one arithmetic
progression, with a common monomial shift. Exponents here are multiplied
by 8A. Rational parameters reduce to integral ones by rescaling τ. -/
def unaryBlocks : Prop :=
  ∀ A B C : ℤ, 0 < A → ∃ h : ℤ ≃ {m : ℤ // m ≡ B [ZMOD 2*A]},
    ∀ k, 4*A*(A*k^2+B*k+C) = (h k).val^2 + 4*A*C - B^2

/-- The coefficient of q^(n/3) contributed by a single signed term. -/
def term (n e s : ℤ) : ℤ :=
  if e = n then (if s % 2 = 0 then 1 else -1) else 0

def coefficients : Prop :=
  ∀ n : ℤ, {t : Root | 3 * rootQ t = n}.Finite ∧ ∀ s : Root,
    4 * (∑' t : Root, term n (3 * rootQ t) (dotE s t)) =
      ∑' w : Products, term n (exponent w) (character (factors s) w)

/-- Question 1B in basis coordinates. Q is half the squared norm, integral
on an even lattice such as E₈ and its sublattices. L embeds a chosen
basis, w permits a shift. A single linear substitution H and finitely
many translates remove all cross terms. This gives an explicit version
of the general orthogonal-coset method in the reply on MathOverflow. -/
def latticeBlocks : Prop :=
  ∀ {M : Type} [AddCommGroup M] (Q : QuadraticMap ℤ M ℤ)
    (_ : Q.PosDef) (n : ℕ) (L : (Fin n → ℤ) →ₗ[ℤ] M) (_ : Function.Injective L),
    ∃ I : Type, Finite I ∧
      ∃ (e : (I × (Fin n → ℤ)) ≃ (Fin n → ℤ)) (H : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
        (a : Fin n → ℤ)
        (b : M → I → Fin n → ℤ) (c : M → I → ℤ),
        (∀ i z, e (i, z) = e (i, 0) + H z) ∧ (∀ j, 0 < a j) ∧ ∀ (w : M) (i : I) (z : Fin n → ℤ),
          Q (w + L (e (i, z))) = c w i + ∑ j, (a j * (z j) ^ 2 + b w i j * z j)

/-- For periodic signs the refinement makes the weight independent of
all the summation variables within each product of unary blocks. -/
def periodicBlocks : Prop :=
  ∀ {M R : Type} [AddCommGroup M] (Q : QuadraticMap ℤ M ℤ)
    (_ : Q.PosDef) (n : ℕ) (L : (Fin n → ℤ) →ₗ[ℤ] M) (_ : Function.Injective L)
    (p : ℕ) [NeZero p] (u : (Fin n → ℤ) → R) (_ : ∀ x y, u (x + (p : ℤ) • y) = u x),
    ∃ I : Type, Finite I ∧
      ∃ (e : (I × (Fin n → ℤ)) ≃ (Fin n → ℤ)) (H : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
        (a : Fin n → ℤ) (b : M → I → Fin n → ℤ) (c : M → I → ℤ) (s : I → R),
        (∀ i z, e (i, z) = e (i, 0) + (p : ℤ) • H z) ∧ (∀ j, 0 < a j) ∧
        (∀ i z, u (e (i, z)) = s i) ∧ ∀ (w : M) (i : I) (z : Fin n → ℤ),
          Q (w + L (e (i, z))) = c w i + ∑ j, (a j * (z j) ^ 2 + b w i j * z j)

theorem main : signedFormula ∧ coefficients ∧ latticeBlocks ∧ periodicBlocks ∧ unaryBlocks := by
  sorry

end OMA.S_mo_391926
