import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Centered Lp maximal correlation and the quotient dual norm

Source: math-Student, https://mathoverflow.net/questions/202933 (14 April 2015).
Credit: @DanielSiwecki (AI-assisted).

For finite distributions with positive marginals and conjugate exponents
1<p,q<infinity, the centered duality asserted in the question requires a
correction. The dual norm of h on the mean-zero Lq subspace is the
L^p distance of h to the constant functions, by Hahn-Banach (or by
minimizing over constants and differentiating the pth power). Thus the
centered bilinear coefficient equals the supremum of that distance
for conditional expectations of centered functions in the Lp unit ball.
It is at most the conditional expectation operator norm on the
mean-zero subspace, with equality when p=q=2. Both coefficients are
between zero and one. We use closed unit balls to cover trivial spaces.
The distinction is strict even for X=Y with probabilities 1/3,2/3,
p=3 and q=3/2. Every centered function is proportional to (2,-1).
The centered coefficient is the second moment of this vector divided
by its Lp and Lq norms. Strict Holder inequality holds because the
absolute values are unequal and p differs from q. The conditional
expectation is the identity and its centered operator norm is one.
Hence even a nonconstant shared variable need not give coefficient one.
This corrects the premise of the question in the finite setting; it
 does not resolve the Gaussian case or the requested monotonicity.
Statement formalisation only; the formal proof remains a target.
-/

namespace OMA.S_mo_202933

abbrev Vec (n : Nat) := Fin n -> Real
abbrev Joint (n m : Nat) := Fin n -> Fin m -> Real

noncomputable def row (n m : Nat) (P : Joint n m) : Vec n :=
  fun i => Finset.univ.sum (fun j : Fin m => P i j)

noncomputable def col (n m : Nat) (P : Joint n m) : Vec m :=
  fun j => Finset.univ.sum (fun i : Fin n => P i j)

noncomputable def avg (n : Nat) (w f : Vec n) : Real :=
  Finset.univ.sum (fun i : Fin n => w i * f i)

noncomputable def lp (n : Nat) (w : Vec n) (p : Real) (f : Vec n) : Real :=
  Real.rpow (Finset.univ.sum (fun i : Fin n => w i * Real.rpow (abs (f i)) p)) (1/p)

def ball (n : Nat) (w : Vec n) (p : Real) (f : Vec n) : Prop :=
  avg n w f = 0 /\ lp n w p f <= 1

noncomputable def cond (n m : Nat) (P : Joint n m) (f : Vec n) : Vec m :=
  fun j => (Finset.univ.sum (fun i : Fin n => P i j * f i)) / col n m P j

noncomputable def bilinear (n m : Nat) (P : Joint n m) (f : Vec n) (g : Vec m) : Real :=
  Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin m => P i j * f i * g j))

noncomputable def rho (n m : Nat) (P : Joint n m) (p q : Real) : Real :=
  sSup {v : Real | exists (f : Vec n) (g : Vec m), ball n (row n m P) p f /\
    ball m (col n m P) q g /\ v = bilinear n m P f g}

noncomputable def opNorm (n m : Nat) (P : Joint n m) (p : Real) : Real :=
  sSup {v : Real | exists f : Vec n, ball n (row n m P) p f /\
    v = lp m (col n m P) p (cond n m P f)}

noncomputable def distConst (m : Nat) (w : Vec m) (p : Real) (h : Vec m) : Real :=
  sInf (Set.range (fun c : Real => lp m w p (fun j => h j-c)))

noncomputable def quotientNorm (n m : Nat) (P : Joint n m) (p : Real) : Real :=
  sSup {v : Real | exists f : Vec n, ball n (row n m P) p f /\
    v = distConst m (col n m P) p (cond n m P f)}

noncomputable def exampleLaw : Joint 2 2 := fun i j =>
  if i = j then (if i.val = 0 then 1/3 else 2/3) else 0

theorem main :
    (forall (n m : Nat) (P : Joint n m) (p q : Real),
      (forall i j, 0 <= P i j) -> Finset.univ.sum (row n m P) = 1 ->
      (forall i, 0 < row n m P i) -> (forall j, 0 < col n m P j) ->
      1 < p -> 1 < q -> 1/p+1/q=1 ->
      rho n m P p q = quotientNorm n m P p /\
      0 <= rho n m P p q /\ rho n m P p q <= opNorm n m P p /\ opNorm n m P p <= 1 /\
      (p=2 -> rho n m P p q = opNorm n m P p)) /\
    (rho 2 2 exampleLaw 3 (3/2) < 1 /\ opNorm 2 2 exampleLaw 3 = 1) := by
  sorry

end OMA.S_mo_202933