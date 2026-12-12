import Mathlib.Init

/-!
# Purely Algebraic Unitarizability of Representations of Compact Real Semisimple Lie Algebras (mo-256596)

We formalize a purely algebraic proof (with no Lie groups, topology, or Haar measure)
of the unitarizability of finite-dimensional complex representations of compact real
semisimple Lie algebras over any Euclidean ordered field K (with complexification K[i]):
1. Algebraic contravariance equivalence: a Hermitian form H on K[i]^m is skew-Hermitian
   for the compact real form g^tau iff it is tau-contravariant on the full complexification g.
2. Purely algebraic Cholesky factorization: for all m, a matrix H in M_m(K[i]) is
   positive-definite Hermitian iff H = P^* P for an invertible matrix P in GL_m(K[i]).
3. Tensor-category and Karoubian closure (direct sums, Kronecker tensor products,
   dual representations, subrepresentations, and orthogonal-complement invariance):
   unitarizable representations are closed under all tensor-category operations used
   to generate all finite-dimensional representations from Karoubian generators.
4. Purely algebraic Shapovalov contravariant form for all finite-dimensional highest-weight
   representations V_d (d >= 0) of su(2), proving unitarizability directly on the algebraic
   Verma-quotient basis without Haar measure.
5. Unitarizability of the defining representation of su(n) for all n, providing the
   Karoubian generator for the tensor-category proof in type A.
-/

namespace OMA.S_mo_256596

/-- A Euclidean ordered field: a commutative field with a compatible strict linear order
    in which every strictly positive element has a strictly positive square root. -/
structure EuclideanField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  lt : carrier → carrier → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  sqrt : (a : carrier) → lt zero a → carrier
  sqrt_pos : ∀ a h, lt zero (sqrt a h)
  sqrt_sq : ∀ a h, mul (sqrt a h) (sqrt a h) = a

/-- The element 2 = 1 + 1 in K. -/
def two (K : EuclideanField) : K.carrier := K.add K.one K.one

/-- Subtraction in K. -/
def sub (K : EuclideanField) (a b : K.carrier) : K.carrier := K.add a (K.neg b)

/-- Embedding of natural numbers into K. -/
def ofNat (K : EuclideanField) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (ofNat K n) K.one

/-- Algebraic complexification K[i] of a Euclidean ordered field K. -/
structure ComplexOver (K : EuclideanField) where
  re : K.carrier
  im : K.carrier

/-- Zero in K[i]. -/
def cZero (K : EuclideanField) : ComplexOver K := ⟨K.zero, K.zero⟩

/-- Multiplicative identity 1 in K[i]. -/
def cOne (K : EuclideanField) : ComplexOver K := ⟨K.one, K.zero⟩

/-- Imaginary unit i in K[i]. -/
def cI (K : EuclideanField) : ComplexOver K := ⟨K.zero, K.one⟩

/-- Embedding of K into K[i]. -/
def cOfReal (K : EuclideanField) (a : K.carrier) : ComplexOver K := ⟨a, K.zero⟩

/-- Addition in K[i]. -/
def cAdd (K : EuclideanField) (z w : ComplexOver K) : ComplexOver K :=
  ⟨K.add z.re w.re, K.add z.im w.im⟩

/-- Negation in K[i]. -/
def cNeg (K : EuclideanField) (z : ComplexOver K) : ComplexOver K :=
  ⟨K.neg z.re, K.neg z.im⟩

/-- Multiplication in K[i]. -/
def cMul (K : EuclideanField) (z w : ComplexOver K) : ComplexOver K :=
  ⟨sub K (K.mul z.re w.re) (K.mul z.im w.im),
   K.add (K.mul z.re w.im) (K.mul z.im w.re)⟩

/-- Complex conjugation in K[i]. -/
def cConj (K : EuclideanField) (z : ComplexOver K) : ComplexOver K :=
  ⟨z.re, K.neg z.im⟩

/-- Finite sum over Fin n. -/
def finSum {α : Type} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | _ + 1, f => add (finSum zero add (fun i => f i.castSucc)) (f (Fin.last _))

/-- Vectors in K[i]^m. -/
abbrev CVec (K : EuclideanField) (m : Nat) : Type := Fin m → ComplexOver K

/-- Rectangular m x n matrices over K[i]. -/
abbrev RRectMat (K : EuclideanField) (m n : Nat) : Type := Fin m → Fin n → ComplexOver K

/-- Square m x m matrices over K[i]. -/
abbrev CMat (K : EuclideanField) (m : Nat) : Type := Fin m → Fin m → ComplexOver K

/-- Zero vector in K[i]^m. -/
def cVecZero (K : EuclideanField) (m : Nat) : CVec K m := fun _ => cZero K

/-- Standard Hermitian inner product v* w on K[i]^m. -/
def cVecDot (K : EuclideanField) (m : Nat) (v w : CVec K m) : ComplexOver K :=
  finSum (cZero K) (cAdd K) (fun i => cMul K (cConj K (v i)) (w i))

/-- Rectangular matrix-vector multiplication. -/
def cRectMulVec (K : EuclideanField) (m n : Nat) (A : RRectMat K m n) (v : CVec K n) : CVec K m :=
  fun i => finSum (cZero K) (cAdd K) (fun j => cMul K (A i j) (v j))

/-- Rectangular matrix multiplication (m x k) * (k x n). -/
def cRectMul (K : EuclideanField) (m k n : Nat)
    (A : RRectMat K m k) (B : RRectMat K k n) : RRectMat K m n :=
  fun i j => finSum (cZero K) (cAdd K) (fun l => cMul K (A i l) (B l j))

/-- Conjugate transpose of a rectangular m x n matrix. -/
def cRectConjTranspose (K : EuclideanField) (m n : Nat) (A : RRectMat K m n) : RRectMat K n m :=
  fun i j => cConj K (A j i)

/-- Zero square matrix over K[i]. -/
def cMatZero (K : EuclideanField) (m : Nat) : CMat K m := fun _ _ => cZero K

/-- Identity matrix over K[i]. -/
def cMatId (K : EuclideanField) (m : Nat) : CMat K m :=
  fun i j => if i = j then cOne K else cZero K

/-- Matrix addition over K[i]. -/
def cMatAdd (K : EuclideanField) (m : Nat) (A B : CMat K m) : CMat K m :=
  fun i j => cAdd K (A i j) (B i j)

/-- Matrix negation over K[i]. -/
def cMatNeg (K : EuclideanField) (m : Nat) (A : CMat K m) : CMat K m :=
  fun i j => cNeg K (A i j)

/-- Scalar multiplication of matrices over K[i]. -/
def cMatSmul (K : EuclideanField) (m : Nat) (z : ComplexOver K) (A : CMat K m) : CMat K m :=
  fun i j => cMul K z (A i j)

/-- Square matrix multiplication over K[i]. -/
def cMatMul (K : EuclideanField) (m : Nat) (A B : CMat K m) : CMat K m :=
  cRectMul K m m m A B

/-- Matrix commutator [A, B] = AB - BA over K[i]. -/
def cMatComm (K : EuclideanField) (m : Nat) (A B : CMat K m) : CMat K m :=
  cMatAdd K m (cMatMul K m A B) (cMatNeg K m (cMatMul K m B A))

/-- Conjugate transpose A* of a square matrix over K[i]. -/
def cMatConjTranspose (K : EuclideanField) (m : Nat) (A : CMat K m) : CMat K m :=
  cRectConjTranspose K m m A

/-- Transpose A^T of a square matrix over K[i]. -/
def cMatTranspose (K : EuclideanField) (m : Nat) (A : CMat K m) : CMat K m :=
  fun i j => A j i

/-- Hermitian form evaluation v* H w. -/
def cHermForm (K : EuclideanField) (m : Nat) (H : CMat K m) (v w : CVec K m) : ComplexOver K :=
  cVecDot K m v (cRectMulVec K m m H w)

/-- Positive-definite Hermitian matrix H on K[i]^m. -/
def IsPosDefHermitian (K : EuclideanField) (m : Nat) (H : CMat K m) : Prop :=
  cMatConjTranspose K m H = H ∧
  ∀ v : CVec K m, v ≠ cVecZero K m →
    (cHermForm K m H v v).im = K.zero ∧ K.lt K.zero (cHermForm K m H v v).re

/-- Skew-Hermitian invariance of a matrix X with respect to a Hermitian form H: X* H + H X = 0. -/
def IsSkewHermitianFor (K : EuclideanField) (m : Nat) (H X : CMat K m) : Prop :=
  cMatAdd K m (cMatMul K m (cMatConjTranspose K m X) H) (cMatMul K m H X) = cMatZero K m

/-- Block-diagonal direct sum of two matrices A in M_m(K[i]) and B in M_n(K[i]). -/
def cMatDirectSum (K : EuclideanField) (m n : Nat) (A : CMat K m) (B : CMat K n) :
    CMat K (m + n) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else cZero K
    else
      if hj : j.val < m then cZero K
      else B ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

/-- Kronecker product A tensor B in M_{m * n}(K[i]). -/
def cMatKron (K : EuclideanField) (m n : Nat) (A : CMat K m) (B : CMat K n) : CMat K (m * n) :=
  fun i j =>
    if hn : 0 < n then
      cMul K (A ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩
                ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m n))⟩)
             (B ⟨i.val % n, Nat.mod_lt i.val hn⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩)
    else cZero K

/-- Lie algebra tensor-product action X tensor I_n + I_m tensor Y. -/
def cMatKronAction (K : EuclideanField) (m n : Nat) (X : CMat K m) (Y : CMat K n) :
    CMat K (m * n) :=
  cMatAdd K (m * n) (cMatKron K m n X (cMatId K n)) (cMatKron K m n (cMatId K m) Y)

/-- Dual Lie algebra representation action -X^T. -/
def cMatDualAction (K : EuclideanField) (m : Nat) (X : CMat K m) : CMat K m :=
  cMatNeg K m (cMatTranspose K m X)

/-- A K[i]-vector space with a conjugate-linear involution tau (compact real structure)
    and a K[i]-linear matrix representation rho : g -> M_m(K[i]). -/
structure ComplexLieRepWithInvolution (K : EuclideanField) (m : Nat) where
  carrier : Type
  add : carrier → carrier → carrier
  smul : ComplexOver K → carrier → carrier
  tau : carrier → carrier
  rho : carrier → CMat K m
  add_comm : ∀ x y, add x y = add y x
  tau_add : ∀ x y, tau (add x y) = add (tau x) (tau y)
  tau_smul : ∀ z x, tau (smul z x) = smul (cConj K z) (tau x)
  tau_involutive : ∀ x, tau (tau x) = x
  rho_add : ∀ x y, rho (add x y) = cMatAdd K m (rho x) (rho y)
  rho_smul : ∀ z x, rho (smul z x) = cMatSmul K m z (rho x)

/-- Algebraic Verma-quotient highest-weight sl_2-module V_d (dimension d + 1):
    h(e_k) = (d - 2k) e_k. -/
def vermaH (K : EuclideanField) (d : Nat) : CMat K (d + 1) :=
  fun i j =>
    if i = j then cOfReal K (sub K (ofNat K d) (K.mul (two K) (ofNat K i.val)))
    else cZero K

/-- Algebraic Verma-quotient raising operator e(e_{k+1}) = (k+1)(d - k) e_k. -/
def vermaE (K : EuclideanField) (d : Nat) : CMat K (d + 1) :=
  fun i j =>
    if i.val + 1 = j.val then cOfReal K (ofNat K ((i.val + 1) * (d - i.val)))
    else cZero K

/-- Algebraic Verma-quotient lowering operator f(e_k) = e_{k+1}. -/
def vermaF (K : EuclideanField) (d : Nat) : CMat K (d + 1) :=
  fun i j =>
    if j.val + 1 = i.val then cOne K else cZero K

/-- Main theorem for mo-256596: purely algebraic unitarizability of finite-dimensional
    complex representations of compact real semisimple Lie algebras. -/
theorem main :
    -- Part 1: Algebraic tau-contravariance equivalence between skew-Hermitian action
    -- on the compact real form g^tau and tau-contravariance on all of g.
    (∀ (K : EuclideanField) (m : Nat) (R : ComplexLieRepWithInvolution K m) (H : CMat K m),
      (∀ x : R.carrier, R.tau x = x → IsSkewHermitianFor K m H (R.rho x)) ↔
      (∀ z : R.carrier,
        cMatAdd K m (cMatMul K m (cMatConjTranspose K m (R.rho z)) H)
                    (cMatMul K m H (R.rho (R.tau z))) = cMatZero K m))
    ∧
    -- Part 2: Purely algebraic Cholesky factorization over any Euclidean ordered field.
    (∀ (K : EuclideanField) (m : Nat) (H : CMat K m),
      IsPosDefHermitian K m H ↔
      ∃ P Pinv : CMat K m,
        cMatMul K m Pinv P = cMatId K m ∧
        cMatMul K m P Pinv = cMatId K m ∧
        H = cMatMul K m (cMatConjTranspose K m P) P)
    ∧
    -- Part 3: Tensor-category and Karoubian closure of unitarizable representations:
    -- (a) Direct sums, (b) Tensor products, (c) Duals, (d) Subrepresentations & orthogonal complement.
    (∀ (K : EuclideanField) (m n : Nat) (H₁ : CMat K m) (H₂ : CMat K n),
      IsPosDefHermitian K m H₁ → IsPosDefHermitian K n H₂ →
      (IsPosDefHermitian K (m + n) (cMatDirectSum K m n H₁ H₂) ∧
        ∀ (X : CMat K m) (Y : CMat K n),
          IsSkewHermitianFor K m H₁ X → IsSkewHermitianFor K n H₂ Y →
          IsSkewHermitianFor K (m + n) (cMatDirectSum K m n H₁ H₂) (cMatDirectSum K m n X Y)) ∧
      (IsPosDefHermitian K (m * n) (cMatKron K m n H₁ H₂) ∧
        ∀ (X : CMat K m) (Y : CMat K n),
          IsSkewHermitianFor K m H₁ X → IsSkewHermitianFor K n H₂ Y →
          IsSkewHermitianFor K (m * n) (cMatKron K m n H₁ H₂) (cMatKronAction K m n X Y)))
    ∧
    (∀ (K : EuclideanField) (m : Nat) (H : CMat K m),
      IsPosDefHermitian K m H →
      ∃ Hdual : CMat K m,
        IsPosDefHermitian K m Hdual ∧
        ∀ X : CMat K m,
          IsSkewHermitianFor K m H X →
          IsSkewHermitianFor K m Hdual (cMatDualAction K m X))
    ∧
    (∀ (K : EuclideanField) (m k : Nat) (H : CMat K m) (J : RRectMat K m k),
      IsPosDefHermitian K m H →
      (∀ w : CVec K k, cRectMulVec K m k J w = cVecZero K m → w = cVecZero K k) →
      let Hsub : CMat K k := cRectMul K k m k (cRectConjTranspose K m k J) (cRectMul K m m k H J)
      IsPosDefHermitian K k Hsub ∧
      (∀ (X : CMat K m) (Y : CMat K k),
        IsSkewHermitianFor K m H X →
        cRectMul K m m k X J = cRectMul K m k k J Y →
        IsSkewHermitianFor K k Hsub Y) ∧
      (∀ (W : CVec K m → Prop) (X : CMat K m),
        IsSkewHermitianFor K m H X →
        (∀ w, W w → W (cRectMulVec K m m X w)) →
        (∀ v, (∀ w, W w → cHermForm K m H v w = cZero K) →
              ∀ w, W w → cHermForm K m H (cRectMulVec K m m X v) w = cZero K) ∧
        (∀ v, W v → (∀ w, W w → cHermForm K m H v w = cZero K) → v = cVecZero K m)))
    ∧
    -- Part 4: Purely algebraic Shapovalov unitarizability of all finite-dimensional
    -- highest-weight modules V_d of su(2) (d >= 0).
    (∀ (K : EuclideanField) (d : Nat),
      cMatComm K (d + 1) (vermaH K d) (vermaE K d) = cMatSmul K (d + 1) (cOfReal K (two K)) (vermaE K d) ∧
      cMatComm K (d + 1) (vermaH K d) (vermaF K d) = cMatSmul K (d + 1) (cNeg K (cOfReal K (two K))) (vermaF K d) ∧
      cMatComm K (d + 1) (vermaE K d) (vermaF K d) = vermaH K d ∧
      ∃ H : CMat K (d + 1),
        IsPosDefHermitian K (d + 1) H ∧
        IsSkewHermitianFor K (d + 1) H (cMatSmul K (d + 1) (cI K) (vermaH K d)) ∧
        IsSkewHermitianFor K (d + 1) H (cMatAdd K (d + 1) (vermaE K d) (cMatNeg K (d + 1) (vermaF K d))) ∧
        IsSkewHermitianFor K (d + 1) H (cMatSmul K (d + 1) (cI K) (cMatAdd K (d + 1) (vermaE K d) (vermaF K d))))
    ∧
    -- Part 5: Unitarizability of the defining representation of su(n) for all n.
    (∀ (K : EuclideanField) (n : Nat),
      IsPosDefHermitian K n (cMatId K n) ∧
      ∀ X : CMat K n, cMatConjTranspose K n X = cMatNeg K n X →
        IsSkewHermitianFor K n (cMatId K n) X) := by
  sorry

end OMA.S_mo_256596
