import Mathlib

-- Credit: @tempico

/-!
# mo-148677: is each z_i a linear combination of the outer-product entries D_{i,j}?

Source: https://mathoverflow.net/questions/148677 (Bill Bradley, Nov 12 2013, CC BY-SA 3.0),
mirrored at https://lefttosolve.com/api/problems/mo-148677. The thread has no answers.

The question. Fix a field F, vectors a, b in F^n, and an invertible matrix G in F^{n×n}.
Let c in F^n be the pointwise product, c_i = a_i b_i, and let x = Ga, y = Gb, z = Gc. Let
D be the outer product of x and y, that is D_{i,j} = x_i y_j. Can the z_i be expressed as
linear combinations of the D_{i,j}? The context is multiplicatively homomorphic
error-correcting codes: every linear code is additively homomorphic, some are also
multiplicatively homomorphic in the sense above with G the generator matrix, and for
non-systematic Reed-Solomon codes each z_i is a sum of shifted diagonals of D (the
familiar fact that time-domain convolution becomes pointwise multiplication in the
frequency domain); the square-matrix shape is the rate-1 case, which the author argues
suffices for the general question.

FORMALIZATION NOTES.

* Pinning the coefficients. Read with coefficients free to depend on the message pair
(a, b), the question is trivially true and carries no content: if some entry D_{i,j} is
nonzero then every scalar is a multiple of that entry, while if D = 0 then x = 0 or
y = 0, hence (invertibility of G) a = 0 or b = 0, hence c = 0 and z = 0, so zero
coefficients work. The reading that carries the phenomenon - the only one compatible
with the coding context, where the evaluator computing z from x and y knows the code G
but not the messages - is that a single coefficient array, depending on G alone, works
for every message pair. We formalize that reading: the array L is chosen before a and b.

* The statement is the positive form of the source question, as the catalog sketch
(each z_i a linear functional of the outer-product matrix) already indicates, and it is
a theorem: a canonical witness is L k i j = ∑ p, G' p i * G k p * G' p j for a
two-sided inverse G' of G, that is, the coefficient matrix M_k = (G')ᵀ * diag(g_k) * G'
with g_k the k-th row of G. Then the combination ∑ i j, L k i j * x i * y j equals
xᵀ M_k y = aᵀ diag(g_k) b = ∑ p, G k p * a p * b p = z k, since G' x = a and G' y = b.

* Linear combination means: coefficients in F, one coefficient L k i j per entry
D_{i,j}, all n² entries eligible, each output coordinate k with its own array. Since
the index type is finite this is the same data as an F-linear functional
Matrix ι ι F →ₗ[F] F applied to D, one functional per coordinate; the per-coordinate
form matches the source, where in the Reed-Solomon case each z_i uses its own shifted
diagonals of D.

* Invertibility is stated as IsUnit G.det: over a field a square matrix is invertible
exactly when its determinant is a unit. The hypothesis is load-bearing (second
degenerate case below) but not necessary: a singular G can also admit an array, e.g.
G = diag(1, 0) at n = 2 has z_1 = a_1 b_1 = D_{1,1} and z_2 = 0. The source asks only
about the invertible case, so we state the sufficiency it asks for, not a
characterization (the iff with invertibility is false, as that example shows).

* Generality. The source fixes a field and offers the assumption that F be finite; the
witness above is verified by a ring computation that never leaves F, so it works over
every field, finite or not (indeed over any commutative ring, with the same proof). We
therefore quantify over all fields and decline the finiteness invitation. The ambient
F^n with its square G is any finite index type ι (Fin n is the literal case); the
empty and one-point index types are allowed and survive the hunt below. Only the
commutative-ring structure is used by the witness, so the field hypothesis is slack a
proof may exploit or generalize away.

Degenerate cases checked (adversarial witness hunt against the source question).

* Trivially true via per-pair coefficients: the literal reading, dispatched above;
blocked by the quantifier order (L before a, b). With the order pinned the statement
is not trivial: at n = 1 the array is forced to be L k i j = (G_{0,0})⁻¹, which exists
precisely because the determinant hypothesis makes the sole entry a unit - the inverse
of G is genuinely used, and no constant or degenerate array works for general G.

* Deleting the invertibility hypothesis (attack: maybe the statement holds for every G
and the hypothesis is decoration): false. Over any field, take ι = Fin 2 and G with
rows (1, 1) and (0, 0). Then x = (a_0 + a_1, 0) and y = (b_0 + b_1, 0), so D is
supported on the single entry D_{0,0} = (a_0 + a_1)(b_0 + b_1) and every linear
combination of the D_{i,j} is a scalar multiple of that one entry; but
z_0 = a_0 b_0 + a_1 b_1. Evaluating at the message pairs a = b = (1, 0) and
a = (1, 0), b = (0, 1) forces that scalar to be simultaneously 1 and 0. The
counterexample already works over F_2, so invertibility is load-bearing even in the
finite-field regime the source offers.

* n = 1 (single-component systems): true with L k i j = (G_{0,0})⁻¹ as above; note
that here even the singular matrix (0) works (D = 0 and z = 0), so n = 1 cannot witness
the necessity of the invertibility hypothesis - the Fin 2 witness is minimal.

* n = 0 (empty index type): the array is the empty function and the inner
quantification over coordinates is vacuous; the statement holds trivially, and no
reading of the source excludes the empty rate-1 code.

* Zero message vectors: a = 0 or b = 0 gives D = 0 and z = 0, so the identity reads
0 = 0 for every L; consistent, and no trivialization, since L must still work on all
other message pairs.

* G = identity: L k i j = 1 when i = j = k and 0 otherwise, since z = a ∘ b is the
diagonal of D; the statement specializes to z_k = D_{k,k}, its intended shape.

* a = b: the statement is symmetric in a and b and nothing changes; the witness M_k
is symmetric, though symmetry of L is nowhere required.

* Trivially false attack: no degenerate parameter falsifies the statement, since the
explicit witness above is a valid ring identity for every invertible G over every
field; the hunt found no counterexample and the construction explains why none exists.
-/

namespace OMA.S_mo_148677

/-- The pointwise product of two vectors: `pointwise a b i = a i * b i`, the vector `c`
of the source (`c_i = a_i b_i`). -/
def pointwise {F : Type*} [Mul F] {ι : Type*} (a b : ι → F) : ι → F :=
  fun i => a i * b i

/-- The outer-product matrix of two vectors: `outer x y i j = x i * y j`, the matrix `D`
of the source (`D_{i,j} = x_i y_j`). -/
def outer {F : Type*} [Mul F] {ι : Type*} (x y : ι → F) : Matrix ι ι F :=
  fun i j => x i * y j

/-- The pinned source question, in its positive form: for every field F, every finite
index type ι and every invertible matrix G over F there is a coefficient array L,
depending on G alone, such that for all message vectors a and b and every coordinate k,
the k-th coordinate of G applied to the pointwise product a ∘ b equals the linear
combination ∑ i j, L k i j * D i j of the entries of the outer product D of x = G a and
y = G b. In the coding language of the source: every rate-1 non-systematic linear code
is multiplicatively homomorphic in the sense of the question. -/
theorem main :
    ∀ (F : Type*) [Field F] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (G : Matrix ι ι F), IsUnit G.det →
    ∃ L : ι → ι → ι → F,
      ∀ (a b : ι → F) (k : ι),
        Matrix.mulVec G (pointwise a b) k
          = ∑ i, ∑ j, L k i j * outer (Matrix.mulVec G a) (Matrix.mulVec G b) i j := by
  sorry

end OMA.S_mo_148677
