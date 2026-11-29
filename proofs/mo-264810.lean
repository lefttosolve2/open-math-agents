import OMAStatements.S_mo_264810
import Mathlib

/-!
Following the comments of Darij Grinberg on the question: by induction, `Anti m` is a symmetric
involution, `A_m Anti_m = Anti_m A_mᵀ`, and `A_m A_mᵀ = (a_1^2 + ⋯ + a_m^2) I`. Taking
determinants gives `(det A_n)^2 = s^(2^(n-1))` with `s = a_1^2 + ⋯ + a_n^2`. Over the integer
polynomial ring in the variables `a_i` this forces `det A_n = ± s^(2^(n-2))`, and evaluating at
`a = (1, 0, 0, …)`, where `A_n = I`, fixes the sign. Every commutative ring receives the generic
case by evaluation.
-/

namespace OMA.P264810

open OMA.S_mo_264810 Matrix

variable {R : Type} [CommRing R]

abbrev SM (R : Type) [CommRing R] (m : ℕ) := Matrix (Idx m ⊕ Idx m) (Idx m ⊕ Idx m) R

lemma card_idx : ∀ m : ℕ, Fintype.card (Idx m) = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    change Fintype.card (Idx m ⊕ Idx m) = _
    rw [Fintype.card_sum, card_idx m]; ring

lemma Anti_mul_Anti : ∀ m : ℕ, Anti R m * Anti R m = 1
  | 0 => by simp [Anti]
  | m + 1 => by
    show (fromBlocks 0 (Anti R m) (Anti R m) 0 : SM R m) * fromBlocks 0 (Anti R m) (Anti R m) 0
      = 1
    rw [fromBlocks_multiply, Anti_mul_Anti m]
    simp

lemma Anti_transpose : ∀ m : ℕ, (Anti R m)ᵀ = Anti R m
  | 0 => by simp [Anti]
  | m + 1 => by
    show (fromBlocks 0 (Anti R m) (Anti R m) 0 : SM R m)ᵀ = fromBlocks 0 (Anti R m) (Anti R m) 0
    rw [fromBlocks_transpose, Anti_transpose m]
    simp

lemma A0 (a : ℕ → R) : A a 0 = a 0 • (1 : Matrix (Idx 0) (Idx 0) R) := by
  show (of fun _ _ => a 0 : Matrix Unit Unit R) = a 0 • (1 : Matrix Unit Unit R)
  ext i j; cases i; cases j; simp

lemma A_mul_Anti (a : ℕ → R) : ∀ m : ℕ, A a m * Anti R m = Anti R m * (A a m)ᵀ
  | 0 => by
    rw [A0]; simp [Anti]
  | m + 1 => by
    show (fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m) : SM R m) *
        fromBlocks 0 (Anti R m) (Anti R m) 0 =
      (fromBlocks 0 (Anti R m) (Anti R m) 0 : SM R m) *
        (fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m) : SM R m)ᵀ
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_neg, transpose_smul, Anti_transpose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.mul_neg, Anti_mul_Anti, A_mul_Anti a m, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero, neg_zero]

lemma A_mul_transpose (a : ℕ → R) : ∀ m : ℕ,
    A a m * (A a m)ᵀ = (∑ i ∈ Finset.range (m + 1), a i ^ 2) • (1 : Matrix (Idx m) (Idx m) R)
  | 0 => by
    rw [A0]; simp [smul_smul, sq]
  | m + 1 => by
    have h1 := A_mul_Anti a m
    have h2 := A_mul_transpose a m
    show (fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m) : SM R m) *
        (fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m) : SM R m)ᵀ =
      (∑ i ∈ Finset.range (m + 2), a i ^ 2) • (1 : SM R m)
    rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp only [transpose_neg, transpose_smul, Anti_transpose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.mul_neg, Anti_mul_Anti, h1, h2, smul_smul, neg_neg, smul_zero,
      add_neg_cancel, neg_add_cancel, Finset.sum_range_succ _ (m + 1)]
    congr 1 <;> module

lemma det_sq (a : ℕ → R) (m : ℕ) :
    (A a (m + 1)).det ^ 2 = ((∑ i ∈ Finset.range (m + 2), a i ^ 2) ^ (2 ^ m)) ^ 2 := by
  have h := congrArg Matrix.det (A_mul_transpose a (m + 1))
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, card_idx] at h
  rw [sq, h, ← pow_mul, pow_succ]

section maps

variable {S : Type} [CommRing S] (f : R →+* S)

lemma Anti_map : ∀ m : ℕ, (Anti R m).map f = Anti S m
  | 0 => by
    show (1 : Matrix Unit Unit R).map f = (1 : Matrix Unit Unit S)
    exact Matrix.map_one f (map_zero f) (map_one f)
  | m + 1 => by
    show (fromBlocks 0 (Anti R m) (Anti R m) 0 : SM R m).map f =
      (fromBlocks 0 (Anti S m) (Anti S m) 0 : SM S m)
    rw [fromBlocks_map, Anti_map m, Matrix.map_zero f (map_zero f)]

lemma smul_map {n : Type} (c : R) (M : Matrix n n R) : (c • M).map f = f c • M.map f := by
  ext i j; simp

lemma neg_smul_map {n : Type} (c : R) (M : Matrix n n R) :
    (-(c • M)).map f = -(f c • M.map f) := by
  ext i j; simp

lemma A_map (a : ℕ → R) : ∀ m : ℕ, (A a m).map f = A (fun i => f (a i)) m
  | 0 => by
    show (of fun _ _ => a 0 : Matrix Unit Unit R).map f = (of fun _ _ => f (a 0) : Matrix Unit Unit S)
    ext i j; simp
  | m + 1 => by
    show (fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m) : SM R m).map f
      = (fromBlocks (A (fun i => f (a i)) m) (f (a (m + 1)) • Anti S m)
          (-(f (a (m + 1)) • Anti S m)) (A (fun i => f (a i)) m) : SM S m)
    rw [fromBlocks_map, A_map a m, smul_map, neg_smul_map, Anti_map]

lemma det_map (M : Matrix (Idx m) (Idx m) R) : f M.det = (M.map f).det :=
  RingHom.map_det f M

end maps

/-- The point `a = (1, 0, 0, …)`. -/
def e0 : ℕ → ℤ := fun i => if i = 0 then 1 else 0

lemma A_e0 : ∀ m : ℕ, A e0 m = 1
  | 0 => by
    show (of fun _ _ => e0 0 : Matrix Unit Unit ℤ) = (1 : Matrix Unit Unit ℤ)
    ext i j; cases i; cases j; simp [e0]
  | m + 1 => by
    show (fromBlocks (A e0 m) (e0 (m + 1) • Anti ℤ m) (-(e0 (m + 1) • Anti ℤ m)) (A e0 m) : SM ℤ m)
      = (1 : SM ℤ m)
    rw [A_e0 m]; simp [e0, fromBlocks_one]

lemma generic (m : ℕ) :
    (A (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) (m + 1)).det =
      (∑ i ∈ Finset.range (m + 2), (MvPolynomial.X i : MvPolynomial ℕ ℤ) ^ 2) ^ (2 ^ m) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (det_sq (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) m) with h | h
  · exact h
  · exfalso
    have h2 := congrArg (MvPolynomial.eval e0) h
    rw [det_map, A_map] at h2
    simp only [MvPolynomial.eval_X, A_e0, det_one, map_neg, map_pow, map_sum] at h2
    have h3 : ∑ i ∈ Finset.range (m + 2), e0 i ^ 2 = 1 := by
      rw [Finset.sum_range_succ']; simp [e0]
    rw [h3, one_pow] at h2
    omega

end OMA.P264810

open OMA.P264810 in
theorem OMA.solution : type_of% @OMA.S_mo_264810.main := by
  intro R _ a m
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) a) (generic m)
  rw [det_map, A_map] at h
  simpa only [MvPolynomial.eval₂Hom_X', map_pow, map_sum] using h
