import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1
import Mathlib

/-!
# Barrucand polynomials in degrees 601 through 1000

For a monic factor of degree at most n/2, reduction modulo a prime above n/2
forces divisibility by the residual reciprocal polynomial of degree n-p.
Further primes successively lower the degree bound. Each cut checks a
factorization and a Bezout identity with a product of Frobenius differences.
The monic factor keeps its degree under each reduction. In 54 shifted-prime
cases its reduction would have to divide X+2 and also be coprime to X+2.
The full shifted-prime family is already known.

Original conjecture: Zhi-Wei Sun, https://oeis.org/A002893 (March 21, 2013).
The reciprocal-polynomial and prime-power results are due to the preceding OMA
reductions. The coefficient-list and packed polynomial arithmetic adapt
https://github.com/lefttosolve2/open-math-agents/pull/246631 and
https://github.com/lefttosolve2/open-math-agents/pull/258139.
The shifted-prime family is described at
https://mathematics.distributed.systems/problems/open-arithmetic-galois-domb.html.
-/

open Polynomial
namespace Barrucand1000

abbrev Coeffs := List ℕ

private noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

private def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) % p :: add p cs ds

private def scale (p c : ℕ) (a : Coeffs) : Coeffs := a.map fun x => (c * x) % p

private def mul (p : ℕ) (a b : Coeffs) : Coeffs :=
  a.foldr (fun c acc => add p (scale p c b) (0 :: acc)) []

/-- Remove all high zero coefficients so list length measures degree. -/
private def trim : Coeffs → Coeffs
  | [] => []
  | c :: cs =>
    let tail := trim cs
    if tail.isEmpty && c == 0 then [] else c :: tail

private theorem poly_add (p : ℕ) (a b : Coeffs) :
    poly p (add p a b) = poly p a + poly p b := by
  induction a generalizing b with
  | nil => simp [add, poly]
  | cons c a ih =>
    cases b with
    | nil => simp [add, poly]
    | cons d b =>
      simp [add, poly, ZMod.natCast_mod, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem poly_scale (p c : ℕ) (a : Coeffs) :
    poly p (scale p c a) = C (c : ZMod p) * poly p a := by
  induction a with
  | nil => simp [scale, poly]
  | cons x xs ih =>
    simp only [scale, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

private theorem poly_trim (p : ℕ) (a : Coeffs) : poly p (trim a) = poly p a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change poly p (if (trim cs).isEmpty && c == 0 then [] else c :: trim cs) = _
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨ht, rfl⟩
      rw [ht, poly] at ih
      simp [poly, ← ih]
    · rw [poly, ih, poly]

private theorem poly_shift (p e : ℕ) (a : Coeffs) :
    poly p (List.replicate e 0 ++ a) = X ^ e * poly p a := by
  induction e with
  | zero => simp
  | succ e ih => simp [List.replicate_succ, poly, ih, pow_succ', mul_assoc]

private theorem ofDigits_add {R : Type*} [Semiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (add 0 a b) = Nat.ofDigits x a + Nat.ofDigits x b := by
  induction a generalizing b with
  | nil => simp [add, Nat.ofDigits]
  | cons c a ih =>
    cases b with
    | nil => simp [add, Nat.ofDigits]
    | cons d b =>
      simp [add, Nat.ofDigits, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem ofDigits_scale {R : Type*} [CommSemiring R] (x : R) (c : ℕ) (a : Coeffs) :
    Nat.ofDigits x (scale 0 c a) = (c : R) * Nat.ofDigits x a := by
  induction a with
  | nil => simp [scale, Nat.ofDigits]
  | cons d a ih =>
    simp only [scale, List.map_cons, Nat.mod_zero, Nat.ofDigits, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem ofDigits_mul {R : Type*} [CommSemiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (mul 0 a b) = Nat.ofDigits x a * Nat.ofDigits x b := by
  induction a with
  | nil => simp [mul, Nat.ofDigits]
  | cons c a ih =>
    simp only [mul, List.foldr_cons] at ih ⊢
    rw [ofDigits_add, ofDigits_scale, Nat.ofDigits, Nat.cast_zero, zero_add, ih, Nat.ofDigits]
    ring

private theorem poly_ofDigits (p : ℕ) (a : Coeffs) : poly p a = Nat.ofDigits (X : (ZMod p)[X]) a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, Nat.ofDigits, ih]

private theorem poly_add_raw (p : ℕ) (a b : Coeffs) :
    poly p (add 0 a b) = poly p a + poly p b := by
  simp [poly_ofDigits, ofDigits_add]

private theorem poly_scale_raw (p c : ℕ) (a : Coeffs) :
    poly p (scale 0 c a) = C (c : ZMod p) * poly p a := by
  rw [poly_ofDigits, ofDigits_scale, ← poly_ofDigits]
  simp

private theorem poly_append_zeroes (p : ℕ) (a : Coeffs) (k : ℕ) :
    poly p (a ++ List.replicate k 0) = poly p a := by
  induction a with
  | nil => simpa [poly] using (poly_shift p k [])
  | cons c a ih => simp [poly, ih]

/-- A base-`base` encoding determines the polynomial of its digits, even with high zeroes. -/
private theorem poly_eq_of_encoding (p : ℕ) {base : ℕ} (hb : 1 < base) {a b : Coeffs}
    (ha : ∀ x ∈ a, x < base) (hc : ∀ x ∈ b, x < base)
    (heq : Nat.ofDigits base a = Nat.ofDigits base b) : poly p a = poly p b := by
  let size := max a.length b.length
  let aa := a ++ List.replicate (size - a.length) 0
  let bb := b ++ List.replicate (size - b.length) 0
  have hlen : aa.length = bb.length := by
    simp only [aa, bb, List.length_append, List.length_replicate]
    dsimp [size]
    omega
  have hdigits : Nat.ofDigits base aa = Nat.ofDigits base bb := by
    simpa [aa, bb, Nat.ofDigits_append, Nat.ofDigits_replicate_zero] using heq
  have hbound (l : Coeffs) (k : ℕ) (hl : ∀ x ∈ l, x < base) :
      ∀ x ∈ l ++ List.replicate k 0, x < base := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact hl x hm
    · have he : x = 0 := List.eq_of_mem_replicate hm
      omega
  have h := Nat.ofDigits_inj_of_len_eq hb hlen (hbound _ _ ha) (hbound _ _ hc) hdigits
  simpa [aa, bb, poly_append_zeroes] using congrArg (poly p) h

/-- Multiply coefficient lists by packing them into a base larger than the resulting coefficients. -/
private def packedMul (p : ℕ) (a b : Coeffs) : Coeffs :=
  let base := a.sum * b.sum + 2
  (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)).map (· % p)

private theorem poly_modCoeffs (p : ℕ) (a : Coeffs) :
    poly p (a.map (· % p)) = poly p a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, ZMod.natCast_mod, ih]

private theorem packedMul_sound (p : ℕ) (a b : Coeffs) :
    poly p (packedMul p a b) = poly p a * poly p b := by
  let base := a.sum * b.sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (mul 0 a b).sum = a.sum * b.sum := by
    simp only [← Nat.ofDigits_one, ofDigits_mul]
  rw [packedMul, poly_modCoeffs]
  change poly p (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)) = _
  calc
    _ = poly p (mul 0 a b) := poly_eq_of_encoding p hb
      (fun _ hx => Nat.digits_lt_base hb hx)
      (fun x hx => by
        have hle := List.le_sum_of_mem hx
        dsimp [base]
        omega)
      (by rw [Nat.ofDigits_digits, ofDigits_mul])
    _ = _ := by simp [poly_ofDigits, ofDigits_mul]

private def decode (packed : ℕ) : Coeffs := Nat.digits 4096 packed

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]

private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

/-- Reuse the integer encodings of the basis throughout the Frobenius orbit. -/
private def checkBezout (p : ℕ) (f a : Coeffs) (w : ℕ × ℕ) : Bool :=
  trim (add p (packedMul p (decode w.1) f) (packedMul p (decode w.2) a)) == [1]

private theorem bezout_sound {p : ℕ} {f a : Coeffs} {w : ℕ × ℕ}
    (h : checkBezout p f a w = true) : IsCoprime (poly p f) (poly p a) := by
  refine ⟨poly p (decode w.1), poly p (decode w.2), ?_⟩
  have e := congrArg (poly p) (beq_iff_eq.mp h)
  rwa [poly_trim, poly_add, packedMul_sound, packedMul_sound, poly_one] at e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem coprime_of_remainder {p : ℕ} {f a r : (ZMod p)[X]}
    (hm : AdjoinRoot.mk f a = AdjoinRoot.mk f r) (hc : IsCoprime f r) :
    IsCoprime f a := by
  have hd : f ∣ a - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hm, sub_self])
  obtain ⟨q, hq⟩ := hd
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u - v * q, v, ?_⟩
  linear_combination hv + v * hq

private theorem poly_negX {p : ℕ} [Fact p.Prime] : poly p [0, p - 1] = -X := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp [poly, Nat.cast_sub hp]


private def pad (m : ℕ) (a : Coeffs) : Coeffs :=
  a.take m ++ List.replicate (m - a.length) 0

/-- A reversed polynomial reciprocal predicts a quotient. Every choice gives
the same class in the quotient ring, so the hint needs no trust. -/
private def mulResidue (p m : ℕ) (f inv a b : Coeffs) : Coeffs :=
  let v := packedMul p a b
  let top := (pad m (v.drop m)).reverse
  let quotient := (pad m (packedMul p top inv)).reverse
  trim (add p v (scale p (p-1) (packedMul p quotient f)))

private theorem mulResidue_sound (p m : ℕ) (f inv a b : Coeffs) :
    AdjoinRoot.mk (poly p f) (poly p (mulResidue p m f inv a b)) =
      AdjoinRoot.mk (poly p f) (poly p a) * AdjoinRoot.mk (poly p f) (poly p b) := by
  simp [mulResidue, poly_trim, poly_add, poly_scale, packedMul_sound, AdjoinRoot.mk_self]

private def powResidue (p m : ℕ) (f inv a : Coeffs) : ℕ → Coeffs :=
  Nat.binaryRec [1] fun bit _ r =>
    let s := mulResidue p m f inv r r
    if bit then mulResidue p m f inv s a else s

private theorem powResidue_sound (p m : ℕ) (f inv a : Coeffs) (e : ℕ) :
    AdjoinRoot.mk (poly p f) (poly p (powResidue p m f inv a e)) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powResidue, poly_one]
  | bit b e hb ih =>
    unfold powResidue at ih ⊢
    rw [Nat.binaryRec_eq b e (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [mulResidue_sound, ih, mul_comm 2 e, pow_mul, pow_two]
    · simp only [Nat.bit_true, if_true]
      rw [mulResidue_sound, mulResidue_sound, ih, mul_comm 2 e, pow_succ, pow_mul, pow_two]

private noncomputable def frobProduct (p : ℕ) : ℕ → (ZMod p)[X]
  | 0 => 1
  | k+1 => frobProduct p k * (X^(p^(k+1))-X)

private def orbitProduct (p m : ℕ) (f inv : Coeffs) : ℕ → Coeffs × Coeffs
  | 0 => ([0,1],[1])
  | k+1 =>
    let r := orbitProduct p m f inv k
    let z := powResidue p m f inv r.1 p
    (z,mulResidue p m f inv r.2 (add p z [0,p-1]))

private theorem orbitProduct_sound (p m : ℕ) [Fact p.Prime] (f inv : Coeffs) (k : ℕ) :
    AdjoinRoot.mk (poly p f) (poly p (orbitProduct p m f inv k).1) =
      AdjoinRoot.mk (poly p f) (X^(p^k)) ∧
    AdjoinRoot.mk (poly p f) (poly p (orbitProduct p m f inv k).2) =
      AdjoinRoot.mk (poly p f) (frobProduct p k) := by
  induction k with
  | zero => simp [orbitProduct, frobProduct, poly_X, poly_one]
  | succ k ih =>
    rcases ih with ⟨hz, hw⟩
    simp only [orbitProduct, frobProduct]
    have next := powResidue_sound p m f inv (orbitProduct p m f inv k).1 p
    rw [hz, ← map_pow, ← pow_mul, ← pow_succ] at next
    refine ⟨next, ?_⟩
    rw [mulResidue_sound, hw, poly_add, poly_negX, map_add, map_neg, next,
      map_mul, map_sub, sub_eq_add_neg]

private theorem frob_dvd_product {p d k : ℕ} (hd : 0<d) (hle : d≤k) :
    (X^(p^d)-X : (ZMod p)[X]) ∣ frobProduct p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [frobProduct]
    by_cases h : d=k+1
    · subst d
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

private def roughCheck (p k : ℕ) (f : Coeffs) (inv : ℕ) (w : ℕ × ℕ) : Bool :=
  checkBezout p f (orbitProduct p (f.length-1) f (decode inv) k).2 w

private theorem rough_coprime {p k : ℕ} [Fact p.Prime] {f : Coeffs} {inv : ℕ} {w : ℕ × ℕ}
    {a : (ZMod p)[X]} (ha : a ≠ 0) (hle : a.natDegree ≤ k)
    (h : roughCheck p k f inv w = true) : IsCoprime a (poly p f) := by
  have hc : IsCoprime (poly p f) (frobProduct p k) := coprime_of_remainder
    (orbitProduct_sound p (f.length-1) f (decode inv) k).2.symm (bezout_sound h)
  apply isCoprime_of_irreducible_dvd (fun e => ha e.1)
  intro g hig hga hgf
  have hg := hig.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)
  have hg' : g ∣ (X^(p^g.natDegree)-X : (ZMod p)[X]) := by simpa only [Nat.card_zmod] using hg
  exact hig.not_isUnit (hc.isUnit_of_dvd' hgf (hg'.trans (frob_dvd_product hig.natDegree_pos
    ((natDegree_le_of_dvd hga ha).trans hle))))

private def rows (n p : ℕ) : ℕ → ℕ × ℕ × List ℕ
  | 0 => (1, 1, [])
  | k + 1 =>
    let v := rows n p k
    (v.1 * (n-k) / (k+1), v.2.1 * (4*k+2) / (k+1), (v.1^2*v.2.1 % p) :: v.2.2)

private theorem rows_spec (n p k : ℕ) :
    (rows n p k).1 = n.choose k ∧
    (rows n p k).2.1 = Nat.centralBinom k ∧
    (rows n p k).2.2 =
      ((List.range k).map fun i => n.choose i ^ 2 * Nat.centralBinom i % p).reverse := by
  induction k with
  | zero => simp [rows, Nat.centralBinom]
  | succ k ih =>
    rcases ih with ⟨ha,hb,hc⟩
    simp only [rows,ha,hb,hc]
    refine ⟨?_,?_,?_⟩
    · rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    · have h : Nat.centralBinom k * (4*k+2) = Nat.centralBinom (k+1) * (k+1) := by
        calc
          _ = 2 * (2*k+1) * Nat.centralBinom k := by ring
          _ = _ := (Nat.succ_mul_centralBinom_succ k).symm.trans (mul_comm _ _)
      rw [h, Nat.mul_div_cancel _ (by omega)]
    · simp [List.range_succ]

private def fastCoefficients (n p : ℕ) : List ℕ := (rows n p (n+1)).2.2

private theorem fast_coefficients_eq (n p : ℕ) :
    fastCoefficients n p = (List.range (n+1)).map fun i =>
      (Nat.fast_choose n (n-i)^2 * Nat.fast_choose (2*(n-i)) (n-i)) % p := by
  rw [fastCoefficients, (rows_spec n p (n+1)).2.2]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_reverse, Nat.centralBinom, Nat.choose_eq_fast_choose]

private theorem poly_coeff (p : ℕ) (a : Coeffs) (i : ℕ) :
    (poly p a).coeff i = (a.getD i 0 : ZMod p) := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons c cs ih => cases i <;> simp [poly, coeff_X_mul, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private def coefficient (n k : ℕ) : ℕ := (n.choose k) ^ 2 * (2 * k).choose k

private noncomputable def reversePolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : ℤ) * X ^ k

private theorem reverse_coeff (n i : ℕ) :
    (reversePolynomial n).coeff i = if i ≤ n then (coefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [reversePolynomial, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

private theorem reverse_degree (n : ℕ) : (reversePolynomial n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [reverse_coeff, hi.not_ge]
  · simp [reverse_coeff, coefficient]

private theorem reverse_monic (n : ℕ) : (reversePolynomial n).Monic := by
  simp [Monic, leadingCoeff, reverse_degree, reverse_coeff, coefficient]

private theorem map_reverse (n p : ℕ) :
    (reversePolynomial n).map (Int.castRingHom (ZMod p)) = poly p (fastCoefficients n p) := by
  ext i
  rw [coeff_map, reverse_coeff, poly_coeff, fast_coefficients_eq]
  by_cases hi : i ≤ n
  · simp [List.getD_eq_getElem?_getD, hi,
      ZMod.natCast_mod, coefficient, Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [List.getD_eq_getElem?_getD, hlt, hi]

private theorem irreducible_of_reverse (n : ℕ) (hZ : Irreducible (reversePolynomial n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hQ : Irreducible ((reversePolynomial n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (reverse_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R1.PrimePower.irreducible_of_reciprocal n (coefficient n)
  · simp [coefficient]
  · have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa [coefficient] using hpos.ne'
  · have h :
        (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ (n - k)) =
         ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : Rat) * X ^ k := by
      rw [← Finset.sum_range_reflect (fun k => C (coefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      congr 2
      omega
    rw [h]
    simpa [reversePolynomial, Polynomial.map_sum] using hQ


private noncomputable abbrev reduceAt (p : ℕ) (F : ℤ[X]) := F.map (Int.castRingHom (ZMod p))

private theorem dvd_eval_of_linear {p : ℕ} {A : ℤ[X]} {t : ℤ}
    (h : X - C (t : ZMod p) ∣ reduceAt p A) : (p : ℤ) ∣ A.eval t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he : (reduceAt p A).eval (t : ZMod p) = 0 := by
    obtain ⟨c, hc⟩ := h
    rw [hc]
    simp
  change (Int.castRingHom (ZMod p)) (A.eval t) = 0
  rw [← A.eval₂_at_apply (Int.castRingHom (ZMod p)) t]
  simpa only [reduceAt, eval_map, Int.coe_castRingHom] using he

/-- If the reduction contains a full prime-power linear factor and the integral
value at its root is not divisible by the square of the prime, every monic
factor of smaller degree divides the residual polynomial after reduction. -/
private theorem small_factor_dvd_residual {p : ℕ} [Fact p.Prime] {F A B : ℤ[X]}
    {t : ℤ} {R : (ZMod p)[X]} (hA : A.Monic) (hAB : A * B = F)
    (hsmall : A.natDegree < p) (hsquare : ¬ (p : ℤ)^2 ∣ F.eval t)
    (hred : reduceAt p F = (X - C (t : ZMod p)) ^ p * R) :
    (¬ (X - C (t : ZMod p)) ∣ reduceAt p A) ∧ reduceAt p A ∣ R := by
  let L : (ZMod p)[X] := X - C (t : ZMod p)
  have primeL : Prime L := (irreducible_X_sub_C _).prime
  have he : reduceAt p A * reduceAt p B = L ^ p * R := by
    simpa only [reduceAt, ← Polynomial.map_mul, hAB, L] using hred
  have hdiv : L ^ p ∣ reduceAt p A * reduceAt p B := ⟨R, he⟩
  have hnot : ¬ L ∣ reduceAt p A := by
    intro ha
    have hb : ¬ L ∣ reduceAt p B := by
      intro hb
      apply hsquare
      rw [← hAB, eval_mul, pow_two]
      exact mul_dvd_mul (dvd_eval_of_linear ha) (dvd_eval_of_linear hb)
    have hd := natDegree_le_of_dvd (primeL.pow_dvd_of_dvd_mul_right p hb hdiv)
      (hA.map (Int.castRingHom (ZMod p))).ne_zero
    rw [show (L ^ p).natDegree = p by rw [natDegree_pow, show L.natDegree = 1 from natDegree_X_sub_C _, mul_one],
      show (reduceAt p A).natDegree = A.natDegree from hA.natDegree_map _] at hd
    omega
  obtain ⟨c, hc⟩ := primeL.pow_dvd_of_dvd_mul_left p hnot hdiv
  refine ⟨hnot, c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero p primeL.ne_zero)
  calc
    L ^ p * R = reduceAt p A * reduceAt p B := he.symm
    _ = L ^ p * (reduceAt p A * c) := by rw [hc]; ring


private theorem digits_coeff (a : Coeffs) (i : ℕ) :
    (Nat.ofDigits (X : ℤ[X]) a).coeff i = (a.getD i 0 : ℤ) := by
  induction a generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih => cases i <;> simp [Nat.ofDigits, coeff_X_mul, ih]

private theorem reverse_digits (n : ℕ) :
    reversePolynomial n = Nat.ofDigits (X : ℤ[X]) (fastCoefficients n 0) := by
  ext i
  rw [reverse_coeff, digits_coeff, fast_coefficients_eq]
  by_cases hi : i ≤ n
  · simp [List.getD_eq_getElem?_getD, hi, coefficient,
      Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [List.getD_eq_getElem?_getD, hlt, hi]

private theorem eval_digits (x : ℤ) (a : Coeffs) :
    (Nat.ofDigits (X : ℤ[X]) a).eval x = Nat.ofDigits x a := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih => simp [Nat.ofDigits, ih]

private def shiftGood (n p : ℕ) : Bool :=
  let r := fastCoefficients (n - p) p
  (fastCoefficients n p == add p (scale p 2 r) (List.replicate p 0 ++ r)) &&
    decide (¬ (p : ℤ) ^ 2 ∣ Nat.ofDigits (-2 : ℤ) (fastCoefficients n 0))

private theorem shift_factor {n p : ℕ} [Fact p.Prime] {A B : ℤ[X]}
    (ha : A.Monic) (hab : A * B = reversePolynomial n) (hdeg : A.natDegree < p)
    (h : shiftGood n p = true) :
    (¬ (X - C ((-2 : ℤ) : ZMod p)) ∣ reduceAt p A) ∧
    reduceAt p A ∣ reduceAt p (reversePolynomial (n - p)) := by
  simp only [shiftGood, Bool.and_eq_true] at h
  obtain ⟨hc, hv⟩ := h
  apply small_factor_dvd_residual (t := -2) ha hab hdeg
  · rw [reverse_digits, eval_digits]
    exact of_decide_eq_true hv
  · have he := congrArg (poly p) (beq_iff_eq.mp hc)
    change (reversePolynomial n).map _ = _ * (reversePolynomial (n-p)).map _
    rw [map_reverse, map_reverse, sub_pow_char, ← Polynomial.C_pow, ZMod.pow_card]
    simp only [Int.cast_neg, Int.cast_ofNat, map_neg, sub_neg_eq_add]
    rw [poly_add, poly_scale, poly_shift] at he
    convert he using 1
    push_cast
    ring


private theorem list_degree_bound (p : ℕ) (g : Coeffs) :
    (poly p g).natDegree ≤ g.length-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : g.length ≤ i := by omega
  simp [poly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn]

/-- At a cut prime the small factor must divide the low-degree part. The other
part is coprime to all finite-field polynomials of the current bounded degree. -/
private structure Cut where
  prime : ℕ
  low : ℕ
  rough : ℕ
  inverse : ℕ
  bezout : ℕ × ℕ

private def cutCheck (n k : ℕ) (c : Cut) : Bool :=
  decide c.prime.Prime && decide (n/2 < c.prime) && shiftGood n c.prime &&
    (trim (packedMul c.prime (decode c.low) (decode c.rough)) ==
      trim (fastCoefficients (n-c.prime) c.prime)) &&
    roughCheck c.prime k (decode c.rough) c.inverse c.bezout

private theorem cut_degree {n k : ℕ} {A B : ℤ[X]} {c : Cut}
    (ha : A.Monic) (hab : A * B = reversePolynomial n) (hhalf : A.natDegree ≤ n/2)
    (hbound : A.natDegree ≤ k) (hc : cutCheck n k c = true) :
    A.natDegree ≤ (decode c.low).length-1 := by
  simp only [cutCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hp, hl⟩, hv⟩, he⟩, ht⟩ := hc
  let : Fact c.prime.Prime := ⟨hp⟩
  let G := poly c.prime (decode c.low)
  let H := poly c.prime (decode c.rough)
  have heq : G * H = reduceAt c.prime (reversePolynomial (n-c.prime)) := by
    have e := congrArg (poly c.prime) he
    simpa only [G, H, reduceAt, map_reverse, poly_trim, packedMul_sound] using e
  have hgdvd := (shift_factor ha hab (hhalf.trans_lt hl) hv).2
  rw [← heq] at hgdvd
  have hmap : (reduceAt c.prime A).natDegree = A.natDegree := ha.natDegree_map _
  have hco : IsCoprime (reduceAt c.prime A) H :=
    rough_coprime (ha.map _).ne_zero (hmap ▸ hbound) ht
  have hg0 : G ≠ 0 := by
    intro hzero
    apply ((reverse_monic (n-c.prime)).map (Int.castRingHom (ZMod c.prime))).ne_zero
    simpa only [hzero, zero_mul] using heq.symm
  exact hmap ▸ (natDegree_le_of_dvd (hco.dvd_of_dvd_mul_right hgdvd) hg0).trans
    (list_degree_bound c.prime (decode c.low))

private def cutChain (n : ℕ) : List Cut → ℕ → Bool
  | [], k => k == 0
  | c :: cs, k => cutCheck n k c && cutChain n cs ((decode c.low).length-1)

private theorem cutChain_zero {n k : ℕ} {A B : ℤ[X]} {cs : List Cut}
    (ha : A.Monic) (hab : A * B = reversePolynomial n) (hhalf : A.natDegree ≤ n/2)
    (hbound : A.natDegree ≤ k) (h : cutChain n cs k = true) : A.natDegree = 0 := by
  induction cs generalizing k with
  | nil =>
    have hk : k = 0 := beq_iff_eq.mp h
    omega
  | cons c cs ih =>
    simp only [cutChain, Bool.and_eq_true] at h
    exact ih (cut_degree ha hab hhalf hbound h.1) h.2

private theorem irreducible_by_cuts (n p : ℕ) (cs : List Cut)
    (hn : 0<n) (hpp : p.Prime) (hp : n/2<p)
    (hfirst : shiftGood n p = true) (hc : cutChain n cs (n-p) = true) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  let : Fact p.Prime := ⟨hpp⟩
  apply irreducible_of_reverse
  apply (reverse_monic n).irreducible_iff_natDegree'.mpr
  refine ⟨fun e => ?_, ?_⟩
  · have e' := congrArg natDegree e
    rw [reverse_degree, natDegree_one] at e'
    omega
  · intro B A _ ha hab hbad
    rw [Finset.mem_Ioc, reverse_degree] at hbad
    have hab' : A * B = reversePolynomial n := (mul_comm _ _).trans hab
    have hf := (shift_factor ha hab' (hbad.2.trans_lt hp) hfirst).2
    have hr := natDegree_le_of_dvd hf ((reverse_monic (n-p)).map _).ne_zero
    change (A.map _).natDegree ≤ ((reversePolynomial (n-p)).map _).natDegree at hr
    rw [ha.natDegree_map, (reverse_monic _).natDegree_map, reverse_degree] at hr
    exact hbad.1.ne' (cutChain_zero ha hab' hbad.2 hr hc)



-- At a shifted prime degree the entire residual is the same linear polynomial.
-- This specializes the known shifted-prime family to a checked shifted valuation.
private theorem irreducible_successor (p : ℕ) (hpp : p.Prime)
    (hp : (p+1)/2 < p) (h : shiftGood (p+1) p = true) :
    Irreducible (OMA.S_oeis_a002893.g (p+1)) := by
  let : Fact p.Prime := ⟨hpp⟩
  apply irreducible_of_reverse
  apply (reverse_monic (p+1)).irreducible_iff_natDegree'.mpr
  refine ⟨fun e => ?_, ?_⟩
  · have e' := congrArg natDegree e
    rw [reverse_degree, natDegree_one] at e'
    omega
  · intro B A _ ha hab hbad
    rw [Finset.mem_Ioc, reverse_degree] at hbad
    obtain ⟨havoid,hdiv⟩ := shift_factor ha ((mul_comm _ _).trans hab) (hbad.2.trans_lt hp) h
    have hL : reduceAt p (reversePolynomial 1) = X - C ((-2 : ℤ) : ZMod p) := by
      change (reversePolynomial 1).map _ = _
      rw [reverse_digits, show fastCoefficients 1 0 = [2, 1] by decide]
      simp [Nat.ofDigits, sub_eq_add_neg, add_comm]
      simpa only [map_ofNat] using (add_comm (2 : (ZMod p)[X]) X)
    rw [show p+1-p = 1 by omega, hL] at hdiv
    have hc := (irreducible_X_sub_C ((-2 : ℤ) : ZMod p)).coprime_iff_not_dvd.mpr havoid
    have hz := natDegree_eq_zero_of_isUnit (hc.symm.isUnit_of_dvd hdiv)
    exact hbad.1.ne' ((ha.natDegree_map (Int.castRingHom (ZMod p))).symm.trans hz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked602 : Irreducible (OMA.S_oeis_a002893.g 602) :=
  irreducible_successor 601 (by norm_num) (by decide) (by decide +kernel)

private def cuts603 : List Cut :=
  [⟨593, 0x1, 0x10c812218b1b31361950b424a24a14d, 0xd501001b1d501421608523c189001, 0xca06c1161131f30f021c1ce142, 0x17c0600941501310ba0ee23e1d60fb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked603 : Irreducible (OMA.S_oeis_a002893.g 603) :=
  irreducible_by_cuts 603 601 cuts603 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts604 : List Cut :=
  [⟨499, 0x1, 0x105e0381f10401981bb09f04405c15f01d14c12d1850d91f11871a61e414d0f41b103618b1e811e1b10591f00aa08403412f06a0191180d70401ef04a0e11640f802104905f0921b615013b18d1f11bc1c514107c0840ce1661ec0fd10006b1130221970290c317d1ca0f31471940791111ad18601119e1370c41e619913c1ee00e1a30700c91e21aa0941020cc06e0d500208d08a13200401b1dd0f116c, 0x181e112a08813c0de07d09b0e203411d15600f14f1bb04301113b0471340b402502d1680371700dc1ba0141a81b41cc04e0ad08c05909212e0a704113d08c09c0cf1e00cb1e500717319913e1ee0c40f10d214501f00a0e91be1980720870a30510330200b81350ef01603a0020801ae1cf1aa03304702306f1060cf18f1cc13806502b1e21e20cd0661a417b09c1de0ec15c04816c08912e129195001, 0xf08d17e1040120360a40f701f1580390990881111141351ba0830261b50d500d1800a70d818b07b1c513c16919b0c90131891d609c17e1ee0b80831d00f302919c01114016a1180ee0590820fe08811508a05e18707e03a0630f70f90f90e901f1ac0f11870740761660c002e1ac00518707f1d01020c515e0ec07f0b21320f709d09f0230aa0950b813e0a408d0400580560940080b01a31561f0, 0x7a0980b11810a10a910c1161701aa07912e01d1ab01901a1660281cd08909c0d40dd0ca13403419b0360bd0d10551b10c006415303f0650430e50a10d916313a0220310e601d0fa1891a31930a30e418f13c0531a806d05e1e11d60c51e21df0800060f40f01ba0cd1a30351d31080c50ef17018404f0230df0cd05b11111a0c005a04f0d505d0f71ef1dd09e1381ce1a111f1861c51571c216013c0cf⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked604 : Irreducible (OMA.S_oeis_a002893.g 604) :=
  irreducible_by_cuts 604 601 cuts604 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts605 : List Cut :=
  [⟨557, 0x1, 0x109803e06e17404617e2270280a419207e21e0491ab17b0831ad2050d61cc01f06903a1d701d13c0590e507708d1df11b1f11c317522b0dd06404617319a0b90d61381351ae1410f3, 0x1cf0f21f41da2270ec2060ac1a313220a0a721c08405b21112a19a0751b71f103514b0a413f0e900306108a1fb0d220e1631d30720f60b712209421d0080271df0361b20cd195001, 0x2270051792050dc0be15422508b22518308b06a13b19c03407c1a01301c51b016c0b90311f40210d10911e002a2110cc2191d121c0e705009c0f00c51181fc04e1181e314b1e5, 0x1f30021ac1f906a1491621ee19e1b518214a1fa0301490a40091891dc0d61f118303f1f218707c0b81d81951511890ae09c18c0bc0771702031cd0670930140f71731861a51c20f9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked605 : Irreducible (OMA.S_oeis_a002893.g 605) :=
  irreducible_by_cuts 605 601 cuts605 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts606 : List Cut :=
  [⟨569, 0x118c1e9, 0x10420f11e50530b31f40dd14f12402003313102d16615908f2070730740ad1560dc18b0da1f31ec21210a1cb1fa1b919616e089144, 0x5104c1791b103416d1b10af1a323512412b1a117b1ca04e0b12111930af05d21713e1410ea10f1050f60ee1e60031c20841f7001, 0x270e90950e81731b80e82160872040c610a0ba1ee14d1271ec11508820404f2211751200fc10107300c01007d1690b900e0c9, 0xd50db0881070d421a1d70e306c19014b0ce0fd21b1cf10a0d00df1d804016708d1931e11d50001f40321eb1330e91740a322e0ad⟩,
   ⟨541, 0x1, 0x114f08a20e0a80160841b31cb1e512b0a30070671b804c12e0f30e413f1220ff18d0911eb02d0b217a1d50a802f0cd0090b710d18b1cc10201e21620914b0051fe0f611908818704b0391340f204906417b17a0400d910f01c08802917c1510da0a0, 0x12509d0650340ca0141641fa0462031c21d80880361640841d812c0d820f0db1d91782110901ac09c13e0a20cc1080480b31db0570641840a506b1b40b90200501621ac0311c700421105920b2080ef1e81c918610414a02510e1e012e0640ce001, 0x781cb0251661e30231301a303e01c0271e31081e31d60be01001a1cc1010291100431630ed09515c1dd1322121ee2100e318b15e20b1841a412519a1b808d1910a601e1c508614e03c16c0ec0081360180e019214d1b40fc1181a403e074032, 0x1611de1c81d219c13602306210b1130d71b820f00d20701717306e0d407e0c40f51ea06b1700c716b1c914c0f21ce20d0ec1e70e300001711f1cb21b2090ca05318218c16b09e08706e1b91de0fd0ce03c15e0021a414b0481f72010422131e0218⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked606 : Irreducible (OMA.S_oeis_a002893.g 606) :=
  irreducible_by_cuts 606 601 cuts606 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked608 : Irreducible (OMA.S_oeis_a002893.g 608) :=
  irreducible_successor 607 (by norm_num) (by decide) (by decide +kernel)

private def cuts609 : List Cut :=
  [⟨593, 0x1, 0x120019f1b01001f21b61aa10a06909a2061050f71260e60ac, 0xfd24a2491060090df1a61d616602d08f1790350d8051001, 0x21d24d1990c61dc0a32171d71cd2092021e11110af035, 0x1680ab0331600091c70bf01508c1e912d04222323f17219d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked609 : Irreducible (OMA.S_oeis_a002893.g 609) :=
  irreducible_by_cuts 609 607 cuts609 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts610 : List Cut :=
  [⟨577, 0x1, 0x11bf22e13723b1ec2341dc1620bb0d304710f1c31b10240912111dd0b71e31d10121571e422f1eb1501631b90610cf19b050, 0x22e0dc0750531bb0fc1e10250ed00c0e103217f1be0a60d80a31290bf05d04e1320910b11200131bc0d50be1760ba082001, 0x24023d04813e14300d1820211a207a1040861ae0bc14a1821b42250e316f05413921a0d91d215610300f20218f0a312c, 0xe30440a90011570961bf1440c418c0fa20b09a21109d1741710ec06604a0dd0050bd0f905d17b0a504b17d0cb0692140c8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked610 : Irreducible (OMA.S_oeis_a002893.g 610) :=
  irreducible_by_cuts 610 607 cuts610 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts611 : List Cut :=
  [⟨569, 0x1, 0x10720351191521e22312011980c32291c203120504b2122071e32071af0b312e0ad1df0970aa03e0cc1fa0e91a70b405a1e21e22101850fb11d13b1621551f3, 0x1151461610b70be1e00601181cd19913e0091fb06d11718a0fc0e60a005211d07c1fa2011361a81f31920f00d908c17f0c50d120704103c20d22b1a91c7001, 0x306a23204a2071cf1d814511d1ea17123503922e1ba15c1b501601608804319f0772101b60831800ec1ea10906c0971821280b91ba21c0cb00521b156, 0x16d0600a513b00108c1e61580661f62260b010c1e70d61f105b0e90a40090ba0e61340ed05a1fd06409117a02906107f1850aa05908708f1b20490fc044001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked611 : Irreducible (OMA.S_oeis_a002893.g 611) :=
  irreducible_by_cuts 611 607 cuts611 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts612 : List Cut :=
  [⟨499, 0x1, 0x10591e91b912a05f0560eb09d0ec0880901cd0711ae1c215f1141cd1240fc16f02d0331131cb1cc0d80db0331ab12512c1db08e0c705b0ea0e41d616c07a09316f0d706a1c20590e90781e319906007611318f1c31b80420b201e1730fd0a516b1bf09e1840770cb0691540de0641c31ea03c18f0a20190fe10e0460aa0da18f1c119318b18611f13b0d208503300e19d04116e00c1ec03819809d12f0c703a1b807a0c41e012e1e417e, 0x301400fc1b00e311100402f0380f201e0840191751840011a001209a1090b103203a09c06408c0fb1700cb0d00c41711a402f1000bd09e0000d40761f002112900400c1e10170cd1851ad16e1cd0140991c31c518010509b0fc0a10ab0cc0db0a71a20ab18d1e81950320ee1ab0620420441931d40ce0fb0d01c40a117d1e100c0211151c81a10ca0880a90771d60021ae1510e719005714307917712b18e0cf1040281881be19a001, 0xb202e09104016a06b1b20791e315a1811eb0dd1871740a516609d01a05d1d90cd09a1ee1c90701e000e0dd1da1701161301da0601401a215a1ca0870ff1400e20391b906d1c50dc19718a1e41950d50241a10d11d10fc1ef18007c0aa0041bd13c14712d04513f0370f71c61b11a21e70c708a0080b31140a415a1851b409d14816b19d1ec1e00ea0c61861be0cd1601891a30c901d05905518114c1271501f005b1ac082144111, 0x1020291a90cf1eb16314b0420d90471a305d14913618301a0b214b1c60320e91580ee1a610f05a1010a007308b04a11718817d03c18917c02b0ed06e12015005f07516b09903715d1860861d211d0ab0020ac1f102015010318e1751bc02a04515a0ab19e03a07208a0570811ea1901eb0461d71e810317b0170b91c31b70f516e1a71171450170870161b31ea1011e715216a0680db0ea1f01ef0c80190140e71ca19e10d02a1e6093⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked612 : Irreducible (OMA.S_oeis_a002893.g 612) :=
  irreducible_by_cuts 612 607 cuts612 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked614 : Irreducible (OMA.S_oeis_a002893.g 614) :=
  irreducible_successor 613 (by norm_num) (by decide) (by decide +kernel)

private def cuts615 : List Cut :=
  [⟨607, 0x1, 0x10801c70c702d23510920907b, 0x5d02a01b07a1790931df001, 0xa11942340390dd24405d, 0x1430e424a1860031c312b129⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked615 : Irreducible (OMA.S_oeis_a002893.g 615) :=
  irreducible_by_cuts 615 613 cuts615 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts616 : List Cut :=
  [⟨587, 0x1, 0x11fc1fc1851ff0cc0e40bb21f12a21a2091ca06f2011540c51dd06b15324423a1061e324a07903e0a714d09e, 0x1bd1ce1d01a61b11ba20520502f12317f08d0ed19118e14b14304e1e60ad1d10cc19a1740c11381c204f001, 0x1282221aa0a201613a06518a1d313e1300180c60fb15e13022f1d50a70680f71c40a714c1841ff1e90a4, 0x1d80871b610812f0121be0e92391a910116d17221406904415d0eb1bf1c900316e0fc20c13f0380b30a419a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked616 : Irreducible (OMA.S_oeis_a002893.g 616) :=
  irreducible_by_cuts 616 613 cuts616 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked618 : Irreducible (OMA.S_oeis_a002893.g 618) :=
  irreducible_successor 617 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked620 : Irreducible (OMA.S_oeis_a002893.g 620) :=
  irreducible_successor 619 (by norm_num) (by decide) (by decide +kernel)

private def cuts621 : List Cut :=
  [⟨601, 0x1, 0x10c70f022910f21005014a08818a16a18b23a1c810c02c25116e0fb23b1dc, 0x1715c0360b623d10e18916205118522905a24010813412e143128192001, 0x22e0961340701592231940021bc20d10f00802805510b19a0a90a710d, 0x11700524014f1fd09c1351a00181181931aa1f61de08307116815e0be119⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked621 : Irreducible (OMA.S_oeis_a002893.g 621) :=
  irreducible_by_cuts 621 619 cuts621 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts622 : List Cut :=
  [⟨617, 0x1, 0x10322580952040fc, 0x350fd031237001, 0x5f203245112, 0x20602f1d50e60fc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked622 : Irreducible (OMA.S_oeis_a002893.g 622) :=
  irreducible_by_cuts 622 619 cuts622 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts623 : List Cut :=
  [⟨557, 0x1, 0x116507413b10712d1da1181a205f0a006b1d309601b1672091661860b812b1870cd10e03912d1ba0c90a00360cd12516b1ee1481841061f31300211251960e50f016d14c1a006d12f0280e00501821751d01ad08e20b2221121b60741e50250450b617e, 0x19e0c41460fe20a0cb21c1af1b31561401e10dd0941ff0260101030101110d60d013f14700e1340de1232222180b41ad0061a105f0400571460e400207213d1df1e10080a61cd1830db20e0de0600221d30a111d1da0971f519f1c01e41b71510c8001, 0x20209004921e17115913f0981d11090ab08f1641a10631ce1f720803b1ea1621ea00c08314b10b09201d00b17011a0de1cf12b18d1202051cf08911e1ef03c0af0551d31840721e71660550271981c022814f1ff22a1cc0641c913e10408b01d1fb, 0x2409201e12104800109b0b81b820a10e1b419620418d03c1601b601d0821ed19a20816e0e103216c0f01431cb07e1780f21a41a820b06013d03611d21010a0ec18905c0751df06b02901e19615f17717209106211918c02f0ef14113619b08f0440a2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked623 : Irreducible (OMA.S_oeis_a002893.g 623) :=
  irreducible_by_cuts 623 619 cuts623 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts624 : List Cut :=
  [⟨571, 0x1, 0x11df08d1f70d51a71e10de03f0f000111c06c0600e723105716a03016007011006f1901f11eb1240ed1cf0ee14207620910021812d0a222310907b1100300931200580bb19505a0d52271e91eb15413b, 0x2322171421b420c0ec18910c1070170d012b1302091e820805113a1500e41ae1581b408f02013501919b21d16a17a0070141ef2231f42231552172161130d52141970311b11700d10190ea14905c001, 0x13c08722614b14703000714117406301412712f1a20e722914a09b06d01b0b50e00070850021ea04c1471f200f0891ac0371400091381330f80451f620f07b1001c91c30e20fa0ac0641a81c6040, 0x5700e0bd0b30da1a41690692380201c01720d418e1c32030821e805917d04a0521300870df05b22d21618c20118018b15d1010e91c612e0090151fd09003b1381cc1a00261210f60970550222330f3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked624 : Irreducible (OMA.S_oeis_a002893.g 624) :=
  irreducible_by_cuts 624 619 cuts624 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts627 : List Cut :=
  [⟨599, 0x1, 0x117208710010211e0f620c14e1dc11913a1910fd0bd11a1b10551830e01672031e724e0951b30e010b1da, 0x761c013622e03102e04a1c200a2491c604a07606f08c18e1d821006103505907619c0371bf0c10e5001, 0x16c0e01dd0c915915d1a81140ce0ae22b1df02120b16302807f23220a25222b1d70001f000d12c012, 0x10f04d13502606e1f61b022c05025024916315d14c2130431bc09221d0b00b81d31f405c01d23f0460b1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked627 : Irreducible (OMA.S_oeis_a002893.g 627) :=
  irreducible_by_cuts 627 619 cuts627 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts628 : List Cut :=
  [⟨601, 0x1, 0x110024124c0a520d1f91371542321560d71a300e03617a1590e114201225110e0d100a00f25121e0e2, 0x2270221df17822d06d18d1dd12d2111e703010305603a1af0b10111de1d40fa1f102202d033159001, 0x2010cb0470f702817319d0622421bf0a40eb0c20881cd1dd1ef14221716a1a61c707610e1340dc, 0xf305817801615014922802c0ec08a23508b1d50870e90431b510c0d21e61c62030b11bb2311f20e1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked628 : Irreducible (OMA.S_oeis_a002893.g 628) :=
  irreducible_by_cuts 628 619 cuts628 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts629 : List Cut :=
  [⟨557, 0x1, 0x11561f20c807313521020520c0e021114e03c0f10de0e50a821b1920771ae01f16213213b1bb13002502b04a18114f13207a08d09c0920b40e71912200b105e1811532260ce1ee07d02a10819c0660dc1140882040810b01f303b0790a215e0d60b81c910d1bb1032260c819a, 0x8c20d16313018519614b0980d11b71181e71f90731a20f40630a720b1d40be0301ac0d214109c1161b021622214514a1171b418b05507807001d1ef0ae1f90a205a15b1c61f819501f02a1940260940551a409a09d11501016101316b0740d60aa0b70191bf1e60350d7001, 0x701651a302d03b18015406e1410d71d619d0650271d21f02070551a61072131d609b08c1940a91f21731d008a15a1d61660a00cd17c16b1311fc20209b11214e1371e71631f321e14b1ca0571d31130792030ea14201920222c1b71880b809d15e10802a0bc06815e210, 0xca16a0ff04409d1700901b706b03920f15d1d004013f21d0a921b1020bf1e21c619e1801041e508d07e0b406b1612141c713305218518a0c01ba14005f09208908b0cf14007a0261d918e0d616507f0181000e81200200c41a20f41852270eb14812f08d18b0a00190ca166⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked629 : Irreducible (OMA.S_oeis_a002893.g 629) :=
  irreducible_by_cuts 629 619 cuts629 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts630 : List Cut :=
  [⟨547, 0x1, 0x106714607c0c907007414500b0240c015b12920302817204d1be02210a14f16c1ea1ed0721780650ec07201d0251210ba0901551c80b31610d317f11d13f10f0470851770b606205a1a01890851c206911b1fe18e16d0620a806f0b51a50421a11eb00b04c2201700ec11f20813d20318c1812100350351551211e2114, 0x18a00e1a31f418812822016703b21e04703e05d18205a1da0b61e61430be01205e0c304c04f1bc01612a0351cd01d0fd0330751f50cb0e215407818a0731f30931a31a009b1060700370a902005f11b00e0791e000302c0df1681771de0850d11720cb1f519b1021cb06f0db1141fc15a05708403b18a1dd1b51bc001, 0x1e40230e11261920c805d20e18709402907a18e0dc0f20b504700400800420b0080770130f60ae1a80d801211b1f114e1ec1b100d1141e50091ab16e04a0f101010f1970fd1d706605b0401482081a11180a916b0fd06a0111ff09e07214b1d31d91f11360c417311b16609815915801d1ae1e4192080026048067, 0xf220c1cf12602d1f41451f51220bb0491de0401020bb14a07d0d91a616215112407410918d1f51fc20b0981671e00b817a0310dc10b16d1761b41ef04606511b05f04f0e009e1250af21c1d020406102e06202714c07b04c11916805213208e01709404710603709412208d08e08415b0bb07b0d91b70fa1c21a713c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked630 : Irreducible (OMA.S_oeis_a002893.g 630) :=
  irreducible_by_cuts 630 619 cuts630 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked632 : Irreducible (OMA.S_oeis_a002893.g 632) :=
  irreducible_successor 631 (by norm_num) (by decide) (by decide +kernel)

private def cuts634 : List Cut :=
  [⟨619, 0x1, 0x11c22180092511d903107c1d12030240430280eb20a1c5, 0x1a50eb21f1a307410c0a223f12107212a0250aa0a9001, 0x12712f0ba0b705700810e18522f2010031d71b6105, 0xfa04a10723e1690e418c2290c518b1071ac05b2110ed⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked634 : Irreducible (OMA.S_oeis_a002893.g 634) :=
  irreducible_by_cuts 634 631 cuts634 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts635 : List Cut :=
  [⟨619, 0x1191, 0x106f1a025e09204e2350901bd10d05d14f00907614713c, 0x11d25c16d08625e0bf06b1501941e509c1ed0901fc001, 0x13413409610725f0170f416e0402331cc1c7214055, 0x23014e1e72030011a80011860c113e0fe08407916e243⟩,
   ⟨631, 0x1, 0x10200d8140046, 0x1290b1257001, 0xa400c210, 0x1951a927124c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked635 : Irreducible (OMA.S_oeis_a002893.g 635) :=
  irreducible_by_cuts 635 631 cuts635 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts636 : List Cut :=
  [⟨563, 0x1, 0x120c17a12d21009209e2180432300211a41990a51621fb0c914f1440f101e1ad1e20ea01f0f71a517018706a0690580230eb1890a506c11214f13a1680dd1f40280f411d0501ba2290ef1ae0041fa19b17b07c1351781e60211650f21dd1970641af02c15205812f0e410a14f1d9, 0x691390c212600c0e610d21b10308301604f03f1531900ad0e51d008919b1980aa17a22c1690510c81a01fd0951f003108e1ee05d1f60e60e40381a107217022e0921cd0f720403120806210c05b01f0fa22d1e60f51210bf1b71800fc1650a31fe0c70f2222179102011027001, 0x480781b713e1370a02111b90cd2261810d51751e80c917e0dd02b05b17902b1240ce14d21f1671130302010192191600bb10204217c14c10415c1b21180c506b1fb11003819f1af05b0b90521421b80af00610b18a1660640dd05f1850341d315d12706016804d13d16c000, 0x9505013114703408300d0c212d02407f0460e913619a1de0210761961152120330471a21210c40a00e906c2190e40c809920604000e03321c0f510714b11212109603f1140f70fc0610d712202b0b308711e16501b03a0bd17a2320da18b09b0e81ba03a00f16e1591c6052160⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked636 : Irreducible (OMA.S_oeis_a002893.g 636) :=
  irreducible_by_cuts 636 631 cuts636 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts637 : List Cut :=
  [⟨601, 0x106a, 0x105223115515319b21c0170e10bb0e815812e25506500d1ae0ed2121f31ef1f31cd2330b22331900df0442040691d40ac09d21610a, 0x24c07711d22e01a17510d07c1141b304b04211b1e200a16f1cb23b2040d21ef2012271860a41461150e51e006224003c099207001, 0x21409508c0491ee07f03d13707a1aa0901852541bb07a0591f221221225021d19018b0fe1d61af1f214110622007c22e15b1e1, 0x1c00d82530cd1d50e013f23c1230c700423b1251291ff0e109c1782101f923306e1551ab1d704908b06800b2161681cf01d0e20a9⟩,
   ⟨617, 0x1, 0x10b702110213326815109f2601e80e110f0da1f81e602c0f209c2630b5079, 0xd21102300af04d02716125415124e02121b1ab24d0850a410f08a1b2001, 0x2212471f60a80a321224a24f0771430271bb0cc1b703c0241f710204d, 0xc019d20e1ca0441b30c20271322551a411a05d1be0ba0df080131007246⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked637 : Irreducible (OMA.S_oeis_a002893.g 637) :=
  irreducible_by_cuts 637 631 cuts637 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts638 : List Cut :=
  [⟨607, 0x10b81790f5127, 0x120c2060260161da1e116c0fa1061730b820807d05b0302590b604a19019d11007e1e10a21e706008c, 0x1e30b91a306a25223d1c705117e18e1ca22c0580a91d406024304614a23023300022c0a112d053001, 0x20716d0ee01e16725d03712a14e0c91182591d00a20361641af1b92491ce02a25d1c40290620a3, 0x1b60520771db0151b30690801e202008506f1ff09609712c0b00ec05f1a60250b71801c91131f3030⟩,
   ⟨577, 0x1, 0x120621106f0fd1b600a0a502421e21713d15205e09011004b11c09f1230ce0541ab09a0691490f019320d10f07806410e1280512291ff01f08323819f0f105e1930021be23e0381e612323a21f16d17b03123020b1331e307c1c522c, 0x1ca07117f1de04519318203a04921205a0171341c510412f1c214a1f906c22022f18210f22d1651650f51c209002b0e80c901d1221150f103019b1411510e010316603e1e41cc09914b22313111a15717305f1be08014704303b001, 0x1660cc06c1c60790420510fa17a08e0e01a80810a51270650c01891ad1e606a0471a00f702602107b11216102b1c701b1ee0ab01803310c00509907f04720d16f21f1420d009f0691452101370191d20b52360bc1d412f0fa233, 0x16823c1b702b14017a03a05110f0df13d03120b03221419a1410650e01930b20881121872361030d816406a1ed17e0fd1241e40001671a51b022b11203022123011b1440ef0061111c205c08b1851480d21fc1b81e70241400b01d5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked638 : Irreducible (OMA.S_oeis_a002893.g 638) :=
  irreducible_by_cuts 638 631 cuts638 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts639 : List Cut :=
  [⟨607, 0x121208a, 0x113004c22408212b0b20170d21bd0560e82091b512409307001c01305616206302c1030631a61a80050881c6102, 0x121fd1320b51950580061540ca1151bb25413f1fe0731ba2140321ac1ad1ef11925809801106903b04c12f001, 0x11a07c05d1210e623903a02305107a1df18114800f1ef05102225217d1d503411214e1d20b11fd108218058, 0x15320a2070b006e2372530cd1181100410190660bd1d514a0ed19c01718d07802d17120312b06612422205e14e⟩,
   ⟨571, 0x1, 0x10700d80aa1561d805c17500813a0330f911c1411120b61ea13f1bc23200f1372080151500fc04d1d301900707809c15312101708709c14609c0fd13405504709316c12a14c21d19f1631e92221b016004b21121f1fc0ed20413309216a0cc22d17a07507e187, 0x1cd20416e02c1301760541b917508a0c109b0d80270f505008a13c1610be08f04e1190421461fd20b0b30591371c91f318f0ce11a0710491fb07614912403d00a1ff01e0e812817f14104d1260101260ab0190930d622b1e61650fe1fd1851c62291511cb001, 0x6c0ac1561de16b0f00151171f60650b012e0571b20041e915911d17b21a08715b1d514e2070bb0040aa17d17821913909221017917400707d01f1431cb0f013614308f00e10b0750f408018c21217c11902d23608903514407b0e517f15c0981481be02b, 0x3616b1c70361b017615a1f316b1cf17705504616a12411509e0861f81a40d709805602114c1f31770ba0850f01e505f1ad0f500c1210530ed16908216a0f41e71f40e818812407c0401280651291f502a1b302b05c09112610c1732360280e11e30bf1471c1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked639 : Irreducible (OMA.S_oeis_a002893.g 639) :=
  irreducible_by_cuts 639 631 cuts639 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts640 : List Cut :=
  [⟨613, 0x1199139, 0x11b411f0e008b0221e514025017916b1140bb1f910a17f1de11215402d20d06f12612717f21e, 0x761c20c10d81670b72081e211f1d925220a1ef1b904813a20622f0ca2380752481880b1001, 0x5d0311c10a512518222c11c0201810ba17c0b503c1c819f1c11aa1e421018c1e609c16b, 0xbc1c506f0b510919504405e0f308623f2191b40a50f80481e80e11500921461c419325d117⟩,
   ⟨601, 0x1, 0x10251951991030fc1a621a1ab0270fc22d18b01f1ed02a22a00f11d08b1e21f919d0b70b915212415208214503506c0cd00114c0870811b224603f, 0x591da14010b1861fb1fd2331e20041430970661bd2331290161eb0dc2431950502201db1df14c16419d1f824c06f1980a607918122016b234001, 0x1660100e805f1371f914f22616b01f0200c118b0820b906d24e0d91f501f0950652361331310441b61aa1f90232580eb03211314a20612f170, 0x11a1d118c0df0b21ef02c0dd25613a17a1bf1580f50902141b600806b1fd1f30b42480ff1a01dc0ae06817a19818b02a25320b23f0fb1061a716a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked640 : Irreducible (OMA.S_oeis_a002893.g 640) :=
  irreducible_by_cuts 640 631 cuts640 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked642 : Irreducible (OMA.S_oeis_a002893.g 642) :=
  irreducible_successor 641 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked644 : Irreducible (OMA.S_oeis_a002893.g 644) :=
  irreducible_successor 643 (by norm_num) (by decide) (by decide +kernel)

private def cuts645 : List Cut :=
  [⟨631, 0x1, 0x11881d415f00322406824f1c90de11216c1ad0a6090, 0x1440cd0901f20821551c71d32050de0b81ee0ef001, 0x2751ae05019e0890050342521a70441ec017194, 0x1e012907711c0dc0a62151a514d114025158125051⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked645 : Irreducible (OMA.S_oeis_a002893.g 645) :=
  irreducible_by_cuts 645 643 cuts645 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts646 : List Cut :=
  [⟨617, 0x1, 0x11c02461a622503203622621b0c90d902317b01220e0e00090a920105c01c0920d701a15b0560931b01981a3, 0x17125e10e1b424208026506a04b0d524f15016922c1d814e05823e13b0d923b2280fb2380c01400d60a9001, 0x1be16f0dc0ae02f1cb08b0ac24c0c40220c10da12408602f02720e16514113317b22c0de0bd100158100, 0x2391c721e1ec08a0be12e0e215708c0962191b71f41ce0af1391a513623d0421d524f0eb10a05d11311e1d3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked646 : Irreducible (OMA.S_oeis_a002893.g 646) :=
  irreducible_by_cuts 646 643 cuts646 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked648 : Irreducible (OMA.S_oeis_a002893.g 648) :=
  irreducible_successor 647 (by norm_num) (by decide) (by decide +kernel)

private def cuts649 : List Cut :=
  [⟨641, 0x1, 0x10800d921f0412300561aa032, 0x200630a31b605308e201001, 0x18025d26c06d04c09c185, 0x15822f2761cc1f8086213271⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked649 : Irreducible (OMA.S_oeis_a002893.g 649) :=
  irreducible_by_cuts 649 647 cuts649 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts650 : List Cut :=
  [⟨587, 0x1, 0x11331d81f70b513820b1861561880292270941ec21b11115d01a1a619114112310119c09c2130a10f72251d203319e0ec0d60c517e11501209321d0d608e0c30d923e0f71480b710c2190ef0bd0471230331a51950361fd13d1152070010b3, 0x1e714120115802f1961cb0892041471f41f811c1971130861112130790770e307012916208923a09a08a0e11e914d11f0151911d702416e05005d0d81bc1d51fa08b1a41eb02901b18e1f60961ca0cc08623c0b313314e0461ce1bc118001, 0x1f30251620d513d1262482111081f313f17603914811405a0321681eb05b1960e30021c80a61810350b60b11cd1fd1ba06402722b06607805f0ed22809411317d06b2161590781c60981031e20d513c0051190f30dc21a08e11410a175, 0x1a807e13a09c19304203d07d2481791571b50c018620817715416a0ca21d0b206513a15a1421931180471bf1841c20b50fd22f1742390341d205505107415008d00603b0f519e21613d0340a822717f23924210101b1e91de0aa0f0132035⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked650 : Irreducible (OMA.S_oeis_a002893.g 650) :=
  irreducible_by_cuts 650 647 cuts650 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts651 : List Cut :=
  [⟨643, 0x1, 0x10800cb15d11901918e18100a, 0x6d24a0f51161ed06a203001, 0x9d1281f20a426900a17f, 0x1f11bb2451861ca20e1cd0dd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked651 : Irreducible (OMA.S_oeis_a002893.g 651) :=
  irreducible_by_cuts 651 647 cuts651 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts652 : List Cut :=
  [⟨607, 0x1, 0x119824f2130711a102709f15023d08406506811e1930b91ba01401e0221402291f804819e10103902b1890152401962500711550ef05701d1a21af2530ef16100e10601f, 0xda1b10e118722b0241d025219d0bb2191800fa1931850f102707d1602101d41d11721e52100e71ef1251e31290f316a07c19603f0e01160d40151241bb1240a20c7001, 0x15307707e06b13513e11f04819b1611b10ee23709a1371c62260371870881ef00a0120c201905510a06700421e0df24a0dd0b60720ce01611c2161e31090fe013216, 0xa912c2550731a91c821908216a1671df0f80541fb0780a812321e2470fb18b10518e0fa12e0d00ee1d318e0dd0cb1c50e521c05a04902301d2381c314f01a20f0ac0cd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked652 : Irreducible (OMA.S_oeis_a002893.g 652) :=
  irreducible_by_cuts 652 647 cuts652 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked654 : Irreducible (OMA.S_oeis_a002893.g 654) :=
  irreducible_successor 653 (by norm_num) (by decide) (by decide +kernel)

private def cuts655 : List Cut :=
  [⟨647, 0x1, 0x10800af26005a11d1a713b241, 0x23b16110f1bc26a022207001, 0x13f0ee0c514f1d700e107, 0xd1ca0291b200402f014237⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked655 : Irreducible (OMA.S_oeis_a002893.g 655) :=
  irreducible_by_cuts 655 653 cuts655 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts656 : List Cut :=
  [⟨631, 0x1, 0x126b1ef0e62130d426d22100405c24611d1760e110a01e2580da0a414012116412516a0c7101, 0x1241a22700e71f42610591250f20b21601a626208016305f2051410cf07a1b615911800c001, 0x1070ba02b1350fd0d914d1211f00310592181de11026026715c26112611b1c003a0f019c, 0x1921931c902c10e2712112321b623711425614b0521920d00401ce07c12f14f1f10a221a0f1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked656 : Irreducible (OMA.S_oeis_a002893.g 656) :=
  irreducible_by_cuts 656 653 cuts656 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts657 : List Cut :=
  [⟨577, 0x1, 0x106a0e40e606611a1231120c809008520b02c21a16a02e0c416f1de20d0c51d41141da1de0c31271bc06f0b109209d04f0c20a704c0ec05117408e2060aa02b1401d615513013801207306720616a18120322108813f0e70060cc14512523510f0af0701ea01323322f1190c40e211f10709700f1bc1a817a, 0x1520511f204b0f705010121e1a42021d01190280b806622c17d0600eb13423423322901e17e1f70c30810cd2231e618115e0ff16b0b81080921450ac08213008e2290940ba0620330c303500004603006403f0050a31050081a21080171071530c516a15d1b022820d20a11603011b23922c07f02d1d7001, 0x1ea0c51770fb1871f30eb1a817e04d0060b60d720c0ab1c011e0fd13a0b71200dc0311e801e1b302014418d0ad1862101fd06a21c1bd0a30f00ef1540091cc14201506904004d11b00a05c0e80422061160a301108d20404814f22d0fd1a404a20b0a50bf2351351191a61810b11ac18b05906d195231, 0x1e90331ae0e716702a1831df07f1e31e122a20e0ee0cb1ed1370e60771550f70092340b311a0ae1cc10e10902511d08a1d715d21618502919d21c1e020805f0290360ab01514e08016b02b09a0730011940030e71f60912031ca08922203c1e41950151a809b19b03110e1751ec1120a816e1fb05e06b22e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked657 : Irreducible (OMA.S_oeis_a002893.g 657) :=
  irreducible_by_cuts 657 653 cuts657 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts658 : List Cut :=
  [⟨593, 0x1, 0x10941a20701e40fa0931480591850b717b1b51a107e2060281be2391b61240aa18a18224816e11d1a216e0fa0e61241cc06915f0e908624c0e209d23616920000f03e1e40121a619411f1480d413b06c1f10861471f503308b16221f1d5202123113, 0x1f31992250921f82020dc0a62072181bb04f1c01642111642110d51471cc1aa23818420e01308b0421460e70f605c0fb06814d1c507a1e62160fe01c0140cc1961b90c119614709509f20509212c0781660c01c70630780d90fa0a919b08a1bd001, 0x18d08b16e24e14418110c13a0c10ef0391ce1c317b18a18208f1b910a17f1f92380a614520b10c1d51a50460851731771f51211c12311d60580840bf2201d402814021509717b2420f422207a0b907503c1b71000ef12c20b0e808406217a00a, 0xac1452271fe1fd05c1d823f2211791a41b015b03713f1dc0f603a24d10512a2441a02220dd1c20a324913c1b51a81461f21b204e14b0f70840a80b901900e1e723b19216e11c06f05621102a02018f0e91b309e0b41be0101810b414123d0e7209⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked658 : Irreducible (OMA.S_oeis_a002893.g 658) :=
  irreducible_by_cuts 658 653 cuts658 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked660 : Irreducible (OMA.S_oeis_a002893.g 660) :=
  irreducible_successor 659 (by norm_num) (by decide) (by decide +kernel)

private def cuts663 : List Cut :=
  [⟨643, 0x1, 0x109d22800b18a1b30a31350cc2600a717100c19c24511c25407b1b40521a5, 0xae17b0f713b0411990411ea02f0111222020fd10812c20901f1321e6001, 0x2e21d0ef07526018c0531dd2042591911231d608619f18719f1420b6, 0xf423827c0ea0cb17919c0e10a906711d0e61b91a308d1590c20f30da20a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked663 : Irreducible (OMA.S_oeis_a002893.g 663) :=
  irreducible_by_cuts 663 661 cuts663 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts664 : List Cut :=
  [⟨641, 0x1, 0x11a105f23011c20b25115123825b18f06c19e14b13b1031371bf23d13425f1ce1f11b7, 0xe60bb1301341161a40dd11320d14327f0541040af26c0261f81a91572560530e0001, 0x1882491382350ac01d2551250a81db0ef1790e217205c0a61980b92512011c51f6, 0xb26716d18009c0ac06524805b21b1401b926911e24a0a715727310a0720791db265⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked664 : Irreducible (OMA.S_oeis_a002893.g 664) :=
  irreducible_by_cuts 664 661 cuts664 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts665 : List Cut :=
  [⟨587, 0x1, 0x11ac09b16d1e81991ab06600c2082440a11930620381ab0e51e12051a71bb1800261d918e12c06d09508b23b08920609a04f08d23106f1791481461b01fe1740810810b80ce18b0032400671f61e30e81651192020ad23f06704d10f0bd08a1421751711b41141d30a116d0381660fa00b0121bb1e6, 0x1951ea03407608a2090e415217e1ac0e01d503019a19e0e00e110b0110d320a09904d0bb13b15f0ff1250ea1880bd1f70470c40522041fc1b305015500d24408a1c218d05b19020111d14d0b714e1b60ae12f0082251701c60822470c005e1e81e703b2321b81471401dd1dc1d10ec08f1d809f001, 0xce1622160900fb00a1880931a802601e0651bf0670e021d14021814b23019315b02312812a1010b60d50720541850a904705f19f1160381a719c2460e21e71192431e10d90d509713813c0871070e011900a0031201341251000ac0471ea1ad2200990f61ba1841802451b322723d01806d228, 0x1e81ab1c01671be04402301717100406c1990b60541a70bd1f21ea0ee1761840aa07016f20a21b1e50d40021590d814c17c08202110406200d0a91f60481bc0521ee2320c21f409912b03b10813d23910b1420af09a1b005f1770840690b904e0a20b30591fa0ee1830d81620750951341a809d183⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked665 : Irreducible (OMA.S_oeis_a002893.g 665) :=
  irreducible_by_cuts 665 661 cuts665 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts666 : List Cut :=
  [⟨647, 0x1, 0x104b06d02d24307e08f1302701691d22230ed1380060f727708920c250, 0x1a301c01c0d10871b30b302602418b25b19f21406e16e06315423c001, 0x1971ff1992510be28324920c27c23313527216a0b301f06025221a, 0x390051410791e70da0b514507201625416c0c102526021006d18f157⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked666 : Irreducible (OMA.S_oeis_a002893.g 666) :=
  irreducible_by_cuts 666 661 cuts666 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts667 : List Cut :=
  [⟨653, 0x1, 0x118803a02e02216720110b00920b0cb13716f1e40c6, 0x6e0ee07207617e2350811671ac15a042097105001, 0xf500000a14e16012600e0900961a424607d031, 0x62530bb1e201420628b0a503a128198158042080⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked667 : Irreducible (OMA.S_oeis_a002893.g 667) :=
  irreducible_by_cuts 667 661 cuts667 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts668 : List Cut :=
  [⟨631, 0x1, 0x10d619917a09419c1b416f02702f14501203d0f708803c0810cc20d15f1470bd0d51610fb10d26c0d10ca09516c1ec1f918f20e1fe1bf167, 0x8400b07d2191890e210b0400830ee0c90e70f31cf08e0fc18b17325223e07526307306f02304414517b1981821e724a1100eb24a1a1001, 0x19f1201e01551d806a0470b52381eb06c1870ee06b01314b1251df0511ad1641fb19021607805c18f19213c0fb15118d165054014032, 0x7e1a61520391d615a1701be10a1561f506723416a1651bd07a24f17d11b1ae09a21702a02a1b411c0ea14e13018915910217d0d5108154⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked668 : Irreducible (OMA.S_oeis_a002893.g 668) :=
  irreducible_by_cuts 668 661 cuts668 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts669 : List Cut :=
  [⟨653, 0x12000f8, 0x100026110509714328206b12803605b1d806c27b109, 0x28900d2500df01406a18411e0d91df18802c000001, 0x1f51ed12527824d2130f606d1421a114b0fd26b, 0x1e80b208815f24006e03926d06d11d1cb2060b5143⟩,
   ⟨661, 0x1213, 0x11022371082261e904a232, 0x4820f0c004b22e193001, 0x1e723003b1d3147208, 0x1411eb21019e0b80b7103⟩,
   ⟨659, 0x1, 0x10c81200110f41ff1c519d11522d0ec, 0x11e1780651f51502150760ac1cb001, 0x9617e01528222427519e067070, 0x7a0ad17d25102f1551b312b1201f9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked669 : Irreducible (OMA.S_oeis_a002893.g 669) :=
  irreducible_by_cuts 669 661 cuts669 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts670 : List Cut :=
  [⟨653, 0x1, 0x124226b0d620b1d32192080be16308416e20215401d06623f16b, 0x28c0872232560511fc20a24f0c80521520eb1c81601b304b001, 0x2310c80171920c50d610103d1b113707a2541df2562830bb, 0x22d26a05f0d01d30972240850d30d113605c1ce17f0ad01300b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked670 : Irreducible (OMA.S_oeis_a002893.g 670) :=
  irreducible_by_cuts 670 661 cuts670 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts671 : List Cut :=
  [⟨647, 0x11b1074, 0x104802618c1ee26d0360e704f0990870f421d1e609a02103f1a00b027e14b214133, 0x520b30ae1b114822424d26d14c06013627b1641b722907d25d0be26a26923f001, 0xbb27818b23e1d508e0771491ee1ac03923c00c20d1251eb23605c0780fb063, 0x22b0852791960d50190d50eb13514423611506426508414e15a03b09f03317a13a⟩,
   ⟨653, 0x1, 0x128803b1eb27e1341880511e50721f926d03726b1a81970d404821d, 0x60400a511e0b026626027720616523a1431b000a15e26b005001, 0x11210a0270502820b20621b41da1680ae0810f40101510ab0a8, 0x5c2111b607b2220382011ca0101d022b2511d809516b20a0f61be⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked671 : Irreducible (OMA.S_oeis_a002893.g 671) :=
  irreducible_by_cuts 671 661 cuts671 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts672 : List Cut :=
  [⟨643, 0x1174, 0x101809c07402f0d101c1c60bd1000ee12314d0521c425009a18425f20801b09824f2452201d90ad13c0dd, 0x1ea05103e21e07a2140a226e0200e10650b200311a0650f304213e0560b014f2301ad07426d1a426b001, 0x4c16804202c12f0511b818719911010f18115c0ca0791ad0260d00ba0f008723e0ae0862350f51d5, 0x1dd1c01b11a123207313d0560651ef2600e02161fa0900ed1000ea19a04c26b20906c20205e24e280273⟩,
   ⟨661, 0x1, 0x10f212f1f115c14f15b0c50e21641c8091, 0x5926e0021730ae16627305705d1a3001, 0x17703506f04021017e1d81451391f6, 0x25612c0ae1b019121a0821ba0ad192127⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked672 : Irreducible (OMA.S_oeis_a002893.g 672) :=
  irreducible_by_cuts 672 661 cuts672 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts675 : List Cut :=
  [⟨643, 0x1, 0x107719b02921224014a0551de17a2531b40a216a0dc0772580162730b114c04f1f51e309901c12a19509e24714c00f035, 0x19a23703721b18d0410af0d305e0261471d12290ea1c60d200e22321c1000701510081971de0e20f919f0b90f720c001, 0x1b71001101251a00d32320411a503c1ed06316024204e1ae27e09820618826a02b18710f1af0e60df0c60f205a116, 0xed1be0a903d15d18913b16407a1110ec2800872621e203418c2620c420203c23f1e103221904211021423e23e0b721d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked675 : Irreducible (OMA.S_oeis_a002893.g 675) :=
  irreducible_by_cuts 675 673 cuts675 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts676 : List Cut :=
  [⟨641, 0x1, 0x120f20519c27125416a10500b1760641cc0d822f2110fc18001115f0b90e706b07217326921415627011109216617717a26114607b, 0x6610d1dd27714e01e25d0cd1da04a1671af2780231310f50fe12304c23c0811cc1421c71b20190bc06a22f0242551ea12c072001, 0xff1261021690651c900e0922451832751f904a08427e0e502d01912b06d1e320d0b723f0521341301870ea0fa20901f16123a, 0x14908908a0b613202f0b119e0a00d703d1a60bc26b23f0340410a20211ea0a717a1d421c0dd0a011d22206004f17918f217210247⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked676 : Irreducible (OMA.S_oeis_a002893.g 676) :=
  irreducible_by_cuts 676 673 cuts676 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked678 : Irreducible (OMA.S_oeis_a002893.g 678) :=
  irreducible_successor 677 (by norm_num) (by decide) (by decide +kernel)

private def cuts679 : List Cut :=
  [⟨653, 0x1, 0x102e15410c0f026318f10812b1360300da0e71e526606624317e0be08525f14f0ad10c00d1e919b, 0x26314b2501b405f07b0ec0841ba05b0e926b2161940b81db0340c913e14813e25f11a1d625f001, 0x1320a90ae0bc0bb28a1c91382721042390a808511b0a80f90f51752201af28b00822304803b, 0xed1730b723822511926300214123c05f23311822114821e15809716c0cf1571a222607c0ee13a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked679 : Irreducible (OMA.S_oeis_a002893.g 679) :=
  irreducible_by_cuts 679 677 cuts679 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts680 : List Cut :=
  [⟨643, 0x1, 0x10a625a1c21d10d103709c18624122011c13816b01c24324005308520600704310c07f03a0b70f622923e10e13322620407e1070ce0e100d, 0x1c521d1ee04b1d616506f23b25e25b0571e22032140a70cd08322a0ce18b05b0fa05b0ea10404411501e06207107b0f124305a24f1dd001, 0x1061f913d11404d07724701127e15b12a1f126508304123f11e0e42780370c30bf0b327504723f1ab11d28025523e1150a420f1eb03c, 0xdc10807d0c914b1dc12f1a81a32702611d71a122c14418423614a2590690b807117422c0d621c03b1b817e1b820a02e16e05b20204c1d2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked680 : Irreducible (OMA.S_oeis_a002893.g 680) :=
  irreducible_by_cuts 680 677 cuts680 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts682 : List Cut :=
  [⟨593, 0x1, 0x11a81c81951590ad24e10a0e418321f17f21304318c1480430750a400b23a0d91a50eb0650c923407a0ec0b50c721020100c1c11fc03d1f422f1190e008d0401c504f0801c20c90f219214a1170eb2470501fc1dc06212324f1a714c14910820c0662310782080b704e24008f0e70021162470aa16c20b13905d1b505d1050df13222e02608b, 0xf01c11c118d0a11cb1522461f50790c81a10fc16604910413715e1f80f62202370e12460da0a020a1d11281a01921e11c215520100301811c1001191eb22319a1952381fc01c0ad0351240a600520909d24b0371141bf1611980f70201a107a05d06c18918d03216b04407f1ae0b401a12c0cb1260481310f603c0061a20bf01d0ea0a9001, 0x23309c1112130c707f1251270fa01f05409d0881011430d504b05605e1e20d122320015b03814023212514b12b09021f0db04f02a0810182421ff0b414d0ef0f60e42471ca06a1d72362270c70a817001021d1300581ee0590250ee08208609511114804409219020b0b60111db07000220a1730331130b015d24c15b0cc04f11e07b1f7, 0x2471fe1371ab2321de08417d1140622200cb14b1ea0ad0361960910d911714e1fb1ba13422808217013f0ef0080ff05517713d02a10819c08f0c003a04322f1a30972280940a61fb00e2440250e41ae2141b417120a0681581ec2000eb0cd06e0de0301ae0d702d1b80b822017e07e06b1e42291b31b423b0740d30020c01bf2151d50b3033⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked682 : Irreducible (OMA.S_oeis_a002893.g 682) :=
  irreducible_by_cuts 682 677 cuts682 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked684 : Irreducible (OMA.S_oeis_a002893.g 684) :=
  irreducible_successor 683 (by norm_num) (by decide) (by decide +kernel)

private def cuts685 : List Cut :=
  [⟨647, 0x1, 0x112c0350cf14d0f61b326d0111ba09e0a020524c12c1ff04222d23622709f22e08a11401c21e0091a915f1e125420d0090fc06c0ea25326f198, 0x1510c00ab1780a32821f712007512a1cb0a521c10821203805106309112005f1e812a27b1660e81b022820e02820506d0a40aa1ee00e15b001, 0x1571880d222e0b424f24b0171821fb1211be1b30c505c0060fe25d1310b004618b19e09509508f1b30501ff1a023a0a81fb0c20f10bc031, 0x1e809c1a01020290fb23f27b22a21508507e0e00002270aa0561f618727b15b19121009205e07f00909112223f0ef0401040a700e1d20e919e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked685 : Irreducible (OMA.S_oeis_a002893.g 685) :=
  irreducible_by_cuts 685 683 cuts685 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts687 : List Cut :=
  [⟨673, 0x1, 0x118822d13f00a09020325d12b11e1532312162581a0, 0x21b1330d508e0d511d1e51110220b50a9150119001, 0x19e09b20228d0730d20382831f4085073214102, 0x1f11e420d0160cf1dc15523227d1a50a828a059244⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked687 : Irreducible (OMA.S_oeis_a002893.g 687) :=
  irreducible_by_cuts 687 683 cuts687 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts688 : List Cut :=
  [⟨647, 0x1102, 0x12041fd12718c1ec0e401305e06a04514e1d21d51d905526b1d603a17b0ab0a91d00310dd0ea25106209d1f310022302911804905d24e2041df1231a8, 0x8f1361e206f0330ea2590470e304313212007a0ec19013404413322e03f12a18613401f1fd1c123201f1ab0850ae08102025b1f524802a1dd083001, 0x24f0c722817609900d26e27618500d1621971e61c709f03b1f50131e90e42681db0a80770fa0b109d10b22213214e18e0c41de0680f925b05f166, 0x1b711911f1cb14d02900e11d26409a1311411e20201ca25504f27a1af06f0e51c30d122e1940582150c12212841620680b226a15e12b0b31f6227123⟩,
   ⟨659, 0x1, 0x116c20410f11f08113f1670121290a51d51f703a0af1c914a00c0d81432530e128e0f124f0c400e0331bf249, 0x7703c16a05c0101f516721003c1560a502324326b0f218925814d21f15301a20d0f60ca0580760b4127001, 0x26d17112b1e620a0402740e811f04812003523113c06a2621592020c40710141df02800f0ad06407d170, 0xaf22c0bb0ee17624d07c0820620070af24407522f14c0081550440c227228602a24a00b21718b1a51d11cd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked688 : Irreducible (OMA.S_oeis_a002893.g 688) :=
  irreducible_by_cuts 688 683 cuts688 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts689 : List Cut :=
  [⟨677, 0x125b, 0x116a0761f20f928d08725907e21014916b, 0x131bd0820fe1801370791c010913b001, 0xc50e40b306c0951e522a0a81b00c6, 0xc91e624311026429322521900113913d⟩,
   ⟨683, 0x1, 0x104829b1e70290c10f1, 0x2620451261a3263001, 0x19c09b14e115270, 0x12501b277104026057⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked689 : Irreducible (OMA.S_oeis_a002893.g 689) :=
  irreducible_by_cuts 689 683 cuts689 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts690 : List Cut :=
  [⟨677, 0x1, 0x115226f1200cf27e1f218f11915d1a201211c20e, 0x23920b1220fb2a21521df18b0db014232153001, 0x2a1440921e223c2841f70bf0021831b4010, 0x1a21461a31590e10b712629d1950950690c51ef⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked690 : Irreducible (OMA.S_oeis_a002893.g 690) :=
  irreducible_by_cuts 690 683 cuts690 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked692 : Irreducible (OMA.S_oeis_a002893.g 692) :=
  irreducible_successor 691 (by norm_num) (by decide) (by decide +kernel)

private def cuts693 : List Cut :=
  [⟨677, 0x1, 0x12001a51100ef0720ef16515729102c10106a20723f0c820c, 0x1ec15d13919b22813601e1f401128a2011171ea1910a5001, 0xf70da0d110511302129115907600c2431cd0020b914c, 0x17027b1352501902250e12a206c0b60321762a024821a0ce⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked693 : Irreducible (OMA.S_oeis_a002893.g 693) :=
  irreducible_by_cuts 693 691 cuts693 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts694 : List Cut :=
  [⟨659, 0x1, 0x11d90c112d0ce10915c2421b71ac20727318427e0be26601516b21504c26e1c624a1900ac27b1cc12d1f40f621122a16004b1ff19c, 0xa903c1440d924a08a21b1ac0ae06511625427c06f0980b504324e10621807602901017912d11c1d91e20160b50f40720870ba001, 0x1020650ec1062350b421920204919310406614405c22709306f07a2531ff0ce0ad1751442470c71fd07e03b28626416527b183, 0x1b02180e41340b90a50b42630d50c010020c0710a11ac1131950601251151451c21cb26d22e05b1382921f20dd16b0170721411fd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked694 : Irreducible (OMA.S_oeis_a002893.g 694) :=
  irreducible_by_cuts 694 691 cuts694 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts695 : List Cut :=
  [⟨677, 0x11111a3054, 0x11771a907f18023624d0ba02108f0a818a182253226137, 0xb801b18618004204e26919a05b24416512803d12e001, 0x1242181ce0f10ef0f81e217429b19a0d501d137249, 0x1961261fd06a0c82901ce26b04e02b1961dd1890f81ed⟩,
   ⟨607, 0x1, 0x113924d10907f12519e09920d1e90ec05111c0f907c0e118f1890041090ce16501c1dd01125717516110922014813d08c1c42220c41542540c80b823a15720b00215c02e0ba0aa03f06918816a1b018b0b523c02603d11812d0cf1430232440ee0eb04c06d16c05918413e0061e721f1d107b1c92340161480b80c905f15e2470c31d7048, 0x10e15b2521d60a60ca1b70b20c215121a1761f109d0720511751ba15e0231182341a601f2241c413f20307802123120c0d42582321971ae2480a803e22903824313514124e24609902e25c1da12e1951810491f71fc1a612105520b0a905d25e22e01a0d900517425624e1fe1430321530320b21690332280fd1cd0d017e081104126001, 0x13703b1bc0f91b12451d220217d0aa03020b21419115a03423702410f04307c15b05c25224419111a1440be1490620c20b21380a722910124b1760221300501230291dc18a1db19e1cb1f72441470f50110ba11a0b121c1df12423821c0321d71be0d01351f41432181710e119415420114924808d11a0a407607e1ce1b70071481f7, 0xae1db2451a416925d0292452371772332470040460f200918a04406e0cf21522d25622823908125508c07c15222200408106618d08725c20216a20319b1ac1791321c01cf14b0850c90be0920300e51d40db19d12905e1580ce1e214f1af16c1e82391aa1cc1f40a81052380c418d06605a1bd18c0760bc1bf0201d123a0b1174140042⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked695 : Irreducible (OMA.S_oeis_a002893.g 695) :=
  irreducible_by_cuts 695 691 cuts695 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts696 : List Cut :=
  [⟨659, 0x1, 0x106612627d0cb11e1710071f71bc0840f81520902661c411712c1f61451e31b01651bb07c1690b91411bc25008404116509d1b71a211e1bc, 0x9529009d0ea1d32261672620ca0af03208927125a21216b0002750cf1a91401410e01770a60ec0640ec01828900510e06a1d60e122d001, 0xca0651260a71551ff26e03008419815525a03f0da20222e16c0081d60ac1aa01707c03d0bc27e07a21014e13c0c728608400618f08e, 0x9d0e924a2050720440530b711a03108610a0d42261ba0421900031f319e06912101804104109a2430bf0f61372210e51050b318e0e800e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked696 : Irreducible (OMA.S_oeis_a002893.g 696) :=
  irreducible_by_cuts 696 691 cuts696 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts697 : List Cut :=
  [⟨683, 0x1, 0x11881fe23304401701308419b2010b428221a11c253, 0x11e0560af05d0551390d927e07521e26b0a2123001, 0xfd1af2901d607305311b0f526a1042361f7113, 0x2027307019b01b27e05304d04b1a429724f18c293⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked697 : Irreducible (OMA.S_oeis_a002893.g 697) :=
  irreducible_by_cuts 697 691 cuts697 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts699 : List Cut :=
  [⟨593, 0x1, 0x12132431120da15c12c1ff2371b01881fc1190f710a17c1de0951360431cf05221e13212102211a03311719520e1320e606307605806b17905122a06f22f0150b708b0d31ec01217713b0b10c41b40fa0570720e01e022924f17c1f013c08d1131df18d0081c410502a03b2130ee1281dd15e1ea1af14401f0060940f108f1ad1b40040da15b08323e24d14d0871551ab23f10316324207b0f60d803214d209, 0x22c0621f80e81631eb17c13a0871140b51e203d02f0f40330031770d40b004c1ef24f1901a10fb0a71850f815911f0f10460d616222923510f1d109613901020f10e12d0380df05805f0c017019e1ff1a51021a40810ec10e0e407a2301830151310501990000860021460c31d40591851bc1002402310a205e0a11da20c06c0991581670d10941900e112107f0f10681e20c82300f31181fe0da12c03e001, 0x3005202c01c13e2151d800c1e62220870d610006b0621451751eb1eb11d01120c15513316e0a921b02421d21117d1190ae1c611402300512106a0b70a818414e19911918e1e11281db11204a1a50d71640ee22d0ff1520170f109e0ba08f0bb14e1181ca18c14e06f2001a70491471f016c19b0bb0670b61102291630551941520530541a015c1ea2211840a91b11cc1be0d711518e1552170dc1eb04c, 0x1ce0f001324c1fb08102419e13e1f620020804204321a22012515501703323a23119b22022602801a0dc11d0af0f70a515101a1c20e82231750b818e10701b08c0770a31a21851710bb2470400210111b123d1db1c302e2401a609007b13b02524116f15b1b818b0b81a20cb13b2001551b806a11022a00002124f01322022e03b1be0301531f119c0042201bf0141710601d624a24a1160eb15f1e415718f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked699 : Irreducible (OMA.S_oeis_a002893.g 699) :=
  irreducible_by_cuts 699 691 cuts699 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts700 : List Cut :=
  [⟨673, 0x10a20ea09e, 0x126f02a1020bc0782832260a51960e101f13c2500130b12570a60c50e31cb24d0932750d8, 0x1127b11920d14914d04e1b81201c428026a02202c2932350760ef0bf1ea04b1b7032001, 0x7d07709001114903e0720dd1be0962940c01c206e0431d30151de01612a0af2970f5, 0x2101c02218f1c709416303d0d518f1301190041761300111630f81e119f22628b07405a⟩,
   ⟨683, 0x1, 0x124214a0b42220981982541781661b719e0e22a023e27d0f0078, 0x2990cd17e0e116818726a0d302325e1bf0e114507e1c2069001, 0x2800e10280491b72672361f913e1831e00b82771ac218082, 0xb25606f1b81eb04f0630aa12c12f06b1231081351a220e0a9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked700 : Irreducible (OMA.S_oeis_a002893.g 700) :=
  irreducible_by_cuts 700 691 cuts700 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked702 : Irreducible (OMA.S_oeis_a002893.g 702) :=
  irreducible_successor 701 (by norm_num) (by decide) (by decide +kernel)

private def cuts703 : List Cut :=
  [⟨677, 0x1, 0x12a304e1880ac0aa04c09716f0cd0c813922c10f29420b2732420490421f32991d018a1c104b21b, 0x22302114c06707d17b09409e06b2272651111841292792702480451d514510a02729225b002001, 0x2771bc18b0080be2881e50dd24c1472642301601bd08927f22e29413001b0fb0b91c21c212c, 0xa020c0551ee27006628815820929f0942920cb04d0eb24421f08b29a0780e323f09f19f1f41f5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked703 : Irreducible (OMA.S_oeis_a002893.g 703) :=
  irreducible_by_cuts 703 701 cuts703 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts704 : List Cut :=
  [⟨659, 0x1, 0x10601570130a51fa2241860e908e28b17801a1f817b28028614301614d25a1a113813017421d1040140a606d1900dd1460190c91ff24e0ec0ed23c10a11a2492650fd269, 0x3d1bd0fc13e03823217728e09c1f601d16e1250a31550141c91d50e30811c52741e805f05228618105500104c23d2450a60d60932112710b816502d17d0ee132233001, 0x20c04b2690140540ee1c21d117108102b02327b1e320920612e2170fa1000d412a18d22e19d11209905e10e1771d417f1271c408a01b09105705b10c0b705e0121e8, 0x1120c512d00706102b1d817c04426208c0eb2682611701491091490b911f17e1ac02b0591831e908b1a224f10b1c91f515c03a1ed0ff03815f06d2791b70a417310409c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked704 : Irreducible (OMA.S_oeis_a002893.g 704) :=
  irreducible_by_cuts 704 701 cuts704 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts705 : List Cut :=
  [⟨683, 0x1, 0x111d20a17e29d2610bb0a423c0a321c10327f15514a06f05c12216a27117722e00e, 0x28d2a226928803502e0980420781800350e124a0790c71240e728e21206d18e001, 0x491e122a0bc0f518915228817c1e521e27d19301a2422821322870780be191, 0x7023704e19322d23c2160ce16d1d21051ad29e1b10991b90aa01c0d514f08e1af⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked705 : Irreducible (OMA.S_oeis_a002893.g 705) :=
  irreducible_by_cuts 705 701 cuts705 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts707 : List Cut :=
  [⟨659, 0x1, 0x128e1c013c01703626600801a27008403327f06426e0a100615e16a17d0350521830941d90e11f315e0ee1f80d90270690d91282620cd0db01901003117503d01b27d10308e259281, 0x20a08623f1eb0062871a72211c30be15b0910460cb0e311e0b626708a0e721e0a713e00826e1dc21007c1d402c2431762801eb07816c00119016c1d026408e12f1c72590ec005001, 0x2190d50af00712c11609006c0021b413110906a10c0b819f18a0092030681710a81201ba0e01152000c22632631b920117d2441d310d22a1420590b817009001504f283167030, 0x1151270552021b41872221bd12a0e507705d02510928f26207226c0f225c16521819e18727a1f31b906a0050341052920d205d12e16025127b0c60c50081d124b08326206f0c812e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked707 : Irreducible (OMA.S_oeis_a002893.g 707) :=
  irreducible_by_cuts 707 701 cuts707 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts708 : List Cut :=
  [⟨613, 0x1025, 0x10ec03a04007c07f2530dd00a0db1a20710d20f51e906f19208517500702206b2432410a10a217b2051481d518c0dc1fe0f921a0f90d00e01d514324e1f71520bb0b610411e03c13b0fd1d604c00f16f0f51a61650a80f60a913f0561d41521931211ce13200902f0ee15919e0400980c60fa0351021e725e17417e0e00c01ea18402713b0b82450a419d0b6185, 0x171d32611291c50ac25711721f0422500ee2521870120691021f60f62590ab22c13e17d1660b513e01e0440721060f404200d1750210d825c06411814622e1a00f300b1dd02108826225a1810480150af0be0ab1600fe0520171880030f11271731680850f702312917e22a2411b71c804f18924e1c00801300f30bf1d61671850e71e017917401e1d4179001, 0x1ff2190481001af16b0f40ad19f00f12616612523623b01d01b16e01c03d1e61801180241670640a012b24224a13400c04c07308a25b01913c19e24f08218815514802126121f1211f01921aa1510d807c0d21470a918f13924602c1ec22309419803817b1660042552021af21317722022f15026300b2330c306c23118a24d07709c0d81330df1e225d088, 0x1bb1001970a72251ee08f2101c81b91e70c21b70b61232601d51af0eb06d07d0c61e30bd03f26016108507c02b15925914912d1d511900200a14815604e0ca10613806020016e1af10501220610e1a61b720011c0e41c91ec14013a0c017920a2240c516e16c1750a216021e2500af05c1c91d51a300d1b520618619a1440451da0dd0e00c511624318a155030⟩,
   ⟨683, 0x1, 0x12371ae23802120a2251d500e19703a03125204e0022191c62750552821c00cd1051a628b109, 0x5b1181a610611018a06f08d1030b01582562a318727e1f311612223c28829213a031074001, 0x20d1f50f603d0f12090b31121cc1c11022240170cc24518310105d18c0d720123128d18d, 0x2961730c705810202828e1600ac18603a29f1bc15e2632a814f2480df0800bf25d151021170⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked708 : Irreducible (OMA.S_oeis_a002893.g 708) :=
  irreducible_by_cuts 708 701 cuts708 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked710 : Irreducible (OMA.S_oeis_a002893.g 710) :=
  irreducible_successor 709 (by norm_num) (by decide) (by decide +kernel)

private def cuts711 : List Cut :=
  [⟨691, 0x1, 0x106d13d02314e0390611c623b08d0a61381f404028e1e21040c20660630c4, 0x1a413223e0681731cd07a03507e21c1571f423b0ca23417c2371fc246001, 0x20c1a123e22823d1e91030d506420e0932aa1bf16812e1bb243250210, 0x2062950e32611912000c222d1fa0f31911622a618126e18d1151522a101f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked711 : Irreducible (OMA.S_oeis_a002893.g 711) :=
  irreducible_by_cuts 711 709 cuts711 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts712 : List Cut :=
  [⟨661, 0x1, 0x123f0220f521616f0a706411011c2902910010ee1c20372800a50fc00f02c0311c81cb1540f402a0920c213c0540670d42171911a51962050e80b301508d03b01215c05d09404a1840522151a3, 0xe70210a600313d1c225e16b15912d26704800f1990ff0ec1d706d1af2510be23326522f07b0f302c25a0fc14b0511e105f0e21a012a10a23e22911a02304316a02f09300916401e05b056001, 0x1611b00c016026d09808227a0111e10571990ee24219506d22326f1170dc0942251182272200b10e10992422632650a21561f21b713314108e05207501000f1fc0640c30a00e628c07f169, 0x2520ce02c2591671a807805c11915813b1ab1c608d21a1fc1f524816215b1c712219124c1bc24417e1760ed2112481701750070d71cd17c1f41bd22e1e82561721141bf08321b0f3209062060⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked712 : Irreducible (OMA.S_oeis_a002893.g 712) :=
  irreducible_by_cuts 712 709 cuts712 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts713 : List Cut :=
  [⟨673, 0x1, 0x11fc0301d721c09608521f01c2470261df1b926f12e08c17e1fb17202e0721e91c109e19a10b0b51ed2192930e31d614a0c803508101a26d0f520e287, 0x15128415903227d10817113826f15109523a1d40482200a41fb0ae1e11a100d01d29e1f209e2490111511fa2712331d602721d0a81ab16c1010a5001, 0x27405e17d0511ef12b1f910b23b03f1462212752140e51c114614d0f71990e20352380932801450e72450511050fa06414e1c10840f113c20d150, 0x17c25c17a24208311c0fd1241051d121815d29d16c0782121e30cb0e02012151c318b15727812d08f2591b717c0c01bf25c2941b715223a12729621c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked713 : Irreducible (OMA.S_oeis_a002893.g 713) :=
  irreducible_by_cuts 713 709 cuts713 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts714 : List Cut :=
  [⟨691, 0x1, 0x116f2252131ff21a1df27e24b29a28303714615b11e1782191d22051281f90ed0a60e9, 0x17d2a407f22c0bc2922450d21b70491f51fc1bc17719029f1cf23815905f056144001, 0xc42550a401413901e10f2780b518906a2900e10c90140db1b40790340722a0042, 0x20b709828c1cd0e50441a727008017d1b42341d02a605f1ef1dd1f30842730601b1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked714 : Irreducible (OMA.S_oeis_a002893.g 714) :=
  irreducible_by_cuts 714 709 cuts714 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts715 : List Cut :=
  [⟨631, 0x10890ee, 0x105d0881ad0dc04720a00f12d2360da2131060541131520e709b0d825c07d0f725c0412440f505f0d51d01672570f00af13624403d1d008d12000d2100c114d0231231720bf12219104c0aa11d07401520415c2141b60f622d21405b0621ec1ca0611e70071ca08f0a301501d1d21cf1f409d1b10d60141ea1cd216, 0x1ff0510761d006209f1ae1f81571501c916523c2032040a401a24a0a813406b20a1131bd0fb19e0e30321eb0541551b121003d0a109423621208c02d2020010461950cb08d0cf1321c90fe0200cf2512220e214b2761b61cc2380110531570282230991eb04b18e20401e1980fc1c62400051f60b01aa13621a001, 0x1f81ea1d522111e0fe1321091f51a209e2400fa06e0950b70d21e41511f701d0c811917d0840e81890f90d50331f113a1c31ae24021a1e800e1ea1b118d0322130bd07118a0a124305c2661d117e0ac2410132571291ae0ee0701d414b25321408e13f10f25025711c0611b30f91c41360d912c26217b0f3082, 0x22116f0dd1f72751c313819f2580a61640cd22025308120d1d422826d1e90bb0741c619b0281351711830ae0810f01961d102925d2650f926027419d08d1f01301131a724913010411406909b19d17701f0d021f0eb2171d81ee15e1741061c41b322015b0c127526102c1f619915f02a26e1e6252083211095274⟩,
   ⟨709, 0x1, 0x10482810c90982340d7, 0x1631ae14812127d001, 0x7c1f826b18414f, 0xd51532312b12b4109⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked715 : Irreducible (OMA.S_oeis_a002893.g 715) :=
  irreducible_by_cuts 715 709 cuts715 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts716 : List Cut :=
  [⟨691, 0x126905020d120251, 0x12790671211a70610c805001609d1d917f2981301d316915701510c21f068, 0x1640be23c09611824b0520822461f91a41981c32961bc2701c31f103a001, 0x1131cf2af1f304413a1b808e10b2b10bb03a0ee23b0541ae0da1281a9, 0x1b010d19412407719f1ab12f2aa0cd0be05226427010e0491a425f2571fc⟩,
   ⟨701, 0x1, 0x11c210018a1ee0100891fa0912361240fd2800e623e0f0, 0x2632b128c18f0680f701b2b306824c1340ab1640fb001, 0x8103015a1e305003b18e1f41001730680e108b229, 0x1412a41dd1551cb1990391910da0bb1e10131b8132236⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked716 : Irreducible (OMA.S_oeis_a002893.g 716) :=
  irreducible_by_cuts 716 709 cuts716 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts717 : List Cut :=
  [⟨659, 0x1, 0x108a1ff1270f628026317909703d1a81ac15d2772861510d410b00623112820b2592711e227706f2761bc03d06b0cc12f00420c25802e0f515e0ed02a1ae1221291ca24715b28328924c12d03a27624a14c07d1351d1004, 0xa508300109e05f0e925614d2400b411f1a601d19a1ca0300c320c0fb1c228f1ae1f81df0470ec0e203712109924324c26a0ab0531fd08718a1971022541e50331e917b1b02692721341d20970d322503918a051209001, 0x16f2531c50ef12708817b0a323e2721141ad26c0a90ef23d1d623209c0980a31f910412000309f18f18b0370e311913801d1eb2562871c12462870dc07f0c20612280fa0d903a1d302a02a1af24505701f1771a41fc, 0x1df26a0bb1b91981af0a10c218c0ff00913403426e22709928525916d1b11ce1b71fc1c423523a17c1711511441a427704710a0c513f0e20941721bc19e0791930e61eb0cf1980181c32031e410905718e1081d009f28d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked717 : Irreducible (OMA.S_oeis_a002893.g 717) :=
  irreducible_by_cuts 717 709 cuts717 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts718 : List Cut :=
  [⟨691, 0x1, 0x104c20f0aa2b209c0a61a004c16b0ae03001400927320505504c17028827728e1e407d00c2390751f1, 0xa118214018128f13c00d07e28c1bf1d606a23318025a0231f30fd2931b222e12b27211619c267001, 0x13c1960440670a817024e2090810840ae20108825b04c11e2051882930561a82902080a40e502a, 0x15d2331d70da0850260c122105a10126425519b26905e1f914202615218d0321a929624517c228106⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked718 : Irreducible (OMA.S_oeis_a002893.g 718) :=
  irreducible_by_cuts 718 709 cuts718 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked720 : Irreducible (OMA.S_oeis_a002893.g 720) :=
  irreducible_successor 719 (by norm_num) (by decide) (by decide +kernel)

private def cuts721 : List Cut :=
  [⟨709, 0x1, 0x11202640d714b18c1420192b50842590e901e, 0x23905812a0eb2bc0170d62791850581a5001, 0x28525603e02c2b923425828925509c21e, 0x29811226305b09322302d24c1341760600e7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked721 : Irreducible (OMA.S_oeis_a002893.g 721) :=
  irreducible_by_cuts 721 719 cuts721 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts723 : List Cut :=
  [⟨709, 0x1, 0x11880381830761a707a2730b417d2a924711805b29f, 0x2422bf23e27d24b03205928826510026c1d013d001, 0x1922171c623408118225f1c12301f41e80a62a1, 0xe90090ae18614614708e22e04621c22901a167041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked723 : Irreducible (OMA.S_oeis_a002893.g 723) :=
  irreducible_by_cuts 723 719 cuts723 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts724 : List Cut :=
  [⟨661, 0x1, 0x10060701ce11327009702f21b22b2942281b927b25206420126c1500d402902a2451e31170b528a07020d16604116316d12a13b13807f22a15f06c08f17102b28e16e12a22e01a05b0c610c0481d712802918b11a21702015b1481a10b5083, 0x301105f28913001c28021d1c309d12f24120204720c0e31a61d217317d0e11731b810f27d1f60451122010601c91b228e1400701d20ad0c226e26121d1ed10922324e04100815324d0db19c1c60a11821ec2900b706e19300524928f001, 0x1c026811c0451a61761d704b19405e16a23b21211805a10f27b2421f407f1b618015507328d2372631a31dc11520024d0aa14314502c27518806413b27218629410d20a1670151562912401f51c11d71ba18616808b1610e7149189, 0x1172680db0cb1be09d09406a0e42590ba0fc0170281b01910c908b1362362471e11421c801a07d15303e0271f30bc01c1191002331fb1e10f704f0430f610309b0990ef28022a0910a425a0d21d319404a02810707106c21424728700b169⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked724 : Irreducible (OMA.S_oeis_a002893.g 724) :=
  irreducible_by_cuts 724 719 cuts724 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts725 : List Cut :=
  [⟨677, 0x10222a0, 0x120028b0c50b81991440790cf2010710e920703e2630d51f326021427802b03e1712452311da0112272540801820e80ad2250821350321722750e813a05902823a01e0f422a, 0x1a429406c1f60421b41b608c0f707b22d02028504e1c21d11ae25c0b804911307e04424e15704115b1670ed29900905a1212892261c303f0d92761302441391e90ab0a5001, 0x2a11e906912213f00722717a24715914d0672530bb1ed0d920329a0af17323324122612600e23f14723f00c12324504011a07910c08812001c21a00c275047182199143, 0x27b10b0561ad0ff21b28c0c01ef19c0db1fa17f10804904400e0a71391f127f02d14e0b320b2710840b212623b2662271131c01a916306606e16301d22520e0580ee11d234⟩,
   ⟨709, 0x1, 0x12002630ba0b907900107121012d14f1222af0ff0941e2074, 0x14927a19c17e25f1ab23717e18813d0ae1a216e26d0c5001, 0x2b407705126d0a42711d516105b13805115e1fa1050cc, 0x500a718828e12f02812e0492150210620d205e2b515210b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked725 : Irreducible (OMA.S_oeis_a002893.g 725) :=
  irreducible_by_cuts 725 719 cuts725 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts726 : List Cut :=
  [⟨641, 0x1, 0x115c01721f23026504c00f0310e822a07418e22d28010f1660151a305b1860111d41302150da17706f24b00906008b24419715a16308d2000b40e719f1201d126802527817a1e306424419b16f02d0c11df02e1150de0eb1792071f10520e20320331e914c2440d10ad1cd17e23f03306910307f13727b1b0041257011155160, 0xef1bf1dd18027b17d1a51ae1131350dd1711c91e22480a502c06b1fa1de18b1ac1f925800e1dd0011bc03b1f72611851aa1cb0b222118c1e80f300107d17b1ca1fa22c06c19e11110123c1d01412220c31060fe1a60d11ff02408e21411d25807408d0ff20307d26623810d26823c17b19413b0b50c921f15e16523d125001, 0x2161441ff01218d03e0c000615e1750dd04317b13010d1eb1a21f40851511c21b00dd19c0d70861bb0c023408007f1f30272421ad24325a0240b80a51cd26d1a10aa10913e02322f17a09a0e225d1a224a15b10804f19321f19a1fb11c1e01e21622491580f31cc05c1b626408412d0a00851ee11a1fe0f11d90bc06c1bf, 0x13f1cf0d31230150bc23b03425f1731522392161051df18118502c11808717f06f0451cf14f1850ab1c91570962390ff0810da2100360ab19011311019c1f50d50370940a425e03415926b0451bf10510613c1a52601bb25e03714d0d92380af1850df1461d71cb0c023e0152261fb04923510d06d15e0ee25a08100f121183⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked726 : Irreducible (OMA.S_oeis_a002893.g 726) :=
  irreducible_by_cuts 726 719 cuts726 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked728 : Irreducible (OMA.S_oeis_a002893.g 728) :=
  irreducible_successor 727 (by norm_num) (by decide) (by decide +kernel)

private def cuts730 : List Cut :=
  [⟨647, 0x1, 0x10bf1dd14d1681582062131722590fc07818114700e0b50e507c09505c17907c21912225a0371ed23d13c18f10a06c21101d19b1201b61c722225c0ee06a23d1bb0eb01923316f0401fa0b317e22707422215111a14707e08e16908c14207e1470412381712511a817426419902e25b2670d51c11ff28501818720a282, 0x23710e2121480a00be2690a90c622217119c27d04b14009b00e23b12e1b622f1f10e22690670990b90c115711103c21121f2661561db02200316f12a0791b90cb1ef1f725025014212805507710826613d1f100001a1d412c26615f11611b11410011e1aa1cc18c1d211c09b1101fb21d1520870042151891a31c8001, 0x27016f07e1590b709d1f50c90d90d50b425b13e25617023111920322c13f2331071a800906a05602a22f23c1be1f11d01f919800007907110806603517725b02016712915a1e015717f0a91570d600302f17819c0a41af22120614c00323721522d0b112401b1861ed09923e0f20941580121b513a128233164246, 0x511f71750980ef17c0b615d13d28515c1c80ee0dd1a411414b22c03f0f30941df0870ab1ef0e705807620121a0de1ed2752250f60f91502220d406a03c23d08403714809e14f0cb07b00b0120922661ec1eb0be26c0d90891931821ba20618a02105c15c1dd23822917e12f08b1ba07409d00912a2181dc02611005f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked730 : Irreducible (OMA.S_oeis_a002893.g 730) :=
  irreducible_by_cuts 730 727 cuts730 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts731 : List Cut :=
  [⟨719, 0x1, 0x11200fc0e200521704328412f05a1301c22cc, 0xf41be00a00325519f2c50f224f0071af001, 0xf11ef0df0d71e22b011c0ea02e07e047, 0x6b1271d707a26e29713f0642cc27917c246⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked731 : Irreducible (OMA.S_oeis_a002893.g 731) :=
  irreducible_by_cuts 731 727 cuts731 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts732 : List Cut :=
  [⟨709, 0x1, 0x115d1e502d0261ef01c14425e2952151f11711230d51de2541852780900ee13e0ea14e, 0x20b2661bd29a2b914014c09f25815c2951b018c1770e71840fe10007722304d168001, 0x2bc20c1332491fd2b72a823006c00312c00715003207b1e90eb0d123a26a17a2ac, 0xce00923e2b61200df1e913429a1360be28608a2b81150c728112211b06f01c2b502d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked732 : Irreducible (OMA.S_oeis_a002893.g 732) :=
  irreducible_by_cuts 732 727 cuts732 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts735 : List Cut :=
  [⟨727, 0x1, 0x10801560c624701714405e1ff, 0x1630132641c5165030257001, 0x1cf16a0121931610651f8, 0x1460ac0b11b90e52791f5018⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked735 : Irreducible (OMA.S_oeis_a002893.g 735) :=
  irreducible_by_cuts 735 733 cuts735 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts736 : List Cut :=
  [⟨709, 0x1, 0x10281ac1391bb1c90670ca2392441c00ff0f10291ce2c01d719807d0bf1161fb0d600722011a147250, 0x16426c1c02120401ff2a02172481bd02804417b1150740ea0d905d1c22640c026607f19e1cf29d001, 0x10702c0a92bc0ca14924b28a26b0231a511b0e725c1560670552b229a18f0da1d519d1431b9095, 0x1f51890f62660bb1ac2510ff1a925b2380c32491ba17224b18412e1c80a20d70021f70ad1cd129287⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked736 : Irreducible (OMA.S_oeis_a002893.g 736) :=
  irreducible_by_cuts 736 733 cuts736 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts737 : List Cut :=
  [⟨691, 0x1, 0x105616700618d0b923d18508906c19b1732a00ee1d410c17c2312901c72681dc19324616b0ea0621b814120b12907b0b30402110420060790f81272372132810b817113c11a, 0x4e0ae2912961282391d32550181ca0542452730d70a41120801ee1000e423f0fc10e0cd0d91d81931f923b01209326828b12608c00f13026a2981bf16621125607f25d001, 0x1871b715e1e522a27721203909418d0ad11928b0711f40fc1eb0b30f026514b1da10f12c1680722670a40cb0bd23418812a25f15d1f90841a91fd17e26a21614f18c057, 0x7216905d16a2a723601000a0830551a61640f00531e11752990ca1e21d606427311314106a15a07c1a22401891aa1ee1f708c1440120770b306b21614e08817d1bc1f816c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked737 : Irreducible (OMA.S_oeis_a002893.g 737) :=
  irreducible_by_cuts 737 733 cuts737 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts738 : List Cut :=
  [⟨701, 0x1, 0x127b1540dd2522ac1302290d51cb19618003823a14e1ab12d29d0ce0d42520d40fe0f50671f300728b14822a21b0031b51db28e20914b017, 0x722230261070710f323a05621609a2431471e801d0361c00750d313b1c70741dd2512171ca1a22a402b20b05c2022680c62261ff042001, 0x13418229d1b72251432291d12b822325d2911390112290381da28105f2b404505620d06b08507a0fb0cf22a1740ad1fc0412551741dc, 0x2481ec19b0150ef18315c01010c08a13e1a028822616324824e0670ca1700b603c26617826c18e1581e41080221052a112a22610423c116⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked738 : Irreducible (OMA.S_oeis_a002893.g 738) :=
  irreducible_by_cuts 738 733 cuts738 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked740 : Irreducible (OMA.S_oeis_a002893.g 740) :=
  irreducible_successor 739 (by norm_num) (by decide) (by decide +kernel)

private def cuts741 : List Cut :=
  [⟨733, 0x1, 0x108013219f2b10620d41e1199, 0x1da2c21e81400b82ad25d001, 0xb1500a909124a0b8227, 0x1152cf14c14328301027f0bd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked741 : Irreducible (OMA.S_oeis_a002893.g 741) :=
  irreducible_by_cuts 741 739 cuts741 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts742 : List Cut :=
  [⟨727, 0x1, 0x11c22d00eb1f00f400802f1660901a21fe12a2360111b6, 0x26e1ad06316726026a1d81781b508509e060191115001, 0x1221bd03c08e27117c0321e40f816a00f21a1ea0e6, 0x21e0e620f14d04c16c0a904d08a20c02a14d2bc2a51a4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked742 : Irreducible (OMA.S_oeis_a002893.g 742) :=
  irreducible_by_cuts 742 739 cuts742 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked744 : Irreducible (OMA.S_oeis_a002893.g 744) :=
  irreducible_successor 743 (by norm_num) (by decide) (by decide +kernel)

private def cuts745 : List Cut :=
  [⟨673, 0x1, 0x111125c22a1a71b820822a03225f2741c92850940af14b00922206520d0841d009b11a11d15d16a07c2492461b91231ef0610e01aa05420d1ea1f920a05810e24217126d15e29e00203502b1740890361a721605c24016518013503c0d92000a90170041d226720c06f2500ee, 0x1c701f19a2a00750781d903020920009611200a1c81601f200c23e01c27f0a10a21b813c1ce17e24007b0d01fb1610b817200b18e16e00b12806b1f622800c1cf1fb19514a14707709b26626e05d24e05c04f01016710809d1370a01b00dd1991f417207f0f920d238190001, 0x20209527527e16229808111701b1f91e016f1bb1371c415319b2912700592441ba0471d114e0a02350241c80160bb0e81b023a11711c23100c19f11e11406609e14c20729906302f10211e09925f1e305d2541df18621228c2991d51131a525a18c0951d115813b13e135, 0x1ca2731570520e413014e06b18d29c21e0021bd0a40f60771bd1311db1d823c12400904019627313d1950470250271b82170f21a11fe14020f0630cf0910ca2061ab07d26c05e05327f0a81af0de26e0ee0251dd27706d0740ef15b23c1d11ab2331751af24c10a0c924a074⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked745 : Irreducible (OMA.S_oeis_a002893.g 745) :=
  irreducible_by_cuts 745 743 cuts745 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts746 : List Cut :=
  [⟨677, 0x1, 0x102c10b19202b01d1d00271b626424a1d623011223518212701a1412120e110e00201826a1ec09e0d31f32710b720716a17301023622410917106b0970391bc06316c0890de1260771f725429121526402223206a29e0a71e70d321119016c0562a40270131960f9, 0x791ee10505100d1851d81fe0260d41091ee0e32170020b424a0761340c711e01601c1d626c2072690b424914f2120f317b17620f1eb0f00dc0640240420ca11a2900071bf09a1052912021912460d00aa2592021cb0f52a422e0d50711c91020970c213b279001, 0x1ef0781a614e11c0f30d925f2a000e03b29804d05107707f0320011ce18f1ec01a16103b1a61d31841740342451781071170b322a24b0331900321252880e402d1630f017123729606823d1d92932320d313b2992642101c50401a311a11b25d21d13b01c109, 0x1fa1b61391fa1dd09009f1e726d00500327819d2562111801e703b01a26413426823c1ea0ad08427e00810d2540430c81ad1470ab14d01c1361a812d29c2351140f30c028407d15703e0690b71a51e708d26a0c729506207d0ed1d426e24e05d1ec01a0f8170298⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked746 : Irreducible (OMA.S_oeis_a002893.g 746) :=
  irreducible_by_cuts 746 743 cuts746 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts747 : List Cut :=
  [⟨733, 0x1, 0x118823f07d0210b619202c23d24614d2b011f26c0f3, 0x1a127511920a0fc22e0681ec21a0a7042271155001, 0xf27221a0e40d604f28e07721e22729d0b71aa, 0x2b51fd1711db0de2d11030f00141000c01d022d1a3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked747 : Irreducible (OMA.S_oeis_a002893.g 747) :=
  irreducible_by_cuts 747 743 cuts747 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts748 : List Cut :=
  [⟨719, 0x11211fb, 0x12a229a26d25d2a10521a918e0942672251431df2571f52622b918f0f92c906c24010024e090241246, 0x2bf0592900ed1da1e920d24a2201141b61bc05d25b0322570190310ef2912970de10e16e28002d001, 0x14a0e62c60042341580660ab27c13f0a42c614a19210221f1d813f26828c27315422309f0d412c, 0x14626e06427717e20811c14e0a01d10891b40b027b1910c518418a21029817d12601d2b323403b115⟩,
   ⟨743, 0x1, 0x10322582021080fc, 0x1ec26519e2b5001, 0x11d032070280, 0xb50391e40df193⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked748 : Irreducible (OMA.S_oeis_a002893.g 748) :=
  irreducible_by_cuts 748 743 cuts748 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts749 : List Cut :=
  [⟨733, 0x1, 0x120027f1c413512f0ab1461ba2c50370751c40fb24f2bc257, 0x231da0cc2512cc08817d05428a08401f1e11e422d0dd001, 0x24615003e1e113521107017515d00204f11e17b005061, 0x1c607e1261f829a25b12304f18121c05e2be00606b1190ef⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked749 : Irreducible (OMA.S_oeis_a002893.g 749) :=
  irreducible_by_cuts 749 743 cuts749 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts750 : List Cut :=
  [⟨733, 0x102801f0ae236111, 0x121a2dc20726c1ce129125064210066189024, 0x6317f11e26214c0340f32b21c32830c3001, 0x1f70261320d71622b01b90742160d70c9, 0x20704928c11013b1b90c527d1ee22f2220b9⟩,
   ⟨701, 0x1, 0x125407716a0c520c1301121860262741c10f406603926005003508827407103224f0990e10b513b15c2910be1b424c1d51970bc1db0d623b0fe28e1c70391420f40670a105303a15f075, 0x29f2810910fc1a224b23f1f61b206718d2061ca26c16904026b1a125e1b51260ef2570db0551d523a11915203019e24e18216e08d12d0070571f808f01e1d61151e422809e187069001, 0x2610bd1e221a0842b925602e1751a11900252632510d408516e0f306700a21e1f91a91491c82452871db1a509a0b009022717b1f00ec2221a72b10402451151c420b02529e22417c, 0x13f03502b0012b81d728b0e327a1ba2241b11da21c0ae2ae01c1ee0dd1df1400370cb0d11662521a40ad0a30011920b40ec24422b2070f11c31160252130151741191d80212920cc139⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked750 : Irreducible (OMA.S_oeis_a002893.g 750) :=
  irreducible_by_cuts 750 743 cuts750 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked752 : Irreducible (OMA.S_oeis_a002893.g 752) :=
  irreducible_successor 751 (by norm_num) (by decide) (by decide +kernel)

private def cuts753 : List Cut :=
  [⟨733, 0x1, 0x104316d22910127d2dc19415b19c0e511f05c0852a618c26a0f12c31eb0a0, 0x1c91691d00b919c15c08d2d31310c90161570fc18c1f92711df1cb29a001, 0x6909025e0a129414f03b2601511bf13a04d0770ad26424f27b125026, 0x2a02dc1692c52a124219e2161d40e92510ab2681852ce0f620d24c164109⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked753 : Irreducible (OMA.S_oeis_a002893.g 753) :=
  irreducible_by_cuts 753 751 cuts753 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts754 : List Cut :=
  [⟨743, 0x1, 0x10f213e2702332781500c514408805c145, 0x1b425b2d028308b20b12c1d31241f5001, 0x2482970481360182c114701b0582c9, 0x1a08c02f0c62222d21e410217a07a001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked754 : Irreducible (OMA.S_oeis_a002893.g 754) :=
  irreducible_by_cuts 754 751 cuts754 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts755 : List Cut :=
  [⟨743, 0x1, 0x11200832661520fa25916a2af2b21542de17b, 0x4213e0fd0770680ba2a203d0781541c7001, 0x1cf0ce22b1a82da2c626e29b10624923a, 0x2bb00829c2150cd21a27f26004e19201d118⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked755 : Irreducible (OMA.S_oeis_a002893.g 755) :=
  irreducible_by_cuts 755 751 cuts755 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts756 : List Cut :=
  [⟨727, 0x1, 0x10e41282a503a0830ad0a122c1b91c318108c12f1c60fd17c1102030df17d20505d20a2021f82620721571b6, 0xe503d18810915c0d813008108110d2710911180091b92060b012c2ae1402a320b0ae0ab0311cc0471f3001, 0x28a0be26a23522e1b12b72c31170e310d1531a401e2741561ae1fa1001040bd17212f160251201072142, 0xcb0d11710ae2d506026d0082352842b120302822c1ca17412022a02f1d51b01e32511ca1de16e1f70c51f3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked756 : Irreducible (OMA.S_oeis_a002893.g 756) :=
  irreducible_by_cuts 756 751 cuts756 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts759 : List Cut :=
  [⟨677, 0x1, 0x12490cc1481d029a2620660ba2432350930da1b104827a19804610400207516b0b924629615a0fc10621521514a1e00b60820980b104f0c724d2472632a10131b80ff1b92150dc03320914a04308926826b0222981360610ae0d90791ba17e0160fd1cf23801405d22004208c00d08e23f05d11e01b17717402d0d6, 0xed14d1a20b41ca29710211d2110d91e10f909413505f0c617b04129202d07b28528314112c17f06f0d30cd0e92870080320611d51b822a2361fc22016d06005e0f900112b25d1f10d126f0f21a10ba17508718428b1f92161f908c1841990510da23217a15821e0610a61a212927f0f613a11d0190ba08805c001, 0x1e52721e81bf02e1eb13910520701d01515c0da05108c14d0c50db0220e61531e00482721071cf1a22091e61ea0ad1ba0c70fe0e917c0e60ee2a00a72021c623a1b612205a0471c51d704f0880c403b0e202625008b26204d09902d02026411d1ca09f1341271ff19a02b1960041341db0c521f07d0f516b154, 0x1cd1611590a601522c10f01d26a10d13610025d14b15125f1ad1fa28a1ec1260c70d502c1c61051a724f2820921800aa2450240f50650fa1290030a21831d921619724a15726d1cd1960470c70052320e00f10851451ff1ae24a1c81b70aa0930b702210622f29812f20c1360e51a51381630661b91ef1cb1e30b4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked759 : Irreducible (OMA.S_oeis_a002893.g 759) :=
  irreducible_by_cuts 759 757 cuts759 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts760 : List Cut :=
  [⟨751, 0x1, 0x10a210a2ab24f0af1391c205222c, 0x6b1662ba2302a12091bc24d001, 0x1742e02062cf005015113280, 0x730d00980be1d50622e82742a9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked760 : Irreducible (OMA.S_oeis_a002893.g 760) :=
  irreducible_by_cuts 760 757 cuts760 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked762 : Irreducible (OMA.S_oeis_a002893.g 762) :=
  irreducible_successor 761 (by norm_num) (by decide) (by decide +kernel)

private def cuts763 : List Cut :=
  [⟨757, 0x1, 0x10482511ae2622e90a7, 0x2120bc0830312ad001, 0x1471601051db0a0, 0x1d22671ae1f221a1f9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked763 : Irreducible (OMA.S_oeis_a002893.g 763) :=
  irreducible_by_cuts 763 761 cuts763 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts764 : List Cut :=
  [⟨751, 0x102e, 0x112421e05d04d0980b01f82ab1eb0411ca031, 0x1380f013519e16c2362970d71482621cb001, 0x9d11917e2572e428f1602b4006085226, 0x17c22024318c2d826216023619506713e040⟩,
   ⟨683, 0x1, 0x109101718c05c29d13a0d013d22f0080ec16d18b26d07120606d1600640800970b104423103207d1ad27914f12c19810717b11c14c0f70551fc21a14c0e520216320203918012c09328813b04128b1a81e90f51560c22451a71830be0ef11e06705500c25b11317123a20e11903c12527f2891d21480cb0ca12a, 0xe20b41c70bc1e82a11991581d60191ae1f71a10301491c21630c20fe0ff22d05109a2391272721f30390180d00b72a51a91442731c328d11611c14e1a112019726f1020ad20c01c19b1e20bc23a0a514417008029517c12a02d1eb08323b10f1410d01fd2222711fc1321ae23a26c23011c22419e20021a001, 0x1ce1c50960c809226a0b318326e24b05a0f128a1040e11e91cc11e0ae1581f11fe05504a0762911111801ae16829602111e28f17f21426f28307f2711d41bf15d13d0d116a0660cc12608720e04f0971f42481932311de1520f21621f721b2a024c1d111a00b2481cd16326c03514f1670090e905b0400db, 0x781800de0c40ba14e22d24b09d19127d03409903804810327d1c01b00c523724d0ca23418d08c25c0861931970af27c1cc1b30a125508212b2180a021818c09100e27a2452a91362451770b915f1311822630571a629505f0fa0fa1611d01c122e26223711627a1bc0a42812570030960c31f022a1de03a266⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked764 : Irreducible (OMA.S_oeis_a002893.g 764) :=
  irreducible_by_cuts 764 761 cuts764 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts765 : List Cut :=
  [⟨751, 0x1, 0x11880781881a90700ad25d06719e0a819725e0c41b1, 0x1470c22782b410516523f1cf1650401e4154167001, 0x15819e24114c02c2d31f61d92da29c0a61aa170, 0x2b002511220529108d2bd1090d629d166044077170⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked765 : Irreducible (OMA.S_oeis_a002893.g 765) :=
  irreducible_by_cuts 765 761 cuts765 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts767 : List Cut :=
  [⟨757, 0x12520ef1da, 0x116b2a713f2d61710e00a3, 0x26b2860a30f008118a001, 0x2e319e1722b2202035, 0x1470881d21b40d30900c6⟩,
   ⟨751, 0x1, 0x120002318f1f90c603e12901604d0ee01e2421b118e15610b, 0xc42612141082e304f05117d2900f127113118100a0ef001, 0x2d81f201d0ac21e2201741f70c704f0c629916606d101, 0x26c13a2cc0eb20614d29a19805c2d805c16316c2dc0d9283⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked767 : Irreducible (OMA.S_oeis_a002893.g 767) :=
  irreducible_by_cuts 767 761 cuts767 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts768 : List Cut :=
  [⟨719, 0x1, 0x11e825424b17703e06d28e18908c25b1c51470112121df05c2b304d17612a10926f19d2ba07723618405b10a2c612414f15712e0d407c12b16929307826610b0491870452760ff2bc0cd, 0x28c1cc0ca0fd2182710171580702640641b609c1b802214d21702b2cb1532041fd08a0e20091791102622192640ef0d627924f21d1f70f90762231660290f422f2960d800c1160e7001, 0x16c2c505013f0450d624a24c09004b2b810716d1c72911922bb20f11f0b22b52550f01281e11e90261e60d40290020bf0090de18821627c22c11c2851ea1b62a802c2582670f7149, 0x2070b42401df0ec1400cc21f24d1792b502725c2131700c427c1900a30832b82af0390610371df18f1652122a010b0491820411ea26c2502591021851ba2022c628c24824f0c608c174⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked768 : Irreducible (OMA.S_oeis_a002893.g 768) :=
  irreducible_by_cuts 768 761 cuts768 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked770 : Irreducible (OMA.S_oeis_a002893.g 770) :=
  irreducible_successor 769 (by norm_num) (by decide) (by decide +kernel)

private def cuts772 : List Cut :=
  [⟨761, 0x1, 0x10f228718103f1982df0c502a04a1542ea, 0x21b0710c401c16e2eb15c170051207001, 0x8623b16e0300ba1cc1401980d819e, 0x1bb06a1e312d2b01931992a409e173251⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked772 : Irreducible (OMA.S_oeis_a002893.g 772) :=
  irreducible_by_cuts 772 769 cuts772 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked774 : Irreducible (OMA.S_oeis_a002893.g 774) :=
  irreducible_successor 773 (by norm_num) (by decide) (by decide +kernel)

private def cuts775 : List Cut :=
  [⟨739, 0x1, 0x117715615f19823f0970d629b29e0292e227004023525327e1a50810af2982282850161cc15021a1a31e20ff0f12741cc0e61ac10b10f, 0x2bf0010101cd21f0a22870f804c0a317a0191a01ff12f0672a306904616507b28101a04c0aa13619b05505a1682352e217d26416c001, 0x22e04c1810e41920e92bc16f27914e2820b11a626b0a90f519e1e31dd08a18d0731a32481dc09e13818828e28a2871fa00b2cc2ac, 0x9202924d20e1b91031650ea0e203b0e72cb08c1191ff1ac23408911704908a29714106d11c0192500a316a0e71630bb22920c27224f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked775 : Irreducible (OMA.S_oeis_a002893.g 775) :=
  irreducible_by_cuts 775 773 cuts775 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts776 : List Cut :=
  [⟨769, 0x1, 0x106215329518718c2a2164, 0x1222622fb1e202529f001, 0x20a502c03f1c50c9, 0x712591af1f82db2402a1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked776 : Irreducible (OMA.S_oeis_a002893.g 776) :=
  irreducible_by_cuts 776 773 cuts776 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts777 : List Cut :=
  [⟨761, 0x1134, 0x10cc2e20490110c50571552470292d31e201316704c14b, 0x1927404b16504e16303223c22b23d0991e822122d001, 0x2400ba1a907e00b0e114c2e103f2f1107073260153, 0x24429e11c09002116f2a12a82e529720a2120010e70aa⟩,
   ⟨743, 0x1, 0x105316b03326d0592e104429805f0d51102c31dd1240b423a19023402306413f08511a2d81de1300960462c12512881b811016e, 0x2662e20e70dc22503a1ca05602215f1bf0cd0411eb1ad04529a0501cf17f1532661921121ac13726d24f2e123215b246294001, 0x8b2ce2ad0360c922a2e42a81211dd1b22c21e80192bd1212a719f1b021117824a0b71fa15100f2222d713306c1971f7132, 0x25b1a51f92b901116724d24328b22d2bd0f82ad09611c13511f1652571db1ee20d10d17102f29a1080a22ce01315620223c22b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked777 : Irreducible (OMA.S_oeis_a002893.g 777) :=
  irreducible_by_cuts 777 773 cuts777 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts779 : List Cut :=
  [⟨769, 0x1, 0x10c826718a0ea0762740f615417e0c4, 0x2980c71051cd1012a00ca0a6239001, 0xf920b09606f0ba21309a09f188, 0x121851a72272a61cb01d1ae02c2b2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked779 : Irreducible (OMA.S_oeis_a002893.g 779) :=
  irreducible_by_cuts 779 773 cuts779 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts780 : List Cut :=
  [⟨719, 0x1, 0x10fc0e216c01f0141f72c70a108915b1d109f14223c1632cc2851d523506c2942cb0140e426425023a01b0981020861f60940f521e0d022c1bc0721882b10dc21a0151f70af0d520d27f1d000d16b1e71992cb06e0940e70be22b245, 0x22b1291062602bf0301751bd17515128d0e21151180400c72330d724502e07d2331af1c50c228921c21e15411622c1d409505013429c0f615901f0b121508f1d710426901019a0770f81c02b21a02c81f82ba0380ab1b00061d3001, 0xd21fe1e10be1ac1a423010213728007b0bb1ed1e10a509026a07003e00d08f0660162c905f0df0dc25c07a0e31b80c31bb1471a02250bc1c920122a2290962c922002c01713909008108922525b0d70240601482b40bb12b036, 0x20324d1de1ba00a01a2ba0a60ee04209c1c010a1560e61070c01d210f00003a08926317e1ab2660c71930880f80eb0a410225e0e91260031f61e62b20ce2101890d21b01d81ea0b828807f26209829a29b0f41ac1de0361a82b3133⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked780 : Irreducible (OMA.S_oeis_a002893.g 780) :=
  irreducible_by_cuts 780 773 cuts780 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts781 : List Cut :=
  [⟨757, 0x12931401dd09b1200d6, 0x11ed08325620503e1fe08f2c92b921715f1e02671141fa05413c08a, 0x13204309728d1bd03b1470230dd0ca08326a2a515f2e12a6108001, 0x5904a0242e31cd09218e12c22e02a0981380682692ee2e5271, 0x17629e2df0f61a31e314b1c90371e20180c310717812e1ac2d12c6⟩,
   ⟨773, 0x1, 0x108004206b23110a0730741f6, 0x24e2521a107f229055285001, 0x2940a71ac1ed14f0ee2da, 0x22606420310517b2b9166064⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked781 : Irreducible (OMA.S_oeis_a002893.g 781) :=
  irreducible_by_cuts 781 773 cuts781 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts782 : List Cut :=
  [⟨743, 0x1, 0x10460181be0830e01df15e0c40fc2521bb24f18616a2b813611904713922810124a2771ed05d23211b0061ef1d004c27a0b523d2a122500b2ab117, 0x1b62300120f31f60eb0e405f03c0280f62652741c90320ba0f81840442322e510b0ee2d12080452bd1ea0df0f321816c1150e62290d01a22a1001, 0xa51211841280c123029401a1001fc0d70431631da0bf1f810d1e51e31ab2ad0780402042840fe1481cd0a80d70d22631360fa1db0cb16800b, 0x2a71f40b00e11b71491601d11d52161fd22e28918e2351742a725e2450de02412829c15a1481d806a0430021550eb1ae0810ba05d12e22a1061ba⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked782 : Irreducible (OMA.S_oeis_a002893.g 782) :=
  irreducible_by_cuts 782 773 cuts782 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts783 : List Cut :=
  [⟨733, 0x1, 0x125a13711d1e62762331b82830071db18c16e1ca2060141b904f0ea1e810217401a16508110604523e1fd0f420d16b2c62a12cd0db0a118f29614601f00522c2c52250242631f104d0051fe, 0x11d27b03d18b04c15120120c2711f602712722a0a30ab17f28f0961ca1c301b2ad1101722c31000611a62be08b2bf2d609702f1f22942570a40171c615819e20e1532b21461352d4083001, 0x21f12721c23c1a925e09d0380c52680780cf00526d1760fb12d1d60422d709901f14c0b12d608c2562570851660382a228519311b1381410410281e01fb0811cb26803803122d09e166, 0x26d1ca1402d51b929f28e09f02a1d904f1521e91fc26f1161622a803602d1b118723e1d51f615303a0732971880f00860bb1a326d24617102819c28102f1e20711001d41f012e298246082⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked783 : Irreducible (OMA.S_oeis_a002893.g 783) :=
  irreducible_by_cuts 783 773 cuts783 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts784 : List Cut :=
  [⟨761, 0x126f0352d412a129, 0x11b31702d122e18328b0541282cb2572ad0a003201f2512e526a0f2, 0x13a0b71be17c13614d10b10011409919108c11a0341fd081146001, 0x8d2421c702402727d26400503c2242191051bd29d15029a19a, 0x7c0f30b80391812c91702a81e42660a81650f801410925a1de174⟩,
   ⟨757, 0x1, 0x12bd1760dc1d416421329802c0b20bb1622321ff1c92c60d31cb25f10c0220cb2bc00806323410a0bb, 0x351ea01823319519228508b1dd0ab1941a52ec1c62050452631101a218c0831fe2ca1141eb038001, 0x2151e615e1d120c25d26f1302d007110d0c51531da1ff0ef1e41af2020c928f2d809918318312b, 0x17c0a22b919c26d11a11b1f90fe2a820612005a10514a21f1552402b32d70e419b15f2761e41f2090⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked784 : Irreducible (OMA.S_oeis_a002893.g 784) :=
  irreducible_by_cuts 784 773 cuts784 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts785 : List Cut :=
  [⟨719, 0x1, 0x10540912be0b628d24f1ba20715229207c2672281a728422f2c125e28d0252b62c610e0b00810b60d71930c50331cb2c81881e616015e1972411fc0ba0852971c10d825e0e104c14c13e0af24417b0c905c1711ef1fb06d0ab1151bf16107201f00b0eb, 0x1f120a1ac1de2a007c28218119727a1d50611e528c2b51a82251980640971ba25a05008f2b22011701ad10e1450aa29623e1a013a1f216f23011c26414719b1f512c1061b40fe06822c12b04d0ce0991901ec23d26b1fa2b924518902c1921b827b001, 0x2520ae1be2241db28a14f1dc0740a421b1bf0f120012a0f901227f04117c2951df08b01b0562a114b1411f21b32a10c004919f12020e07700d2c120e0952611580b111419610103a2980fe0821720a02992980e91b41ef2cd0940a31031702312b9, 0x2ad16d07314b16e22324a0f627417e0590d320c24823f1090c915d01e27313d0371040f00fc1cb0ad05d10013d1290ea0db1a91002c92252102831862a707019f2421b222006019c0bd1c62792c824d2ad0f62260440a40791f70040e10162b60f51b0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked785 : Irreducible (OMA.S_oeis_a002893.g 785) :=
  irreducible_by_cuts 785 773 cuts785 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts786 : List Cut :=
  [⟨769, 0x12f10c9, 0x125213b0e91cc11a19206e26c07c0d52ff18a17f0772e8, 0x892b81223000520f625705b0d50232f41d313f0af001, 0x2e62d703923c22625414613e29011124b1f106f0de, 0x2a07a06511a1542ea04310e1670871de0191e928f087⟩,
   ⟨761, 0x1, 0x11e91c31c51ee1361fe28f1561200c425e08b1670c02aa20c0f80e20402651930a70be10912b, 0x27013e24d1592910040d626e0b30632cd0ab12c2932590651da05b0a20dd19b2131dd110001, 0x2d92e91ff0990e91771012d61c817916b1421410f41682360c924112629505208e1d6224, 0x1b723e0d729111f07107105e1510ec0c724d0232a40031101d315d2b728f0cc0f116810916b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked786 : Irreducible (OMA.S_oeis_a002893.g 786) :=
  irreducible_by_cuts 786 773 cuts786 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked788 : Irreducible (OMA.S_oeis_a002893.g 788) :=
  irreducible_successor 787 (by norm_num) (by decide) (by decide +kernel)

private def cuts789 : List Cut :=
  [⟨761, 0x1, 0x102e1a21aa28400c2322c01f229d14d1840aa17914c0641fb08c0942b914d14709f2541491fd124036167, 0xaf0ac1310180c81881ab08f1561c72f519226000409d0b618914903b1ff0a513924f0430340b02cb001, 0xa81581472982bb02b28f10129c2f625d1c625406013a2eb1852032b71f02dc1240490091da0cf1e3, 0xe31a801113501a1ac08926f21a24b11514b07901308c05c1d219d26904c20126015a2240d71fa2ae043⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked789 : Irreducible (OMA.S_oeis_a002893.g 789) :=
  irreducible_by_cuts 789 787 cuts789 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts790 : List Cut :=
  [⟨761, 0x1, 0x10a01dd0b525e1fd1b42e310011e1861e12752811fb0860f01a016a0651f22570d52881bc1060e413f233270, 0x2bb0b814912906811c1760c72301fc1b30351ae1d714c1d623c1f829e1281841dc0710f60912d200a259001, 0xd001626e1a502e12b2032070200c716016b03f00502a07129e2650b51142b104014814619c1151ae14d, 0x512120bf2ca2350b005f24500113a0321cc1fd2c111213f2580fc2a810d0842a704a01027322714201c156⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked790 : Irreducible (OMA.S_oeis_a002893.g 790) :=
  irreducible_by_cuts 790 787 cuts790 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts791 : List Cut :=
  [⟨757, 0x1, 0x10291702d82b50b82892632b11552ce0120500fb1a50b417213a07c20029d1881501790281542860bf01e03a0361ef060117169, 0xc0541180372721b10cc2442722851541270a02c61281050011582171b80731c205315a1c716e0320940cd06228822c2cc001, 0x2014b1490dc0a72b107e1861620392461430c92dc06221310a02a16a2231c12681bc2c618d09d2ea1dd1832e11750fe079, 0x24e0340881641d123f21b1330ad2c70bc28e26e2ad2d90b72771090a50061e50a81522ac2da1f21b71bd06d00d1fc19b00b1f8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked791 : Irreducible (OMA.S_oeis_a002893.g 791) :=
  irreducible_by_cuts 791 787 cuts791 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts792 : List Cut :=
  [⟨769, 0x12e721a, 0x113b11d0970c40ce0762ca1651480cd0a02961942dd16717419408a0c201315c, 0x17b17922a05717f21c1fa0632be2bd1e90a814d14b2e51b906c1601fc1c6001, 0x1681a41042a81b60d50920520531e90b016604d2961af19723d15015707e, 0x1bc2300b71c001d04127727a0e601018d29f2121232b01b812d20b23d21002f⟩,
   ⟨787, 0x1, 0x10322581aa0b00fc, 0x2fe2aa1462e1001, 0x22702c091076, 0x1bc1d12501f320c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked792 : Irreducible (OMA.S_oeis_a002893.g 792) :=
  irreducible_by_cuts 792 787 cuts792 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts793 : List Cut :=
  [⟨773, 0x1, 0x101b0a02880be06d1f517807c1472d91f42531750380b518e06a0bc23821e, 0x6905f2dd16525b09e1da26d25c24b0e81d01aa1540dd2eb2a52392ea001, 0x17f1350490651720062551f21ad03e19b2d50cf2cd0700730fe1d70a9, 0x411262032e520915d17e24c1160e50730d909b26b1e41d30510da035047⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked793 : Irreducible (OMA.S_oeis_a002893.g 793) :=
  irreducible_by_cuts 793 787 cuts793 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts794 : List Cut :=
  [⟨727, 0x1, 0x10fe13704f10924e1fe2112a114e2cc0922982ac0830c00e122501f2241b211128b26e19a0cd2500ba11923e03c2d004e0a22d414904201d1021ac29b0870011ae2b80ce2b120c01527a1741112621710532a00981d017a0120490f40150dd02f0701e21fa, 0x9b2651ce2b12a31730da0b82ae26b0e20741562192231c81840860841d81771e11070ab2b60a62371961f91872922b000a1882781d72b30d30e507d04d03e0cf04908407109c2d001617319617e0810902032be2111350bd06901e0712bf1890e51d9001, 0x16a25c1e70df1412ba1571041030f123f1f714b13f0ec21b04c1471df1c00101351671590ea1dc1ed24f17f2d20da1651e605f24d1340c817b2812880861b00fd1860ec28b0e42cc09600a1a41ad2c819801924d1f10542611dd2d00221ec0c928f140, 0x16b28d0b31f41cf2b12020282701710fb08d2622b810e16b03304413a10a12929319c09423e27f1181300ea10103f15e24529e2971882040120d42422ac18c1c321f21711911012926b0392131cc2c81a81f329d21a2601a013c2671a526a0411ac0eb0e3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked794 : Irreducible (OMA.S_oeis_a002893.g 794) :=
  irreducible_by_cuts 794 787 cuts794 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts795 : List Cut :=
  [⟨769, 0x1, 0x124705e23c2da2872202ac1d620b20710221808711f26c1432bc2fe17a25f18f00316f1b62230cc, 0x2ea20b03b2a128c03e2dc09d1fe09d08f2210331970bb1060fe0dc00a1941c80bc1d329a0ba001, 0x5128525722e22b0f92582d00842c31912580810ce0891281040fd2162cb2ca18d1a328d2e7, 0xa319323b1cd27b0b21b51c801812d21a0c11e62ac2241f52a80c60f710515900f1171220c71ab⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked795 : Irreducible (OMA.S_oeis_a002893.g 795) :=
  irreducible_by_cuts 795 787 cuts795 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts796 : List Cut :=
  [⟨773, 0x11c2, 0x12602b00f327c26202110707d19d1572fd1241572c322a13624f03a2130f903c032, 0x3424125b02f0672370672bb2640000b42311c722a14009200e0c30c90ff0a5001, 0x4a0041ad1c80a40241e00b002d27313b0a31dd1cd0892601cb23c0a62640f3, 0x11006621011d1762a50932811650011061480c41d71ff1381de00203b18d102261⟩,
   ⟨769, 0x1, 0x12b10c500317a23322a18901f25826c0c821906217a0ff2b61e92e62d52f82460950ec0682aa12b276, 0x2d517421711624509b0b112615324a2d01f41df26c0bd1182740a72181e414d15023526d033050001, 0x1dd21405d0340190fe1dc1960b72392392400722050d21072002c124f0682c50ff2582f101b108, 0x23721617a18f1bf15f08418c01c0641ed25002c2ce2081bd2ef1c32f41781942fd0c02b02882ae29b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked796 : Irreducible (OMA.S_oeis_a002893.g 796) :=
  irreducible_by_cuts 796 787 cuts796 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked798 : Irreducible (OMA.S_oeis_a002893.g 798) :=
  irreducible_successor 797 (by norm_num) (by decide) (by decide +kernel)

private def cuts799 : List Cut :=
  [⟨773, 0x1, 0x12432972f221324f1c920c1bb2aa21e2180361850b520614c0ee2140f104f0de06d10d2ce07f027, 0x21421212020413b2d904406b2332ce2542fb0041a502903b2020ca21022b0d82482472820c2001, 0x19213f0fe21004a18a2982232bf2f721b2c82d417212f2e012a06526b1131f12df148282185, 0x21f2b52e615418214e25b2e02751550532ec0a809811e03d1852970751fb0a92e214301e152191⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked799 : Irreducible (OMA.S_oeis_a002893.g 799) :=
  irreducible_by_cuts 799 797 cuts799 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts800 : List Cut :=
  [⟨691, 0x1, 0x110c25006505a21a11d10515419723719908413d0431e21961b40660f621105f15f03d0991ec01323d27709e0820612251410fc04e1e61cb0062a10fd26d06419300d0da02b0a11940730090d90e311d24012a2721ce15510e23b07106901a16b23225b01013812205a27601127d14909427f1662940ea0d016f0bd1101d509b1c40222340ca1cf0771422000031d026700e2951810ba1bd02b0ee26628119e10d25b1c1, 0x900710e01331581682ad08b11c2b108011e01725018821e24a0d50ef1582aa14f0750a91670f422f1c90780a401b2640db2391292a00a812206307d17010722125f28626a23423b21e2560f828a11e0fb1c327926115c1fd23f06e28d1191620731092b00ef05e16308b2442520e903f00602226c0c92370cd0da0b80882392022491032a61e50b51fd11f14210905b0e408209409d13110926220c16818d03b1a7001, 0x23628a16c1ba01418827003d05e10025c21e11825a0071c32680fd15e18517916820c24604121f28418418e1bd0d51012392010ed1ca1472830590420d10f62701841880610e51701350c32a809502e1de1aa26406f2371b82500e40e82742231811fa1a017b1ee11d0cf19108422925f2941892a403f08d17f07e11617b0ec27c0f10e52ac1320bd0d32af0d308211010a0d60591d60771c80e31ac13f1d723c29c, 0x2940a61ec2720a02310c125821e1f312703c24729c0aa2641820db2af0ed03b12c18a14e1cb1f90e30ce00915503a27c2850ad0650e11e60cd1d12b200a00610c1b40500730151c41900cd03b0ea2ae05904a07316a2ab23a08124721c17d27206d23010a0fe2270371811330bb26d14608a28921b15e2a007714e2650651c51f42262031330392071350250f304d0ec1b01f215a10320c2841082361be00214121d26a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked800 : Irreducible (OMA.S_oeis_a002893.g 800) :=
  irreducible_by_cuts 800 797 cuts800 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts801 : List Cut :=
  [⟨769, 0x1, 0x11fe1811a713e11f2e30440030df1302d821822e26a1bd30017522a2480790e80112f602721911b14d0940c81a211009e, 0x2a91f025f1c025e17704a0de2c61bd20e0112731810101cf25b2c613f2310ae04218e2721b31061a10c6031232103001, 0x2042882ea1cc06c03f29424627f0df1ff2cd15923709715928a2f40221440b309a2d618f1941f400e15b29d17c014, 0x2e70a907a2dc2f11f522c0a904e2ab1d805d13f26f0391dc08516107301f1a216c26329f10a2b12f31931d527b25d041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked801 : Irreducible (OMA.S_oeis_a002893.g 801) :=
  irreducible_by_cuts 801 797 cuts801 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts802 : List Cut :=
  [⟨761, 0x1290, 0x11a72682cb1840d71132401170242632f009a0db0c12380111a204801026302b2eb1a21e721428c12415a2311cf0f20870f61f312f0162dc25a0da2d1, 0x19027827422711d1a41842cb2d41811bd1472ab1502cf20c07e26e2ea0c80d82841ef15d1f72c32c41442ba25f1180711201d40cb0f61d40ef152001, 0x25c2311c605c0e81432870511402ac0a703d10202c12f16000b20724d26a2d50a81732c92da1a013c0522741a103d2602ef1e51a124828d1c71e4, 0x11c1dc0ca25926916400c22f1252f325e08511c0cd2720e00b31532610da07302d2871552a705b0e40e72881ff2eb1a80930351b21611ec1de09e18b⟩,
   ⟨797, 0x1, 0x103225819609c0fc, 0x8a2e91322eb001, 0x1190b42c108e, 0x10e2a40220691e4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked802 : Irreducible (OMA.S_oeis_a002893.g 802) :=
  irreducible_by_cuts 802 797 cuts802 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts803 : List Cut :=
  [⟨691, 0x1, 0x10d40360961fe26d09a22612e2891e41d617522603016b23824c2531c914620014003e1fa00505f27012d1ef1cb19e25d0d20090851941c40dd0a906e1a613c1a82950de1bd1c502e1d80250730662080ac2aa0ff01114310720015515306721703f2340aa27519907705703720724807d27c1282591df12310b19622811615426619322424c1b41a12b107629d06700504b14f2921880791ec11a0fc02a1af0481dd10224b013195, 0x11a11b27c17e11c11a0ec17d20e24e1540590c911d1e212121212b0c32061c404c2700601b629e1c821f27a1d41af0bb28f2042971cc0d20ec1831042502220350bd0d326114121d13900517c00218a0870b11c202722724502e1a81981cc01309c01b08c16000f1621fd0a70cd1c21840f20a12950b21781771490ba0f624200e00e0c30ce2710c704b0391b71c90a01b21bf0a925a10801f2110c028020814d28a00e29a1df001, 0x1af1720731e31951ce1491fc23d1ac05b06501e1c81de1f11e71e91600b212f22f00314a1c210f0621c50891a517b0c919a0e725f17d29712f1472761a32910042a312b22b0a415304a1251d223f2b219e0e90cc2391d61330982690bc04e0550990af21c23e0662592470fa00127d2a01821fc27826601020917608006d29f1520791a712724119007b0dc05613c15d0da1cf1950fe12720622322409f02d1530e51b60ba0bc, 0x1a61810751cf20a04e00f02b0561330d60c902023d1c31eb2632a02752501b10b70832a915429e07d0cc2b01700b316d01f1b40eb0d90620430da2a01a915b2a508704705e0d81af0c521a1281af0a60a81f32a424d12e10c04626417419a0472642381f31be0d521f2000840c528c0c80531d31260050f40280222742161e018d24f27615216b0cd1301d80b22a011025b26426004601a24a20e13b0b320b17d1521ae00805d16c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked803 : Irreducible (OMA.S_oeis_a002893.g 803) :=
  irreducible_by_cuts 803 797 cuts803 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts804 : List Cut :=
  [⟨677, 0x1, 0x11b70381bb1242870b503222823708013e0f80430a525223d1d01d82a009508f0130e82340c512a12e1d227213123f2141a803b1a705e21126b0d22171e61fa28b06e04712611e2770680f829d2651640361b527228514708a07e1d20c102007f21f0321e71be17f1780ef2321ed18d10317403c18c0fa20f2280ac24b29908108929311a03724e07616b1971ff18129b07004b0fa08f21023b04722901d07a0f900d00e0190b319d0570080691ab28d13116d06806d1a301520e1cf0d800b, 0xf429d0ae26628a0750512640281111c102816a1a314e10003821606c28329002421614b17c15229716319e2240bf15e28011b1780570121050900e30e21940f71001a915609703008119e1c328c0010c51850401271290ad1830731cf1b208a11112b1fc10c1841311e20c025f09f2a01c729625b1492861700332300260000521fe0310170f42601a922f12909425b0841aa0460e914f1ee0500e71262890ac0db1a005410a22c16b11a0a11e61ca04d16526121329d12209818d0ee001, 0x6d0da13804e27826a23a1c915f07325906c29d2341f724a28c0020de01d1bc11424a0e500a2240090542570d521e1bc2a22430f329815f1531270a708f1ea22317c28017b1e821610219114a0c102628607d1442731e40ca0690a404d01719c1171d41b50320d21bf08b16b23108107107006603712a03810119007a05c11d20d2760e712a1651c51000e228c14b03117026512007c0a106a12f0842570731ab1b50580bb1041401480ef2921e016226204523004606414e0bd22a09e, 0x1180e10a215e0641b324c23f0b617d08127b2061b80b80b60522670910ad1d50a427a07310f1f91d61f50a203f1be16f1292a423002b16b1221241650dd0a310215b1971830021d51a01a20ad2860311ab15b05e2230fb0711bc0541d102f01c0571d00d72191b225e11123604029f16400413924b22d0e203523f19009710e1bb0fe1471251650221e723827e24825018105523e28b06402628f12c1f20a704600c2a20280f01250301b51f50f11ef14b2601880121091db1f826e28e06f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked804 : Irreducible (OMA.S_oeis_a002893.g 804) :=
  irreducible_by_cuts 804 797 cuts804 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts805 : List Cut :=
  [⟨769, 0x11052c906a108, 0x101820817228f1321cb0d21610902252fa23418628404b1830131ee0f91ef23d1680a12801e72d023f01e131072298189, 0x2f08b2df17f0b628e2a724e22923000a0ad09f1ad1f40b902004c24f07f28b1260d40780c70b80a927d0000382e9001, 0x1f224b1b80cd11e2ca10c2c929123a04c2dd0af22706e21a10d07500606322f1ad24e0920df0e50552ec1232ba108, 0x312641062840802c71a32b526c2be0a52cf2b813e14e23726d2f90381ea14d2c414716529517a12c2360de1f112b215⟩,
   ⟨761, 0x1, 0x10432812e823e08c27a1972040f221706f1e30c129608f0bf23819403a1911640d21282e119b1be09b1b418f07e10a09a26b0dc0162e401b1e312a0940eb22d28326a, 0x23b1621521481850d20761451af0e916903113c1262652381e02461dc0d71f811e2b60ab0b80f62b50d12220f323a0fb27803625c2be15500421919b1ff02b2b6001, 0x21f2f40e40531711a20442581ef01127a10328a21c1162340151490d71b913805503502b2672bc27b1f813620a20a04509f2d82941c40851de19604006d2b31c2, 0x29b10401813b1dd2112530d61d527e0692b008817b0b60300e62372a112d2bc1271431a608422627d01b0b40190461e72e12962c901a0211370e30950f90202040dd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked805 : Irreducible (OMA.S_oeis_a002893.g 805) :=
  irreducible_by_cuts 805 797 cuts805 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts806 : List Cut :=
  [⟨787, 0x117b17613807e1a3, 0x11570d811c0321a01ba18f1d21df1c517511e0b9217, 0x1982b405d26a0da1f817c2be01d0d421d0aa1bc001, 0x4f1dc0e72f10a11431851d71ae16c0cd1b6032, 0x17c13a0d604a14d2560b72462db2ed11d2222bc080⟩,
   ⟨797, 0x1, 0x10a225b03312e26111c264317003, 0x2f222509818201720b08927b001, 0x2190f303a0960841ae2d613b, 0x800751fa00818202f26510003a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked806 : Irreducible (OMA.S_oeis_a002893.g 806) :=
  irreducible_by_cuts 806 797 cuts806 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts807 : List Cut :=
  [⟨773, 0x108a2e01fb, 0x12742611d81531412a407710708e2ad04f0d62ee0fa2920c729f22512f16d2a730021a1d012d2611f41c2201232259, 0x10b05203f0040852ce1a225b21804e2c119d1c427e0e608617627a1de03d26d04124421311e1292f426d13e091001, 0xbb0301cb0380e920927414b30003e2d32391eb22118c2b62080d119128c2a80ae1141f30a230406928e2182e5, 0xaf0251df1522cd09b1692f90292632361ca1a114b06b1493042ef0731ab0b41e40ed2c92fd2f2179103078204258⟩,
   ⟨797, 0x1, 0x10c80c311b0db02d0b51a828712c289, 0x1d718a26b0d112f1dd2b62f0255001, 0x17b2e514f08e1dc098207194203, 0x2bc23c1e808f30a2e71aa10e1c620c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked807 : Irreducible (OMA.S_oeis_a002893.g 807) :=
  irreducible_by_cuts 807 797 cuts807 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts808 : List Cut :=
  [⟨787, 0x121f, 0x11530f90920760cd1052af11120430c0730342a32232311b92e020005a278, 0x3b1190aa19325e21a0f318b0a91ba0780f22e912417b29107122d1c0001, 0x23f04b1820d309f00d1a119e29e0861ef0ed0b203a0360fd19c13d0c1, 0x2d32b41b60b30170932c61493002711d40710cd20d0791a30bb2970a5075⟩,
   ⟨797, 0x1, 0x10f22680951ec2ed26d1a12801341a7057, 0x2382bc1362712142913001e023422b001, 0x90670a02641140962692a81ec263, 0x3c1350060b02a005b2ef1fb0fd21a2c6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked808 : Irreducible (OMA.S_oeis_a002893.g 808) :=
  irreducible_by_cuts 808 797 cuts808 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked810 : Irreducible (OMA.S_oeis_a002893.g 810) :=
  irreducible_successor 809 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked812 : Irreducible (OMA.S_oeis_a002893.g 812) :=
  irreducible_successor 811 (by norm_num) (by decide) (by decide +kernel)

private def cuts813 : List Cut :=
  [⟨787, 0x1, 0x12350d71e327625005f2232440141b82531a82b402e00b2190f923a28d2712a62f92020361a9250, 0x3906119c28515a2b305e1281f32661be10612605025a21605405b0fd05923b2e10f51130de001, 0x21d1300ba04b1992c00d02343061cc1351a820402c16b06d1bc1a428914c31126f00a04d0f0, 0xfe2932150952f52c01b82561d62b60251a23120251d72152531b91e92911ca2851ef0a71d11c9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked813 : Irreducible (OMA.S_oeis_a002893.g 813) :=
  irreducible_by_cuts 813 811 cuts813 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts814 : List Cut :=
  [⟨727, 0x1, 0x125621415604b21a2b81a82020862b22642300aa23d0c020e01123e13016015f07a2bd2a41a60962ad27d1f703900a2500af0de2311902d52c727609812d22004c27711615d0b907c27a0b10bb09f21414c16703e1182701201ef1f21e91861a419a26b04c2ac23a1a60b00e121027d19719726a0651f42900c71222b129f1eb1db052, 0x1492270cb27529c0091601561b41272bc1f02300bd1aa2c626420a20d1991fb08d0cd0b803b10318d24c11228d23e16122c0802921d41290bc1a91160ad12c0e31eb0cb2ba0a02860b712609726e2581a800e11a07e05f02a0000880c915b29f01f03909d0070570200ab00505307d26214e1ce2632030391ac2d50bd186073081001, 0x6809a12708400b1151680da2b709616c0e50861f914b2ac13f04a03007c25f12f0f41ba0b92351f12561640b81b411e25a29919213100414e16519b1fd04b24902a2460870a012d0972181b71842540832cd0461e80c02320c514005c1341d01a803a2281dd0cf2740481e02832032082990831a610b0811d11b00ab15a14c060, 0x1f12af18e12b0ec1611f00712a718713c0f910d2410f604c16d0b324706f27e29322125121a1f01ea2471012aa1e006422c23926321d1f00760da0f71df05b0cb08c2941bc09a0111d01491ee1c920809f0e81801be18f10417605e15f1ec0412111fe09522707f0f715a0c310818a2ae1900e412522326f28103e0670b60ce055257⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked814 : Irreducible (OMA.S_oeis_a002893.g 814) :=
  irreducible_by_cuts 814 811 cuts814 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts815 : List Cut :=
  [⟨809, 0x1, 0x104821d2cf17b0ad073, 0x532bb01f2562e1001, 0x2b422f1b22b305f, 0x2ae0db1db31526c2d8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked815 : Irreducible (OMA.S_oeis_a002893.g 815) :=
  irreducible_by_cuts 815 811 cuts815 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts816 : List Cut :=
  [⟨743, 0x1, 0x11001c328f0241e32b704327303f0161250502e026312b0e92c028e04616b1452b813019e1142e208d06714b1491d51c72822b115017b0822050690290c417713f1261290c405e04427808f26a1c42630de15f04117725a1760c014e10b0d70c119312b0b40382600811991c5261, 0xcc24327626f0351d22a90ae1b10d52cd23300108e0d410c09625619917d23b0f82771750641591751d91041310b022c10c1d62b61e30ee16a16614f1fe06500d0ce07906c2c21ad1bd1ef2922e311b2931a31ae03f26425012602a1df0fb2090672e520d04111418a1bc1e7001, 0x23727c0bd1ac27a2d12ba0ac12a2341481f32a31fa06316528516d1ce14127b16a2722121fc1772282360771350e429d2630b30d227002e27706f1be0f32290082b52620c71cc0b80950812c117927319a06c11c0790832880f40b62500ec16521c19001020f1a619220c051, 0x18126306c1f621a14b1461880b827020d0d41051fe0e01120600581270bd1f425122a0ca2d10121ee1ee26e2c60552942341b10ba0b31fd29019f14314a2a314421e1321d527a1882dd2d01d128f29e1be0a21e72830b60d10390500550902cd2ad05a1461431be1771791a915e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked816 : Irreducible (OMA.S_oeis_a002893.g 816) :=
  irreducible_by_cuts 816 811 cuts816 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts817 : List Cut :=
  [⟨751, 0x1, 0x11c308d0c92780371eb0351020680251a51c90b50c41661cf2d41020220322cb0eb0611241d32d50280a22811152120551e02d81bc15f2e91ce23f0991160552d224108c0512222231af02809d0681b41051951a32130e72431dd1dc08d25d2b629f12d, 0x7e0071671672930d41ba11a13f0562e200405e17c07812b0051391d126e1e305809e0f829419a15905122c22b1522641e112c11c25c1102b51bd27a1950f42190341ea28b19307421d01c0a00241ac2d61b114010d1152e800719726006e1ea12c001, 0x2e825b07c1622830570911eb19e1170860a32e526900308402d18322d06826a23407a20e17e08d2941662cd1f202304d1b22591f82e809d11509f2780c92e009f23406d05a1b52e709a2ed2071451901070d711111e2b813e0c825e2a92690f3062, 0x7405f1f92600762bf2002b829622b28b12c01f0c129121e1da1a71c413918e0552302521761fa1d51660e80e32a41fa09e06a16a05b23022906d15618911920f0902230382652ed0eb1822b52072ca11c10d2920cf10c0ef2861e218c1040ba1b3244⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked817 : Irreducible (OMA.S_oeis_a002893.g 817) :=
  irreducible_by_cuts 817 811 cuts817 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts818 : List Cut :=
  [⟨797, 0x1197, 0x11db1560f827a29c22d04f2f316c2490361c412e0f510d07618c19b2d2234, 0x21e1a40a43151892ba0e118006a1b621330419f13f14b08d0bf211142001, 0xe52891850ea2363010f90b311713f0cb17a0de1f908d1f508f24b14e, 0x27416e1a31f800126a2f00b20cc20110b0fa2d61730fb25d07308a0822ac⟩,
   ⟨811, 0x1, 0x10620d50aa25301929f0bc, 0x1d11f511b2541d62c9001, 0x17d31d2fb0f62b42cc, 0x2110a31040072ce2de2d5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked818 : Irreducible (OMA.S_oeis_a002893.g 818) :=
  irreducible_by_cuts 818 811 cuts818 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts819 : List Cut :=
  [⟨773, 0x10fd1701a0201, 0x107201314e1951530bf09b0451f00b410428307908309128802e2f80c00a830429c22421f0a42bb1820091062a815d2b515a0591e600924c0b915719b018064, 0x17701a0372e510525d04703508e1bb0362142600520ee2cc1112681c50720452b70e502e2652b404312d2320c715409e26a0aa1000b124e10e1ae261293001, 0xc12812621232df0292551360a512206a27d0d208f0dd0f12e41861970ac18d2581ab26908e0121bc0fa2dc20f11c0f507509614b0f92d11ae24725f27f, 0x382241e901623219811520110a25c2b72412382e01f803527b28223b23612518d0ba0250bd1c61632b112515405c0bd17625426411125b13a19d2f71e0096⟩,
   ⟨797, 0x1, 0x10ab23908b3161040f40040732ad0a70b51e80232e70312442b005431b1100e52bb, 0x1492190bf23429d2861c408f0c62c121d11e0fd12a2391bf2890a809e309272001, 0x2c92c81d331a26217b11d03d0eb0031c00da31625024d14630202907e0730dc, 0x30418f01623b1c800c2f024229c3032e90e81242d41d30400ea07b12d1700f72f8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked819 : Irreducible (OMA.S_oeis_a002893.g 819) :=
  irreducible_by_cuts 819 811 cuts819 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts820 : List Cut :=
  [⟨809, 0x1, 0x10f216002b25a2ca0bf22923906d17b319, 0x3001161bb19e167121049009305237001, 0x5f14c28907027d2da0112ef2cb137, 0x31208406206919e0181d12f62f207d153⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked820 : Irreducible (OMA.S_oeis_a002893.g 820) :=
  irreducible_by_cuts 820 811 cuts820 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked822 : Irreducible (OMA.S_oeis_a002893.g 822) :=
  irreducible_successor 821 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked824 : Irreducible (OMA.S_oeis_a002893.g 824) :=
  irreducible_successor 823 (by norm_num) (by decide) (by decide +kernel)

private def cuts825 : List Cut :=
  [⟨761, 0x1, 0x124603424609608a00c2ae2e726a0be1eb1f42e308521019807b26e18f10704310816819d0f71d41251990a72bd0dd0ec0ed28c2e329d2b023f1441121cf2372a010026a2511f200d23b03305b0bd28b02f11b10028d13622315f19c03c0322f2, 0x9417513410c24f2ad2781b10a600319d1992ce02605a0e80270431bd08c0de05c08b0b82dc28f0c518f1382d80192e205710404f2f425625d02f28b2ef05e03a1272bc16d1d910426a28707d0991e622102627509f14c18d1b210e01b0b3001, 0x16a26f0b22a516f00318b0181c02f71fa05210221b25e26c0a22b60f80b916d0082f724828b2ca1860ab1c013e2280f61062c61922d625922907a1060cb12d1300ac0d00222ec0eb2560240c32cb10d0601e81e409c13a2830db1d027b070, 0x29d13403a01d2950952ae0fb2b81050f109407525c04429a0a820d08929d04127c1f625112f2772572b12ad1141941af29e07303d1b213e0ab1462300692a10a322d0eb1e92b62682de0b108811f26e22a1772a62cd18d14513a0e22b41f01b1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked825 : Irreducible (OMA.S_oeis_a002893.g 825) :=
  irreducible_by_cuts 825 823 cuts825 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts826 : List Cut :=
  [⟨797, 0x1, 0x10582e010b14a0d309e16530414c0690fa16b2bd0512781a20731333012b204102112f3102d10791402e7113, 0x2fe14d0f120e2380fb11c30b30d2a52680251682b81633021b110f0dc1eb06a2ee0ae1821460762782c5001, 0x622c711224c0bb1681850471411b830b14017b1710a90af09e27b22c0e10a517d31213523c14e1a12bd, 0x19f0a60590800682592f10d92070183102de17b1cb21e25b0391601670280421b41350961470ca27830711f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked826 : Irreducible (OMA.S_oeis_a002893.g 826) :=
  irreducible_by_cuts 826 823 cuts826 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked828 : Irreducible (OMA.S_oeis_a002893.g 828) :=
  irreducible_successor 827 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked830 : Irreducible (OMA.S_oeis_a002893.g 830) :=
  irreducible_successor 829 (by norm_num) (by decide) (by decide +kernel)

private def cuts832 : List Cut :=
  [⟨751, 0x1, 0x11632dc29d2be0ef08a04d0f00c214a1b001901510f0d927c1ff1011f902b2201e306424d27a0b10f701724503811620913a2640af0a618e11a0052db10d04527f0442332e100a1e00d11582031ee08317b1822222621c41130322d302c00803d1fb06c14f1592480241570ee23f10e1d71840e30c327517602c, 0xde1e90100cc1d82e50c322101803a0a41831af0e82ed25902504a26b19826713700c2182160860332c21d908316c27c08122312c00814e12e24b0f022e10415901f1362270b81b50101aa2cb0b20cc0e32040460912882b10691e106c0d829d07007c13e0fc08b0a41ff2ad1dc2e823523a12b22e27318c001, 0x1730802c31d711b2b129b2841bc2672042eb0a50221341910842a604502125e06c1331f31a12e524408417e2c817a1d812713013a08f2a013d0f700d11f0140df0002da1f926c08b0b80cd08f01404121f00c1ec2190341492b02b105f1a72c910f16918006f0f603411e2951e02b114f1351e804d2c1118, 0xf42302321452c713f0771001150980ab2d11a517a0340460472032a72571341982e418c1f72ea1dd1ad2e708712119502a0e11511b22d716101d07106c0b80612620bc0ca1ff26919912c0a91831980e504528118f07e1d41a629822d1f203f17f28a2a811b1392e418603005f1260df0830121e400e100009⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked832 : Irreducible (OMA.S_oeis_a002893.g 832) :=
  irreducible_by_cuts 832 829 cuts832 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts833 : List Cut :=
  [⟨827, 0x1, 0x104820b22d025322061, 0x1ac05403620e2f3001, 0x2f72f015925303e, 0x1ee2962e915b17a174⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked833 : Irreducible (OMA.S_oeis_a002893.g 833) :=
  irreducible_by_cuts 833 829 cuts833 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts834 : List Cut :=
  [⟨797, 0x1, 0x115b0992612a614d0c22ec2e51b305018c0560290a50731ae1a61692612c62a115d1aa05908a06314c1252a825f0811a608e0fe028195104, 0x1b80ba27007f18e04f2821c409322d23e2152190082931180432350783170621d212b1e52891660420232742a820d1d22e81762c21c2001, 0x11b0de2be0d527e2ae1b011f0a72f70500f013c1cd27c06712f18a0200662361d52381f82e51de2820bf16508c0bf3010882ec1cd0ca, 0x202371ad20827301c23d22d1f22412240a500a1a91d80d02863130db29f1a60ec0f30d52392dd1f92a307609b2390ed29630a3090e00f3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked834 : Irreducible (OMA.S_oeis_a002893.g 834) :=
  irreducible_by_cuts 834 829 cuts834 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts835 : List Cut :=
  [⟨827, 0x10e4, 0x12d70d506100813d1d022d, 0x24f1a421c1d02b2064001, 0x361d31d328c04a0c9, 0x24706f2312210fc0a61b4⟩,
   ⟨829, 0x1, 0x104820921b33c30e05f, 0x3910a1fa2062f5001, 0x16d1b91b325a164, 0xd919d0601e61190fb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked835 : Irreducible (OMA.S_oeis_a002893.g 835) :=
  irreducible_by_cuts 835 829 cuts835 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts836 : List Cut :=
  [⟨769, 0x1, 0x12072b90782750542a310b2c80cd2842d11b41401fc14401409c1af0a62dd2d720204926d29418e01611c08f2b305f2d520a28f07c1ed1a22961f62de0580ed1f50de2630832b606c19b1e626d04a0d43002571682f71fb0202330090361d8154016062036, 0x501292a42d203826103f26b18b1fd1451dd0f921210300f05e1a31dd11303a17a2ff0d92062b61dc2502251c504303b22b2ef18d1de1ee26e1fb13c2511d924c2890821581ad29d18013c24e0b423f03c04e0e90fa1971832fd11925802f0c311b0fa001, 0xca1eb21322216213914f1302b01460210df11917e12e2db14028001019102f21e0aa25c12920c0501ea26608725b1992932431642cf14f2112e60ab24c1e11e40382101361c608018f11e0802180700de29f16606e28223e18f2a72290ac2960fb04e, 0x12f0831860771ca26a1372c51cb1181b71d028f1de1252c32012b72f41761a22c01fd03326e08e14e1211901be11112d1d91cc12d15a02801d24719600720501c00e2890651b32022cb0da1930d104c2c801515905d1852e117115e0c31e822706f08d2a8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked836 : Irreducible (OMA.S_oeis_a002893.g 836) :=
  irreducible_by_cuts 836 829 cuts836 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts837 : List Cut :=
  [⟨761, 0x1, 0x108923029520f0d822d2221370911862660252c917e08b00f01b2900cf07414a04804f26d09608c19914b0e80961621a720621b26b16e12f1201ac2aa1de0fb2e22c80a91812901be0481d42d526e21916c0a02501260d124111e09d1be1c707517d1822e81a82e51412ea2c41521250f90d7, 0x22f07e06d1701fd22a25f0a713a2040c71690430b128b1af1360311a919a05105905120c0f102413200925b1cc2552bf0b30ba05006825226928c0d227c22f1880bd13010d19515e10e26e2072be2bf1a70cc09102d26b0d51ad1d20ee1371e92c419c25b09f08c1570821f72852c2270001, 0x13a1c916e22e1861912ed00125f2f30b61521711fd02f09522b26a1a710f0d227029718523e27b11b07601410a2f105211013d29b2c40d325104e29401b11b2052001861792a813f2120c81db0121c51520d30b00de2a00840310ce2f50fa22007b1e727706d0dd25102d19d20b1370f0, 0x1791bb1882401de19424d16218710a28100c1210b71d704f0822b62eb22f1631e107c23c2000341c013316c12b07711109301b2f40501540ba2412121bb03a2f81171842e82921171a824c05b2331ea2042da2390c52902190011f41910152351660be2a20b72391d32f11342b304e1e6225⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked837 : Irreducible (OMA.S_oeis_a002893.g 837) :=
  irreducible_by_cuts 837 829 cuts837 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked840 : Irreducible (OMA.S_oeis_a002893.g 840) :=
  irreducible_successor 839 (by norm_num) (by decide) (by decide +kernel)

private def cuts843 : List Cut :=
  [⟨827, 0x1, 0x12001880201642521231731be09c0b22160330421d71e30fa, 0xa0130b82100e809c1c208c28732c31e1f32061a413b001, 0x2a326b18f16d0f02e911d12a28d22b0442460c921b338, 0x11921410f08e13516f14f2452e31081630c01511a5035064⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked843 : Irreducible (OMA.S_oeis_a002893.g 843) :=
  irreducible_by_cuts 843 839 cuts843 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts844 : List Cut :=
  [⟨787, 0x1, 0x10ca21f0b90fc0f01ab17c02116e1c913411b02c02d1db04415f12b2db1b123f2640d621b1660fe04527f22e16927b27027927f13423d2341fe2192c604111d0410462292d61d603b1012962eb1110880c13072420b8, 0xed14f0762d415e07703412c19522f3122282722932b42dd2f011a16a1e90ab1521b220d14e19a2221f218b1862e21a11401d126a1d02b81182e927a10716b2ae0d323223b01e0ef2c00061a123c3040f407c249001, 0x2952c71cd2e803c21f2db11c1a530e2ed08d1a516a02e04b1802632e30200fd0e02471fe0280be2e712110d2ca28c07e2c80c013e2bc1342aa0e01561ce1712a605e2442e40c01ce1282b527418b2902320ae254, 0x3e0341d91db1c428229527f2d60590ee0b20930d30cf0642e51a71981030231651282ed20b0e215c08b1f809d1551071852870e12412711601532c118d29d0020c30bc12600117b0a12742e113411e2542350961c1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked844 : Irreducible (OMA.S_oeis_a002893.g 844) :=
  irreducible_by_cuts 844 839 cuts844 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts845 : List Cut :=
  [⟨811, 0x10fa, 0x11b826632627917f21a0c81be2a507328a2161d824515518306a25f1cd09026f0f702720d15c07524b19c2b208f10b01c081, 0x2c201c2f124a02422c2a81e32210e907f06a26718116310a02f13a15b0b71901d80262a806e1eb11e12515d18b30b173001, 0x22317711102420b04d10202828e13604319e1bf17d2950c81650420f60be1b727b0f62161700f62371be1d305b008119, 0x30d10a0fb3040272682842f40d52d023c0d92ef0cf1f412a08826219904c19826518308a32924d0b01c524a00910f0b71f6⟩,
   ⟨823, 0x1, 0x10910130292e70b913d28c1ae18319d1d10d12dd1a805d0f701e0f10380ed214037, 0x2d614d30d2431df0750d815111c26a23c21710e2ba0381621b72ca12a1af2a6001, 0x1d105d23406614d1971401460111c812f0fb0f12670eb2350090331ae045302, 0xf91482e72311ed11128432b3110fb2853350550e122419a1df18b25c13117a084⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked845 : Irreducible (OMA.S_oeis_a002893.g 845) :=
  irreducible_by_cuts 845 839 cuts845 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts846 : List Cut :=
  [⟨823, 0x12c530b0461f8, 0x115d0272330d432514630907705e2272cb0541c718927926a04415e21d, 0x2cb04a23f2ba0b71960cf33614810130a20507b0451aa22330d1da001, 0x7b05c2b02fd2ed0b310410b1df2b732d29f0ca2380f32d41491aa, 0xdd1562b305d15a2431351c915113c05618d2dd04a0d732f0801e30a3⟩,
   ⟨827, 0x1, 0x12d207a21331728d0ca30905f2282612543210c90632891b326904b329, 0x671692893342322e313f15d03d0f90802fc1fa26e25608a098069001, 0xf10e61b208a0961a22cc1f505808e15226b1550970e32f81f92d3, 0x10b10a1a02f130f0a83161092520143290c62712021f91ab14b225128⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked846 : Irreducible (OMA.S_oeis_a002893.g 846) :=
  irreducible_by_cuts 846 839 cuts846 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts847 : List Cut :=
  [⟨823, 0x1, 0x11491230e00d31d32ed22e2c707f1300422e115400d0fe28d19c1ff05d11d0d72622271f7, 0x710cc07f26b0a11190272ad2a827a0ad1fc1170a325e13929030d0cc0fc0ef0891ee001, 0x11d2e70fa0b01951491691601e827b24d1652530de21a29c1c30881943182902a1182, 0x26918d29216619723131823b01228423a21c2b010a1ff16a1912911e806507424b1422ee⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked847 : Irreducible (OMA.S_oeis_a002893.g 847) :=
  irreducible_by_cuts 847 839 cuts847 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts848 : List Cut :=
  [⟨827, 0x1, 0x103731325221f32b3282dc18b0942c00cf0ac2fa3232a131e3061380780891e2, 0x1a42ec0cd1a10c82c106427c1823012db0f40ee2cb334133036287248304001, 0x2ce2b22610b12940b401d2b52fa14932a2012021d12d22b01502760ce29e, 0x23e16324c07e1ea2fe18d1901971922720b410c1c119a24b0e70152d1133107⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked848 : Irreducible (OMA.S_oeis_a002893.g 848) :=
  irreducible_by_cuts 848 839 cuts848 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts849 : List Cut :=
  [⟨827, 0x1, 0x108d0750f22922413241ee2f42b504500127a0140e80fb21129515507102504a09b, 0x3e23312904408b21e1e521312426c2600ed0291663002462e51e63282e72ae001, 0x2d912c02f12921918330600d14206b2e60dc0d31921c50a82130621470710ca, 0x18513e1622cc1790a206714a2521e40440190873382d126a3330c92440212042fd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked849 : Irreducible (OMA.S_oeis_a002893.g 849) :=
  irreducible_by_cuts 849 839 cuts849 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts850 : List Cut :=
  [⟨829, 0x120a03f2253341c8259, 0x116815d26230b3090ed3350db05f03729b0c4219226323, 0x2940d80fc33911304310001601920904b1b02f41d5001, 0x2992b51142102ee26b02f1dd14d28a2592ff2dc299, 0x1c92440412df2f31222d401403315607f0ae2602f425f⟩,
   ⟨839, 0x1, 0x10f221333c2ad1b50cc1f80351de1412a0, 0x1471f127628f27a2a630e0b508e255001, 0x18020c0c82310cb10b3110ee284069, 0x6d16d28c2291a11ec1110211a61f61e0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked850 : Irreducible (OMA.S_oeis_a002893.g 850) :=
  irreducible_by_cuts 850 839 cuts850 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts851 : List Cut :=
  [⟨827, 0x1272, 0x120e1a610f15929f0d41d125e2af06827915501920c15a0fe2602e200c1e50c42d82e7, 0x24a1572991752011770ec30f0c214c10e0cf21e1902b306513a11008f09602412d001, 0x17a0dd01f22a1482821641392cc2510cd01f02f12d14905e2f414a1ac2a52130c9, 0x11d0c921306923d1b92812e20ee3352092af0f12131d93000c51be0f32a0211111136⟩,
   ⟨757, 0x1, 0x11052432b90240cc1e015e09700214214e07a00c21f0682d01e72de2070f20a214f0cb2c92570881b30641af11e2b91311792b612e1e92071c81282001ef17120c24414f16a20e10b11325a01910d1e10c01ef2290f729e24709717a0650061650f11c212e25107d26112929b15e2a815a1bf0730931db2021f324b25a08c12e0aa20b02f0de2dc2cc06826a16b, 0x2d025e0b81c70591991b70202ba13827822e24e23e06c1a50c21dd12206c0732530a60032330451bb2db03b1aa0420350f91d10852762aa0bd11621e1a80fa0271781452be0a61862610e32200d415516114909724b0402b20c61641d019619803d19f2e30d424a13f2970c50850ae27015a1e70e901e0002d600716e21819327b01817528009114d0a91f0001, 0x1b513224a2531c010506b2f30fc0b01bc2e028a1bd2610571260f10d40761092c91322e80492522df0070ae2a01340d61bc00f07314e1f42ab0e414520607816a16d24b27e16205a17219e2eb2f10760fb2951c20541f404a00c26314728e27209c17c1de1202e81d60f21692ee12f0481f11fd03411023b2170f521320a00c0581342362542b90c800e0d8, 0x121af2352bf1a70c02501b12401d603e14e1291dd1f22ea2901d90161480a40a72f40012931130690c21961952950ff00409f2ee15a0e00da2930951810600cc20721306221b0c028a2092230472830b40490962762070f905a0a82900c204f2e20af18d2562ee1090660280b91a52d82b809a14926c0660bc23b0210f729605808c0a80c72482d604e0c900e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked851 : Irreducible (OMA.S_oeis_a002893.g 851) :=
  irreducible_by_cuts 851 839 cuts851 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts852 : List Cut :=
  [⟨809, 0x11b6, 0x10181b40230b90c31d80bc0382bf2150741a825e0aa0281761dc14526830c0a60e20011c10fd1af0e12f520c12515224d21018d0fd18116a1b42c82a40b113e, 0x1e807c1731870e00120e00e801816024817c0fd30d02429b2be16f30a2cf21c11d0c50110730ec2fb0261f22520c01bc01003a2cc1222d820c25508c311001, 0x1ea1452e92a31aa2750e31dd08a0390091950d70d404d25d18224a00f0350992471df2180162c324d1d42631610150b52c42021a10911152a226b03d2de, 0x14e3080a71710e50291b72f41d90f41f010022729819b0361872880ea31e0d11bb2251351c92c725414907a0b613e00e09b1ff02d2720ea2881cb1f432729a⟩,
   ⟨823, 0x1, 0x10242511c01981fc1c115414c24e2e220d20409e2ec21502b0cd14e25c15624a0102e519016715c1790f026c, 0x2de2880000da0e33020d729705f03429a2d520a0f626b2850443311be02e26b2a02a130013a2122bf313001, 0x6c0281bf1951d30e00a101332c13218b1a707c15e0bc28d31e16810a31c2980152ec0e82182a32200de, 0x3243062572ed32e30b0d812e1bb30b1b50ae1ce1771cf18a2cd28800b2882fa23c0762f81482a205613809f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked852 : Irreducible (OMA.S_oeis_a002893.g 852) :=
  irreducible_by_cuts 852 839 cuts852 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked854 : Irreducible (OMA.S_oeis_a002893.g 854) :=
  irreducible_successor 853 (by norm_num) (by decide) (by decide +kernel)

private def cuts855 : List Cut :=
  [⟨821, 0x1, 0x129e01a0fc2e30d22072bd15315024f1b72e604c1a907c19d0771982a623e18411100e2c00ea07f1c52a00d62502ea09b06d15d, 0xfa1b00d703429e2f60890ef0c81292a40752ab0650a62231db1430172fa06102002025407a0171f32cd1be1e125c260097001, 0x2ae1d01ee26825d0c228f19b05320130d23c1fa28030a16e0c11ae27410a00321b27302a18b06708c30907b0b229120f2a7, 0x2d618018e0872692e91de23220f13c04d09219919927732b15b1e42cb2f10561fe13208f32818811a17816f2a607524410e20a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked855 : Irreducible (OMA.S_oeis_a002893.g 855) :=
  irreducible_by_cuts 855 853 cuts855 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts856 : List Cut :=
  [⟨821, 0x1, 0x13280df2d820209531c0df2221f60ce10c1160ac21e2491bc1ed0b80ac0ce30f19021d19a32e0e408c17c07911116c1e115025d027, 0x23030009220e16c16b2b20ff05c3281ea1170f53061aa25e03614e01618411232312e2ed1a71a60ff32c07e32331a2552ff00d001, 0xb601d19e0731860322891bc1df0b60fa0ce0cf25d00c12b10823713a1bb13e03620116b2440e805e0652f50cb0ea23e1772b8, 0x3201950e010423025c1a314916e12a0862e310811708006d2d731d0182fe0850222d313030e01f28318c05e28b0d101c1550392cb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked856 : Irreducible (OMA.S_oeis_a002893.g 856) :=
  irreducible_by_cuts 856 853 cuts856 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked858 : Irreducible (OMA.S_oeis_a002893.g 858) :=
  irreducible_successor 857 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked860 : Irreducible (OMA.S_oeis_a002893.g 860) :=
  irreducible_successor 859 (by norm_num) (by decide) (by decide +kernel)

private def cuts861 : List Cut :=
  [⟨821, 0x1, 0x12e10ea0511731a210712e29728528024e2812582520812a23263261c82a330725f29e2b612119105e0190c610e26b13506c17d18d0083220be17b0ef, 0x27608b2c70471832a61750742cc2281a81412421d710808007509807106a2380220f520712e2b23292900f40b82341bf0f302a2ef17f30a0fe054001, 0x2b71c52901cf0941eb1bd1852fd2512f402e32b1442812151392f12a306903e23302113b2e42c52172e20450c20b02100f403700922b0de2be289, 0x1072a127f0c11901ff0af0783242df09b0a61b42120dc21a2be0db3131c41ac21c0192f30321963031b630e15a25c21f2c629d22f09323318a3221eb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked861 : Irreducible (OMA.S_oeis_a002893.g 861) :=
  irreducible_by_cuts 861 859 cuts861 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts862 : List Cut :=
  [⟨857, 0x1, 0x103225811e0240fc, 0x15d2bf0ba327001, 0x2fe27a183046, 0x3040792213540ab⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked862 : Irreducible (OMA.S_oeis_a002893.g 862) :=
  irreducible_by_cuts 862 859 cuts862 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked864 : Irreducible (OMA.S_oeis_a002893.g 864) :=
  irreducible_successor 863 (by norm_num) (by decide) (by decide +kernel)

private def cuts865 : List Cut :=
  [⟨859, 0x1, 0x10481eb10d1201e2041, 0x6f00e19e18e313001, 0xbe0200f511f0ae, 0x18b2ee25d2ea15012f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked865 : Irreducible (OMA.S_oeis_a002893.g 865) :=
  irreducible_by_cuts 865 863 cuts865 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts867 : List Cut :=
  [⟨857, 0x1, 0x10c80980300560f726d0b517c0ef1f5, 0x18833d2a53283231d30001aa291001, 0x2da2c720108b2322d51e401c2f5, 0x14e0bc10810709d1f1164007046184⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked867 : Irreducible (OMA.S_oeis_a002893.g 867) :=
  irreducible_by_cuts 867 863 cuts867 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts868 : List Cut :=
  [⟨859, 0x1, 0x10a202d0f427918531933d1f7204, 0x1c40a123b3112660ff1ad2b9001, 0x34a1f135606b2f10fa32e12b, 0x933360e406805e1da0263220f7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked868 : Irreducible (OMA.S_oeis_a002893.g 868) :=
  irreducible_by_cuts 868 863 cuts868 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts869 : List Cut :=
  [⟨787, 0x1, 0x104508a2a90901b10481ab19630300f2d62541332c620521a1342b318007911d1de2cd01c05f0e306d12b0161720fa1ad2f50f50241b817904d2b920b24013a08a01d0bb1680400981050cb26c2582e12c70ba1bc1151d822e05e0bf0c410b1321ef19307a2c315006903717122026414b28930c0a928b304311212, 0x3a26b12e0ec1e52ee23006a2b020a07d1942f919c2b815927e3042892d814d1e00c01772482c22e728406d0602f103911b00615f07d1230f029129a0f81a900d2141181d90221ad0a21f21721cf1ef01e01c22d0ff2a91521a91a62632f92240690630ea2e828d1861a40932600b41180fc11c2992cf2b02ce001, 0x1c414e11c24527c1f110b1992d90df1710b50212be2321190650490f70d00491421732232dd11b0000331f105218c2c000e20b22723321e17c1a414014920316030c2751f00b417725310b22e2ee1a21752501170af0220990d41690452c70f111a2fc2700d00820042e702f10324028e1bd1d4081308044177, 0x13918c2ca09e1c42db1d42a500422d2b810010406b0760b32221030a62aa19104d2ce0850850bc14d2d423d1e80eb04c0ee02902c0231a30f50b509a20e1ac1360d21c41bd30b1ee23809d26130e26718505627b0c22bf26201630b28b1d22d32d42d310e11716a20816f26507207326a0a417c1db1462d801d114⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked869 : Irreducible (OMA.S_oeis_a002893.g 869) :=
  irreducible_by_cuts 869 863 cuts869 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts870 : List Cut :=
  [⟨823, 0x1, 0x112f0e52360d010415f0d11cb2e227c1190e631b10e1fe1f22cb0cd22f26122b2091b708e0dc2341371cb2c92fe17612318d06e14f21a2290fe05901304d03325409110323f2b3, 0x3f16b2c422e2701890e20a624c2c20a924504b1c313621e28b1a102305c0950670a60711f91ec2fa2a43321fb32a1e532714c1711e21de16f0781de0be1930c50280e3208001, 0x3f2720d01ee2a30b82d60dd2e70fb1f91f31790a20be1e02be0161091782d41c52f222b0c517316926800702a05600921b1180da1701f42a508b06f18e1461240d216416f, 0x2351c12d825600b15c2a102b1ec2f421c04701824722e2a41370a726e1b201a2f029102a0c315c3321e907015a0a72ad25c16f2f11ac1c916212a2db27d18223f0891721651db⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked870 : Irreducible (OMA.S_oeis_a002893.g 870) :=
  irreducible_by_cuts 870 863 cuts870 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts871 : List Cut :=
  [⟨857, 0x12880ad0ab33b, 0x12591260e404f0ba1670fe1fa17822d, 0x212951e620d0360ba29406e100001, 0x30e09d2ec11728a25b0cd15524e, 0x2cb1f30f32f730b3391032fc1a0016⟩,
   ⟨839, 0x1, 0x11721271c205c2ec0a50af12f28b2e21200192172291c013426c2171e905431830608729505c0261e02bd2f02ee26331f, 0x321f42ab00c0860432b02b41a61201d200c22724710328221a26418b1731770f12ed0802d92e42620291f02af1d5001, 0x42c91692b90a025923118401725c1ac2f510630a13910902d2f229330e1792fd0141f22c21ee0fd1c50f300f1dc, 0x31a0be2ed17d0f62030c01bd25f01b0c202c2be1f228c1610322a102c30f2863192fd0f913104b2201f804e26501a275⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked871 : Irreducible (OMA.S_oeis_a002893.g 871) :=
  irreducible_by_cuts 871 863 cuts871 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts872 : List Cut :=
  [⟨829, 0x10b7, 0x10c72480d41dd0cc18515405407922f2ac17f01726a1af0f51010590d800403a1381302cf03311e21d3211dc0a006b02007706031d0fe0421981f31870531d6, 0x2aa1581053342d80f617c0eb1fd3112fa1e01521e00c804f20232825930e3352c32b21af0ec3112d804703108b19f0181c301022a2f41100e4324036276001, 0x4f18530104225c23732d1781572431b80e021b1452771342ed15926833715516f0752110a510b0060b503927e28b03d2c11030363150ec1751fb1ea25f, 0x2652a21760eb11200c16f1bf1cc09106824a0611e023e1d309f0ea20924e0110322701c423318431312e2760e006022e1f80312700fa0b60df0f01e80f7077⟩,
   ⟨859, 0x1, 0x11521aa18029d23710434b0b50482a433226c2af, 0x32233e0d612734803f10c2780833491ae209001, 0x25f25e06114814023d0b72272900f03320a8, 0x2c90ed01808315d0c817328013b1031b70a914f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked872 : Irreducible (OMA.S_oeis_a002893.g 872) :=
  irreducible_by_cuts 872 863 cuts872 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts873 : List Cut :=
  [⟨839, 0x1, 0x127a24025102a2410663142970c234006a28417b05300519c27f1df31c1010520800761bc1f80c10242c91e71420551632cf2c6, 0x1a831207b2f72752972201dc2902a727d0363241de3381161ba10e0df2a62462ce0b81490e40ad31910721e2c20761520cd001, 0x21d0440eb0430300901720bc34004b0212861b911709c00f1151e22b71060392a820832411e17023829321223f06733a273, 0x8f0f029f02e2360de19c0731253221f00d52922b405b1180e613308e0980ab04d1c83021c50fa26716e21c20c04213c3121e9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked873 : Irreducible (OMA.S_oeis_a002893.g 873) :=
  irreducible_by_cuts 873 863 cuts873 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts874 : List Cut :=
  [⟨857, 0x11e0, 0x10622060030542442971ad1770081ce03110111d25f2ae0f0, 0x15b2d31780282790652f201b07d2421200f60c12042f7001, 0x2522a51762922100600f026e3290e71d21b625e07c093, 0x3020c529212534a2a30e21680da1ea1092251db12112b2b8⟩,
   ⟨863, 0x1, 0x10f201b32a0792260030d434e1c3144169, 0x2f004b2f61c70fe10e3222e12cc26d001, 0x2cc2ef2102330a53462ba2c02900e4, 0x3122ae2551f53102810733381601c2048⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked874 : Irreducible (OMA.S_oeis_a002893.g 874) :=
  irreducible_by_cuts 874 863 cuts874 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts875 : List Cut :=
  [⟨857, 0x1, 0x12882fb0c519309730e26f1c20981cd0ce2580c001b3452c82e0286, 0x19f35019e2e400b2bd2fa30c1ca1d60a606511e34e0ee0440d1001, 0x28a2703261122f904c25001b24428c24a2011b617606629e032, 0xe21b331f0892380df2720770bd2330e813d0f50b43231c53290de⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked875 : Irreducible (OMA.S_oeis_a002893.g 875) :=
  irreducible_by_cuts 875 863 cuts875 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts876 : List Cut :=
  [⟨857, 0x1, 0x12d226a27c1df10930f32610a24714a2223431f120f26c2931b3066322, 0x1d62a523525c01305919d2ff1880b503827c2be0710711941d3087001, 0x2790bf1140ef0960a606f24c11c3320b80fd3232cf1db01608f2f2, 0x3202f00081aa1a12780c304415028f1cd1581ac15a0c92951f9238352⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked876 : Irreducible (OMA.S_oeis_a002893.g 876) :=
  irreducible_by_cuts 876 863 cuts876 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked878 : Irreducible (OMA.S_oeis_a002893.g 878) :=
  irreducible_successor 877 (by norm_num) (by decide) (by decide +kernel)

private def cuts879 : List Cut :=
  [⟨853, 0x1, 0x11f33381610261a125c03c3082dc1631f52df15c1d725e1d202706d1292f02723062062af31232a, 0x1522511d623607d1a511c1a023c1a634e1251b60ba15101e3041022972dd3532f91c5327162001, 0x1891d11272560241871a52bd02e2702a214a31a1361302791402d028019104904d24a340329, 0x34b0c118333531516130716302806400302b3432682b51fd17f00829217f04403525c2540cc29b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked879 : Irreducible (OMA.S_oeis_a002893.g 879) :=
  irreducible_by_cuts 879 877 cuts879 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts880 : List Cut :=
  [⟨859, 0x1, 0x101701c0552fb2310783313411ce1801c31b90a02fd2b20e105c33a12f22f195, 0x28701407317731e0990a41781791481b125026624e2a80f62160cb1f5344001, 0xfa14b2f106d2e917b23531e00e13d2d23271331e02c929426c22f16b248, 0x2be14a1531ff15e18c21334a2c931710b2052090d93252fd1ce10c025253331⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked880 : Irreducible (OMA.S_oeis_a002893.g 880) :=
  irreducible_by_cuts 880 877 cuts880 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked882 : Irreducible (OMA.S_oeis_a002893.g 882) :=
  irreducible_successor 881 (by norm_num) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked884 : Irreducible (OMA.S_oeis_a002893.g 884) :=
  irreducible_successor 883 (by norm_num) (by decide) (by decide +kernel)

private def cuts885 : List Cut :=
  [⟨877, 0x1, 0x108013f1c505d05f00e18e250, 0x1462cd22d14311a1172ed001, 0x27308c18a1e52132a8173, 0x9305312432f1c71ec1f4251⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked885 : Irreducible (OMA.S_oeis_a002893.g 885) :=
  irreducible_by_cuts 885 883 cuts885 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts886 : List Cut :=
  [⟨853, 0x1, 0x11d83382220e522223a1882c233a2ff1530a21d800a2c031305f0d20631b204032e34a2b416620a12c1f730a13d01a180235, 0xdc1160530190fe2891892c32bc1f81fc1a102e0c90252d020004c2701af06a0690e607d0f829f2001e405325f0b417d001, 0xbc0450470d922a1642a02ed27322e2700d21300182711a02601bc0bc22a1112890d01f62d722113f34532720b213284, 0x11733f2343260cd07d28a0281b92a723929120b28b1d42a22980fe16f2a010803a2200440cf0ac2051eb00e0102b621c17c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked886 : Irreducible (OMA.S_oeis_a002893.g 886) :=
  irreducible_by_cuts 886 883 cuts886 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked888 : Irreducible (OMA.S_oeis_a002893.g 888) :=
  irreducible_successor 887 (by norm_num) (by decide) (by decide +kernel)

private def cuts889 : List Cut :=
  [⟨829, 0x1, 0x123828e1292871120d71c11a526f1342b72790a20d30c72711cf2ed11d2452122590cf0e51cb2b833901920d2e92ea22d2c926c02e3062cd31106c1d00a93391560c305127c32f0512d61a409823d2c50b20fb19c1ae13507d14f, 0x2062a601b1922f52a118921705f0b92e41541000092602580b50b419d02632c28e1b725f0c223513515933116014629513913b07002d23113827f2552cf2cb22d13f24b0681ab2db1aa0041211fa22a07407d1382c613e105001, 0xa025a1ea0bd28307e23d0da1192331240a22a914227c2771b30e70c22030382341f216f2ff20913a0b913131129425e2410e905316e2c817506b1e001d23925f1262901f30e71670cb3390c21f62f33140c720531f1971bf, 0x950e907315f23a23b24b10918d02012f2222c828124702b14e1c52b706533c1d029402a00d0131cc1d916315410d0fa08d2d12f61d82d81da0211042732d21bb2701a10e819b2131b206d2b224917c2850a428913830f2d8245⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked889 : Irreducible (OMA.S_oeis_a002893.g 889) :=
  irreducible_by_cuts 889 887 cuts889 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts890 : List Cut :=
  [⟨857, 0x1, 0x11d02b93342ee34b3523111d520208203e19a0ec2131e11a313c1d50f115227815e2f12402ea18e2da29b0512313452421f5, 0x1a1ad0a004a33330201e0ef1b30ac2180c925706e03032e16914e1122fc1780de1741251172a934d11b19318915d189001, 0x2fe2b423610f1851ca1ea31117b27530218a1501b80270b70da2980ed34b2351dc27d2df1671370fd22d1312af23325c, 0x2ac12f0eb0611cb09114204b0a115f2100e315b14026516c1c40ce1a823a27607221630b1e32e916e1580ff08b21500e285⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked890 : Irreducible (OMA.S_oeis_a002893.g 890) :=
  irreducible_by_cuts 890 887 cuts890 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts891 : List Cut :=
  [⟨821, 0x1, 0x13012b020c1f707d31e31c2e22ae2d212e2242321450bd26002e2e80ff12c25a0171e21ac23d1380241aa0b62e41dd0e32d409d0cf00a05004e09b22f12123f2990be0941622b93261420e70d91dc14e12420a0b62cb20c0f407d3342272062173080a304d0e70a124c, 0x2d802b20f0c705207f07f0e804411126430e1ee1e30142fa03f1a126012e0732592091871be14d1b90992f527f1991a50c61f00d51741680491732d822815b28432b0a10d107314706e0a61040a619d15932804f0a200423c29020b1150c82fd11a15c185176034001, 0x7d31321e01123d19702e0bb1d31ee3251a61e60532e41f91b515109322123202c2b21302372f21a51a019f2601820c01560be13a22808d21625b04b06d0de0df2331bf22619f0323252470330221d717e23d1a10d823807713a2ce02516b08a2e62b002004d10a, 0x25d13030213a08f1e318706b10409903f05e05912b33013512c2d92f52b23300da0f80bc0481642ae12e09607319833015317911e1652a42000d310e2110b02960961ea2bb22130d02c1352211891fe0660dc2430a115432d0c51f62440461652461882170fe30d097⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked891 : Irreducible (OMA.S_oeis_a002893.g 891) :=
  irreducible_by_cuts 891 887 cuts891 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts892 : List Cut :=
  [⟨877, 0x1, 0x11c21770b70402692580f51050fa1560c40332cb09c308, 0x3240f528a11a0260a311a13a02218f10d0ea19f1ab001, 0x11e33b2d11b51e51fe19e2e82dd04115502007f0d2, 0x20724a0ad11d0dc06b2732b726612e1580da048111274⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked892 : Irreducible (OMA.S_oeis_a002893.g 892) :=
  irreducible_by_cuts 892 887 cuts892 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts893 : List Cut :=
  [⟨823, 0x1, 0x12eb0d522f0d313032f2011c522d0b12781f933423d0d521630e2c70820c00c223d23929f0c21b505a1f61f12ca31520f0012e12fa02a12300328b03f06227717109418b21f0442d92ee0c61b827d2702d20671cf1c315927c19f2860dc1492ac2191b82f724f1a2106, 0x24b22320c30c2f22710d12a03241982ff21324a22b06a19908e05708e1332f306908b0eb0641e01200210b32c70ae08d19715a08e05e20931906f28729717e22014e0911c016d07f3011a11110fc1ea17c20f2022e817705e1582781cc0b42d62c70d212e27104c001, 0x2791640c22772ac16719422f13a2591940a01793180bd0d51a114705d1f01de15400e1e330a1310342a907e04413d3023321d902b10732320a1ae2e304b1a10493301b70430df2da1f22831c420e2e21d12f62430e904f0c614501100821f0a41691de26f1c8311, 0x411701230131d71ad2513192142fd17d18330225120202a24816710d1812300f81ee0ed2ee23204227816901917426c01411415918702c23d1932111c123f26704d0e816c1b812819c06e1741ba2781501df1512af04e04f2f60fe2ce17b02a2bd1ff2471e10ac099⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked893 : Irreducible (OMA.S_oeis_a002893.g 893) :=
  irreducible_by_cuts 893 887 cuts893 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts894 : List Cut :=
  [⟨881, 0x1, 0x115217f31019b1930f501d08230c1b719416118b, 0x1130842d70ef1002c019c21618f2760d421f001, 0x320cd10036507f0af1691c20b822100f09b, 0x2ec0ca07b1771e52a52842ca1da16f18b36809e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked894 : Irreducible (OMA.S_oeis_a002893.g 894) :=
  irreducible_by_cuts 894 887 cuts894 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts895 : List Cut :=
  [⟨773, 0x104617c23e, 0x11441c32af03d0ec03c1ca19615609e00909b0c903f04206d0802011730910390fb25a0762bd1e50bc2252d21c91c027b1d11ba2ad2200e215d0c20650ae1e308727026125b2e20521e619716c10927205e0d72d710e07d07c1f40681e307d0911fe0001451791131cf2b608a18d22519e29404525b1c32b90ba02326200d19907712312325c2ab18007117402109e0e80cb2c725b24f1f305d10c11414b05c1c91882520500c625106c04e11a2c124e02a22e, 0x7e0d31c10b811a29711c04008f16313b18310d1ba2740201db1992480561c22733012ae0340160ee2ae1992f718011508c0f01820202ac02c2ec09e01e2ce00d2c42992910521641dd1230f308e19614410d1592012cb0771dd21a02c1871d51df21b23029600506d2690bf0031061ab2f42a92a21d50c01da0100da19413c15814e22f1540f52b92781ae2cc29b19111d3002e42232bc2c417a0e52f92ab1452f722209c0d10ff2520e62b62b10aa1c1001, 0xa80b713d17a0180b92410bf28b22729e21d25a2b400701f2b002f10e1102a823122c2f31e30f30ed2eb06120f0e82141e21c12d416021d1e009f2761c31481eb08f1a928218015f06f1a62830f21072d809a1232ae0c71d12211852fd0c12112842792e01c212c0fd13e2c21ae0a104f18d0771620281451b62ad1252171042cc1970ff2042d22091c000c1f52e40bf1bd1d008521017d09e1112ff03f26d0592d00b62c917f0c02bf0c52ef17c0960fe, 0x1730d40491fa2402a53000f201926701a2772531792970890e803112825a07a1e82a61373030512cd2080760281970f721506425d01117f0df0180fd18506216a09f1451ab29c04f1c315513d1990f20502202f617b0e81e70ab22d2b82282f429928505c1622030431412da2091680dc0ee20800e00c2af2c60f42302bd02729604b1702f91fa1430a91c41f81ab2950431c824e0a20570541bb2cc14b2081de1780580c222f0102cf22428417e0a20191b3⟩,
   ⟨827, 0x1, 0x10973281f127c27c2dd2971820122ac2c71dd0c728a33031b1e111906c00f2e40aa04818d00d31a2a60091132ac26430c1ba23e2182901c529013319a2d82021b315530f1601400603202881c224110b03520f2532630792ce14501900d08626432b0e12df0dd, 0x902951150ce17412b2f506f1dd1601721d80100891c506a33911c01930f1ac0282fd18e12414415622206905d0bd10a0ef0592d711833a2bb15021227b2c91551212b83231f406b1ac17700312c2542c72a30240521db01324a0f30421bd0420e71eb2a4001, 0x1f028921f2be0b10e022431705b0760391ba01c1972aa1a21bb0862342470362e530c3080e40f71e51ba02c1fc1c92c513004b20f2402a30d92411f805e2bd1ee1a30081980730552240cb1170d803620a1540ac2413200fb0951700e60111cf2f12b31da, 0x17d19911b28f29d01c1cb22b12613c31c02e20612501a0ac31623f24717010e10e16b2f41e231713d1ff04c31a1692791900460591100b427c01d0cc2c017a10c07a0930e10e42301961372d31630f632f05f0d905903f0362f61be29020a1d12800df23a2cc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked895 : Irreducible (OMA.S_oeis_a002893.g 895) :=
  irreducible_by_cuts 895 887 cuts895 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts896 : List Cut :=
  [⟨863, 0x1, 0x11c40d202f2db11f02018304e2801ff1741ae1980cd2a415619e30e2740ed0011d40d12a11e71681922301dd3222190d421e, 0xfc00a0fb0a51f51fb0281ac3491440d00460f032f2181bb2a928119610a0ed0db34a05a00526d0bb22a3102bf1aa19b001, 0x3241740ad2d50be0e02c903634926527a21f09419533b1d50bd34033711d2f51111a106028117516132e33524904c164, 0x10735617410522b08f1bd2db2fa08c31d0030721883031950720110221740072c70700521e10041c202035b2891630bb155⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked896 : Irreducible (OMA.S_oeis_a002893.g 896) :=
  irreducible_by_cuts 896 887 cuts896 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts897 : List Cut :=
  [⟨883, 0x1128, 0x106004e3160030661ec1f618b2a018a1b520c107, 0x26d20530404c17d1522b80c4062058134313001, 0x1ec2fe3310d634f05e23631603608a1e4009, 0x16d2fd09604d22f33a3092ec3521c32a812b122⟩,
   ⟨887, 0x1, 0x10c826b2640f02811fb2c4323161104, 0xa31e72d12261ed30e0ff1612af001, 0x2bd36334e0d80fb0ee3272de30b, 0x383592113222862481ce02d1af151⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked897 : Irreducible (OMA.S_oeis_a002893.g 897) :=
  irreducible_by_cuts 897 887 cuts897 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts898 : List Cut :=
  [⟨853, 0x1, 0x127e01229d28b1820e01431be21f03524017d2892230d22e908420018c17e1e021828b29d14c2a92b533b2431412eb34e2a22c430f1ef27b32c2f030006b1981b83042ab, 0x24506000a14914316e1071cf2b51190201e922228b30b31a3180072a61460a00952dc0a327d0d02fc22b04e0730e62f531e3300900522a02f830028f0ab0c10910d7001, 0xda12e2f205c02506c1042d41c31d70b71ef3191ff1bb2462dd18e09c0001d62df1903010a118b30504733806c01e27d01517e24705f1542702ed18916512a25023e, 0x2d021a1920a324b24d00f05d04e19f08c20103d26312a0ea1ba3213461a62e617d34c0a612d1be04b2590463220423012620551dc2ee3031623040263362b71d63190fc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked898 : Irreducible (OMA.S_oeis_a002893.g 898) :=
  irreducible_by_cuts 898 887 cuts898 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts899 : List Cut :=
  [⟨881, 0x1, 0x128817732514e1f127a3531fe31323714114a16b2f923a310159070, 0xe727f1e730e3542013460081d10821292ba00a1d72480ad0e9001, 0x3c18329f22808c2391ab2480dd0f619802e1fd1960a2282217, 0x2b21c93041e60a53410aa0562d932900217808b26d2aa08e048001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked899 : Irreducible (OMA.S_oeis_a002893.g 899) :=
  irreducible_by_cuts 899 887 cuts899 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts900 : List Cut :=
  [⟨863, 0x1, 0x10952c30b40d217b05610d1a22ed02325524f0030be1180b115422424e0fa18e25f0ea0c306b2461ea15201d2ba2520812fb0241312eb026, 0x1ab0423200801080772552c00e808f0930ad2123502f714a10328e00231d03a30823c2212af22b08400f2a629026a2c12452d730e2ca001, 0x2fb25a1f915d3292721c901f2fa34209c1211210990fc3140a03231e027a3091a330d2f61e00b313a3392e410b00125530e2521ba059, 0x5313a1473561dc19a2a108716f35534e11a1e635407208805a0792d63392b428f25c20325406c31802d20513533411e1e81c719801d03a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked900 : Irreducible (OMA.S_oeis_a002893.g 900) :=
  irreducible_by_cuts 900 887 cuts900 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts901 : List Cut :=
  [⟨859, 0x12f11dd29b03125b01a03c, 0x10c630a0f122d10c2601c331e03721429c1030251b00a31e02bd00f2db2df12316e1841e726c2232cb0cd2db2bf28f2b21a50ae20f, 0x1be1b917e07d2dd1d83091f708a2a02c912b24432f10f2152b40b416c14935700b24b12d21d0332ab29615d1390e82cc276295001, 0x2711c725b2c731f0eb28100607918401409c16a00a22106515d0e63163570581901c715f28404d18924d07213731f0180d8333, 0x2401821ae11007f0c31e228c12530f2dc0a31ef3433522c43081961ed10c1aa21309325d1bf1873002a91951a234312b1ba2cf2fb⟩,
   ⟨823, 0x1, 0x12862e61752771552792a82113181631432321391fa0c11a70e406117125303126819a2381dc1b633609e0ab1611df26e1b90c820d0660cf0b01a31710d727227a17a16808f31613b10205c1a31110991c71120e32331a92ed16626801231c0b60811d50e002314c17c11f03027e19b03017f2872ff, 0xa91342be25118d2c10f312901319c2ea0470db22e2e625425a10d20327531927a14e11806402a18818f28a26932014c0ac0c120217410000b3002b612a30e22b0011290d904422b1d72d002530f0a727415a17f1de0a32c82961de2990461c80f103a2dd02c0531a312b2e80a22300b20880b1001, 0x1d70ed02e11c0430750df1bc11705632a00f31a1131ef1ad16931e2912112c01b803e2b526329a09d1120be0ce2d729e29d2ac05a3182261ab2252fe1102ac2c102d1c21022ac12130018e20802301c1b602029d1741581f72a30cd2ff18301300b1a625726830602e1302812db2fc29413707e, 0x1111a612720c11602b06419109d31e22318309b1f902a10f2b423324e07205d0463292c73050930f520615c0cf08d2631731db2bb0990fa06000c0301b319f1da2f42e42191a43012050890321f015e0a71080660131992971f00b53241f911802c20627301b18217e27611a03618d05c17603b24d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked901 : Irreducible (OMA.S_oeis_a002893.g 901) :=
  irreducible_by_cuts 901 887 cuts901 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts902 : List Cut :=
  [⟨853, 0x107411001e, 0x11a50ee28f1e90610e12bc26604105a1b413812c27024b16334e03600b2ef2be2c117d13e0ff29129c16b0142f93421382d01e70e91021720d92d61e52892011ad1ac24b275, 0x3371fb1800b926933b05703a05e31505d0e41923012f434818c2971fb32d14a2280e82392a821934b3170520bd1481bf1911c62b803704b0c12890a00512c019c1b01b0001, 0x2350762cc0971981c21c504006901211833211b0d61ba0e129b0992fd0651f20050660751c016b1a83040ca2912932ac2fd00c1a21402892e72232c00bd30831e2c81ac, 0x16132d0e605016f34a11e2e032615b11a0de16522234425e04524906e0ff1632a501a2d320a2221ab0c11722f002d27713234f1731821e71ef0be15a0661a33110a912b096⟩,
   ⟨881, 0x1, 0x100112c2343011dd18d35010c24423613f03e27e1152461632290a33540dc028, 0x7e0142d50f405c33031a1d42cc13d1a912829b2a50f60fa1df023246370001, 0x2929217a0c718414123f20928331f05532930221413f1992570622e92e9, 0x1872130532461a529820c2f72c003708c33010d13b2061ad2321000fe1dd26e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked902 : Irreducible (OMA.S_oeis_a002893.g 902) :=
  irreducible_by_cuts 902 887 cuts902 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts903 : List Cut :=
  [⟨881, 0x1330, 0x10982281e12a400619b1052c40511ce1d716a0351a30991aa31b1ba0fb287272, 0x2d73392440a716d30e1f326532116022f1692e01681572d21592a420f2d9001, 0x2ad34d04f0fc1f92832b12201401d718225d35d2f600c31f2e718717c210, 0x1621412483071fd31931c20200e11c07b25a0273112a52d832918a2f61fe182⟩,
   ⟨887, 0x1, 0x120016901736e12f03f0192d51f60b30e222f17e2fa2eb195, 0x28d20626428f09214321420221a15b2da1150d5076177001, 0x1851021eb2ee03e23226902b2d41d40c90431e436e06a, 0x1f11340262de3330592af25311122a2b72ac3563431a012c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked903 : Irreducible (OMA.S_oeis_a002893.g 903) :=
  irreducible_by_cuts 903 887 cuts903 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts904 : List Cut :=
  [⟨883, 0x1, 0x137224725d18122816b0292dd0232ae3052461ab2ce31f201048291295329296, 0x2e0b22fe02232b2240791aa29e0221ac27e1c836f28c1ac07b36f12d001001, 0x740271e90cf2e012e24f31f22c1b90cc03e22d31403b10c144312117030, 0x12033b2c52dd1a717c1ad1c91fc2e917a0352cf2b308e08a08833420b1d22fd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked904 : Irreducible (OMA.S_oeis_a002893.g 904) :=
  irreducible_by_cuts 904 887 cuts904 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts905 : List Cut :=
  [⟨863, 0x13011be1a112d1da0382ef20a1fd27d0c309f229280067, 0x10aa01834b06b2d62c805b25e1a42ec1492111ae19802b2b33482ff16b0992080c40231690f828409c, 0x11b09132b2712bb2b005915201e1cf07d30811300a0231be2ca2d707e1891841003181d818d2b5001, 0x600981a71792c11f60ed27a0fa02409d0390d03271dc34004b1e20ef31925a1602960ba330353, 0x2e615304c1bb0d019034832620d27408f2b51391ae23d1b91c72c511410b2852161f50623112b02f2⟩,
   ⟨857, 0x1, 0x11430943211050e934f08410b1fa22606d0d807b1e622d30d14b1f30da30707830101d34a0d306402f3242392be1551ad2172d814933b2c12e92cc23613132a22b32c04419c019323, 0x2b82cb3351bc2ad34020e25b02f2a01800b50f70121ef10915c0881db2390452b72fe2e22ea0ae22d25901f1720741ad25115e19907e08e25b20403d0ff2aa19f24a16f1e4216001, 0x1323122ae2fd1152530fb30d19100531f16b03b1cd2101aa24023d05704c0d10990a91a024f2761081f03023192de2782180ad3571652901ee31b0f00522d230d04729a06f332, 0x471700dd1110842431631cc2872fe2d93190b727209827b04e3583572e402613e1672f927e0c712c0990040031e42cc21c2521ae20e26f31b16f3051a61cb0970f20c22d90e4009⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked905 : Irreducible (OMA.S_oeis_a002893.g 905) :=
  irreducible_by_cuts 905 887 cuts905 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts906 : List Cut :=
  [⟨881, 0x12d10fa246, 0x121128222825817836526424036f20c36f17928a1c622f32034d2eb0741b918f048, 0x2de2aa2100261530bf19c29a3010f100e2b329b18d0ab36423a072269323160001, 0x18629f10f0fa01e01b1e20a22fb09029e1e50440650441161c11240991f12e5, 0x15719529117a1d01082c22d31c225801d36a1d20f00a701a33b1c128c16529d227⟩,
   ⟨797, 0x1, 0x12891a502205224f2163040ef31509407e10b1e62440832792bf30f1e82fa2051c812a17816c0b61a707929b24919930e2ed0f50df2fb1de2dc06e2c40e52bd0790b406c00c0d611d07b2dc23b2e205a04c2a602e2731d20a20f71a21aa0ea0232fe06d1471a820e1e61e00952fa07f1482482431f330406d0201522a12a507d2db1381d306d02102d0bb1f20d22a512d1761be1bf21823a0fb1520981402ca1e330c292, 0xa91ca05b3181eb1a517116d1540af0be2a91571e811109e1f813d0cd22810307b1fb00e26328c2fe03c2f50d51f130c0f717a0511fe25020308307b15f0841d92d20743000f925814f1e02b71522ba08608f0af2cf22e1241610030392761252fb26e1580be29511c2cc2620f91e52b90880680ef0812f60e32302d90921a815a1000301d10780152ac0f903b24b10715514c27f19827008d2252ef1a404b2f9094001, 0x29104b0b52d52f730b00903401e29709805730509c11d0212810d000d2d431a1e20971ac0250f82ec1d022f24818b1dc0fe24a0d312103112c2170b01ec1280971ca0cd17f21a0631d503d25d11124b3142ca0cc09e03e0410180831b330013716f0e31a601c2d11d81f72fb1d30b727022b21117823a1620c10e001e14c28e16b2611cc1e60622a12c718626c15815c1c50d013a00c3191a415c03b0772b4001201, 0xfd15c2fb23e2861780ab3182ba16d1a11571830e600720b1132e30d61f911a23a0821371eb2a80392d82122373122411252391b91850b60f81f70e631622a0943182ce2fc08330b2910b01760812cd21f2541ea0a909d09c16a0e029a0661ed26a10f16630a1b627f19b0c411a0321dc11a20a19a0b306e0312792180961d808420d2d72b81bb0321ec31204710019e1ee28f1e31330512c710504f0e71991be2c5053⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked906 : Irreducible (OMA.S_oeis_a002893.g 906) :=
  irreducible_by_cuts 906 887 cuts906 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked908 : Irreducible (OMA.S_oeis_a002893.g 908) :=
  irreducible_successor 907 (by norm_num) (by decide) (by decide +kernel)

private def cuts909 : List Cut :=
  [⟨887, 0x1, 0x105134e23235e3113180ab1d603203701e3251e62721b03561f81a91b10241b21cd, 0x25720d3212c926e18007814709a2f111313636628f0fa0141d803b28b189326001, 0x25e2320f01f10780321d827335e2f827704417e0ff04900b05636108b21828f, 0x2d808f05f04a23c32113f1152ef1d412206032f03c2e72ae35e37530825304a2a6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked909 : Irreducible (OMA.S_oeis_a002893.g 909) :=
  irreducible_by_cuts 909 907 cuts909 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts910 : List Cut :=
  [⟨881, 0x1, 0x132121624135a23d08a05b35c32812c1a119305b3560f82d227217734f06324100920a2f90653331a80c40f2, 0x12e2a92b333013111a1dd13e07208403a27a32b2d21e91622d73430b525f2da0190a91b52ea1cc244050001, 0x19019b2a736a2c734430334d31c0000f70c60a52a227232020c10306d02619806007126422a1ac2012f0, 0x17d0d71ed27a2c01bc21a1a936f0330a90400d63292e22401f10aa0e234215b16f13920d10e29317f08f138⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked910 : Irreducible (OMA.S_oeis_a002893.g 910) :=
  irreducible_by_cuts 910 907 cuts910 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked912 : Irreducible (OMA.S_oeis_a002893.g 912) :=
  irreducible_successor 911 (by norm_num) (by decide) (by decide +kernel)

private def cuts913 : List Cut :=
  [⟨887, 0x1, 0x11d11b031f0ef25023c1830f806519c12433925e2eb0202c628f2f813706c0bb2d51d62f902e0e7, 0x27a2db30927e0022ca1911c327d1b60832971f919526209d27a27732329901033619a0fc1a6001, 0x1701650881b631204828c1020992812311052c10a730934e0c514c13923814f0c72c412002e, 0x1a20bf0cc2cf26508a0762301441e52d00f812129b12115b1bb00515b28f11b1d325a16221d35a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked913 : Irreducible (OMA.S_oeis_a002893.g 913) :=
  irreducible_by_cuts 913 911 cuts913 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts915 : List Cut :=
  [⟨823, 0x1, 0x11d426a25c2782f003f0e903708801d22c2cb0dc0a119f1790d633209f09601231b1671ab06a2fd13a05115904318707422e06618614e01b1a92f80f714d1c82f019a1e92852410940391032332002741d714e0621f907d0b830223e1f71c52e02c83082792ee0b50791ae1f53150b42a614727b05303f1fb1130df1a103820a0141dd1ff26b0030022e4, 0x730ab1531a627f3063251ce2810541e12e128f0161e82ee00d26f00e0bc2402d81cb23522d2e12c001d1ff1ab0c824f15114c1cf24919329114e23e1ac1621921a60992cf19222903c0a40c51c03180b505b1a818408d26d07e1341911a008304821325528131513c1542d60600bd15430113a21c2cf1b11b819f2360d82ab0be1160492b5137163001, 0x18b08d2e72d42962991bb0e624d1df2e32402a60c62192e71ab2100a930822226932210f2d81910da10203e0ba2361df2542021c802500927518e2b51a61692850c92090cf2401510822990da0560f307305f1fc0651b53332650bc30000005b2d51d703b00c21824f06e06328b11b1b52382090a70622b72c414b0cc22c0fd2a32cd0671401d02d8, 0x112e52bf30d17510914a3050752df08f15a2601af1a818a2a20f614003e1da11f0b50812a420216010f2180241c52d708300f01f24f0791c217d06100e2422e12261412bb0090fd2cf2ff0fb2b114629b09601421131c18021a2b41521122da18615c0de20c0ab0180ae09425e0800fb08021727403204c11e0dc0da27d0283050910740c823e01629c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked915 : Irreducible (OMA.S_oeis_a002893.g 915) :=
  irreducible_by_cuts 915 911 cuts915 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts916 : List Cut :=
  [⟨887, 0x1, 0x131b00b1353150322380420461f228b2e30361d32c40fe23323b2ea2201610f828036911b32f09a0fa2bc106, 0x2792532b30a20781e532a2f03260a702825d36e0c03550553722c416c24f1e51a41dd22104e0e61d605c001, 0x2b411324236d3181641c235b1772191ad2d606a0aa32410a05105f32e17b0bb2fa1b322b1d81431a00e4, 0x18534704b0cc30035106d1311cd0e820507f0941580543432d41c427c13618135f0452932c015230b2da2b8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked916 : Irreducible (OMA.S_oeis_a002893.g 916) :=
  irreducible_by_cuts 916 911 cuts916 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts917 : List Cut :=
  [⟨907, 0x1, 0x10c81671e11df3272060b800c1e027b, 0x1920201723771af2c71cc2802c3001, 0x29b19a06a06b01f08b126260127, 0xa223a1a327015436530b2852da225⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked917 : Irreducible (OMA.S_oeis_a002893.g 917) :=
  irreducible_by_cuts 917 911 cuts917 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts918 : List Cut :=
  [⟨887, 0x10522da2ea08307c195, 0x104226f17411110014c1cc0241662f007d19531118c0a51af2581a63240f812b3160dd125255, 0xd60e72272120600f12a317016f17d32917a2c933c0bb0652d30180bb1b506e0980b9335001, 0x1e22c524814f1ec2722911bd0cd2163592f217517d2071523763222cb13c15b1de0af124, 0x2d2b01b61650f723d03134110326f1f526a3261103071020421b72c60821d434e27b2b731c⟩,
   ⟨911, 0x1, 0x106233832e07438527d2bb, 0x24815928f0e124532d001, 0x19009c06a01805801b, 0x4915d07522d32b12321d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked918 : Irreducible (OMA.S_oeis_a002893.g 918) :=
  irreducible_by_cuts 918 911 cuts918 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked920 : Irreducible (OMA.S_oeis_a002893.g 920) :=
  irreducible_successor 919 (by norm_num) (by decide) (by decide +kernel)

private def cuts921 : List Cut :=
  [⟨887, 0x1, 0x121a3161b120b00e2b204d2471bd24e0ef19a12e0963421040910860d22731641183651af1141f805d31b3232952a834e1670f5, 0x35f13734631a2d51fe20f04d0401290262842f60ee00e2ff28309e01e20e34805c1bc3261e13262531a41be1912c517b15d001, 0x11029c1b821d1bd0190041451151222103421ee17e09233e2e40431971ed2e81130630291bf08b2841301f50c009501d098, 0x22412b35611d02f2191d72ab09e34b19e0223370c00012ca06e0ab1f71752f22f725935c2aa02f1723582de29729d08727b305⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked921 : Irreducible (OMA.S_oeis_a002893.g 921) :=
  irreducible_by_cuts 921 919 cuts921 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts923 : List Cut :=
  [⟨857, 0x1, 0x108e1d23232071b52be2fd1a81600432d91260d81c40892552760a423d2bb23f18029b0ea1e214801c1750101743483271cf3140332a11ca1de1c217408a23e10633130d33c03930125e3380471ac1d903202109d0ac16d24114807a2440d9145303057, 0x1730e52cb1432d62b916e34728c2db16a03b02711c0c20bc16927c09206019b1f10cf08c32d22a0b200f1d303e0101290c900e26907431b18719f0db28a2f23001581112c700c12630d1ac29412f12702029f0bc1c22511040172c914117134c2cb001, 0x14108b0cb0c916f04b1951dc0641e033d0202da2733040e92750ce0350c22af06619009b13b0df2b90cc1262ae0ac31f0ea2981d61e61582d21060cc0b60e02b924d2830f62ca0c919223926721024b19a0d03571841cd3532351e526d21f33a22f, 0x2222aa1b527c00d0790472ca20e2f22d006e1942161413562043393562c032134e2901ca03f3091ab11c0ea22731217b0f91e00613500d32d728402923f28901b2962ed20e21c1aa17d2e51eb2c92a21ac11b18a15118d2360bf10803014206b0e434d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked923 : Irreducible (OMA.S_oeis_a002893.g 923) :=
  irreducible_by_cuts 923 919 cuts923 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts924 : List Cut :=
  [⟨907, 0x1, 0x12421420e40fc31114715b0780971851d809612531908e0531b0, 0x1891bd10a09f0ee2510ca1f005b1f22e418e0a931537d149001, 0xef11a3612ee27e1441ee3012922b72eb09d31a13403237e, 0xb905202400101b2541ac2e528705408c12411a31d20236a155⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked924 : Irreducible (OMA.S_oeis_a002893.g 924) :=
  irreducible_by_cuts 924 919 cuts924 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts925 : List Cut :=
  [⟨907, 0x124b, 0x103d1560ef2432ec1a531705d1b10012f52021be1181803292a3, 0x2029f04332c1a63641b706815935a2f614f2d61b729234e001, 0x2fd0b12670872be34f2d935e12130308936223000a2000db, 0xa205b2bf15f0852680df3612673100000e81d60cd2280f82ec⟩,
   ⟨911, 0x1, 0x11881ec2dc1661a21040151f21d10d63792930e62cb, 0x5508a20823f2bb2d43651020ba2b31f107c207001, 0x1b51d42dc1343850902e302c31d0a61ee0bb2ad, 0x12b2af34113b34c33711128e01010b36c0be2fe27a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked925 : Irreducible (OMA.S_oeis_a002893.g 925) :=
  irreducible_by_cuts 925 919 cuts925 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts927 : List Cut :=
  [⟨911, 0x11223611210343702e3, 0x10de0ca12e3290552cb0a634613a1f8, 0x3d09f0d333715e0670aa31f2b1001, 0x1330b3532df0cd2a510a155305, 0x17403e03b15821a2ee2712a3347354⟩,
   ⟨919, 0x1, 0x108006d0e40d53530f4007004, 0x352282d622107028c317001, 0x112380b92c20c3268036, 0x1e234509538f03f03239015a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked927 : Irreducible (OMA.S_oeis_a002893.g 927) :=
  irreducible_by_cuts 927 919 cuts927 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts928 : List Cut :=
  [⟨911, 0x1, 0x12422e91b72cc06536a0430ec0b72d204c3401581b321d2431cf, 0x25c1c207e26c1441521ea0c52613542ef32b1b916833814d001, 0x2092131533451fd0960831b30de33c2e421c2e710d1a5278, 0x30c1d92bf2012d804121c2442ec0c62c934b2370d52eb1b72d1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked928 : Irreducible (OMA.S_oeis_a002893.g 928) :=
  irreducible_by_cuts 928 919 cuts928 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked930 : Irreducible (OMA.S_oeis_a002893.g 930) :=
  irreducible_successor 929 (by norm_num) (by decide) (by decide +kernel)

private def cuts931 : List Cut :=
  [⟨853, 0x1, 0x10e222e28420615030820833a30c2842c20a63191d60140393220a12141e51db19e20f0f70cf0492922fb08f0eb00a0c83010bc13121a1080780192713012401500ac1c003c06c0781662542c30ba01c31d1082660941f226022c0781a802003510f27f00e28d28d0391c918c10000f17205b25505d, 0x2041941d122400818f30929b05a29d18333f1be30b0ff2db0aa28b0a801e0660543132fa12229f06903923618122e1dc28921118d2562cd13d2c425a30a09d15c20a2e534b29c0c21dd14f2531ec1cb0611a92b110307312630612b0b32811b918915202322e0662830ac02a28917c19a0bf273001, 0x6a10e21832602d0a02a910a25511b18e1ac0011db0b63112ac08e3291aa19a1813102380392b831701530c13e0e430d23721803916817804714029d3030150741b632c2dc0f62030292540e60831f41382e21b81fa06101504a17a04d00f1560b61431830ea2190592f71930a12dd0b3171274, 0x1bc05715f3192662c234d22e20d20220b0891ea34c01d0c915e2921d222f1633501ed1772d522b1b50611f611c25d1291332bf1c52a21661e60f627d2b01530f00180240df08e23f1511a00450ae0f326e04917d3202db25233c11031c1df0e514034107422a1bc25708534c34a1902020651702a7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked931 : Irreducible (OMA.S_oeis_a002893.g 931) :=
  irreducible_by_cuts 931 929 cuts931 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts932 : List Cut :=
  [⟨881, 0x1, 0x131d0c706e3320e60a801731821a15f2932730dd06c28c21b01901705e23c18702509a36a30213624e0f40d62bf1101420f602c1b023515618e10e32e14b0861262ec33807432127632820304a, 0x11c2862c33081b31d70022cb10a1592041ce02e3460bf04816f0e504824420f2020be1eb1a40bc0371c12a70e435311e2290721ed3051c806e26f14307821d0551863352c22662602b2054001, 0x18517527d1502292ab12821623a15318c22926f22430a15329e05c2942f70d903227e27c2692300d62e13030ee14021e2ea23e01129314224d0e115311d3641762f329907607913c32f186, 0x892d514128c31b0633341f11a327605314b2a636926934617a3010f631228f28820714e33736d36a2e31f41421e92be2d71dc30e0e22e82360c717a21a13321d04c23e10612732904f038191⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked932 : Irreducible (OMA.S_oeis_a002893.g 932) :=
  irreducible_by_cuts 932 929 cuts932 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts933 : List Cut :=
  [⟨859, 0x1, 0x128415723608113806e24b01614301130c10e2b808430b2a517e02202e02416915a09e2a42c01b901c2552e931b2aa0060ef0061770b828312c08426e2cf17f1170511e632009327b29632a12630a1b000f0e22fa2e716f06807e2b115f1fc1ff08e0cf1bc17122a25605b27717602e, 0x131b52642682832e90313302f102d0350760b22b728b31a0e218e1e61fc05a2dd1b50a920735a27909312332c14332104e07c16303126934f1a40c02803321f40dd1962de10a2de2f223a0d100525e0fa02803423510f04426c08d3091031dd2b905434410d2ef1be1281630d7001, 0x1221ec0b70aa2712f31070c426920304f1d832101e04e2721f51691221e81bb04c2d30092d82de32c22c0670661ce06c2d505600e3300b10961102e90813403522fc10d25229b31c16c3543251c61ef3541c70d507919d2a61e70cf2121492432621a508d1e134b05f0e5317069, 0x2232cb30c1841602ea2db3392e01e72252980092ad0582a93473521fe2b80752c12b228b02c24508900e0071cb1711071231e201305016025b24507e18e1bd29f1761883391e208d32523430807013a25823d20a3043322d116d0a118c0f00963412ec1760950473342f128604a061⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked933 : Irreducible (OMA.S_oeis_a002893.g 933) :=
  irreducible_by_cuts 933 929 cuts933 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts934 : List Cut :=
  [⟨877, 0x12c2, 0x12120740f506f0951fd02318c0d417b30d2ee0170b70e129d03223027c04217c0ff20f23a1a205a13b02f0f32d723a13626f1c010206808a2cb2ce20f31e19132b19d2b035d2802552a32922e51041f60c028e00a, 0xc931020f28c1c93060a80e22ac04f0161a400912123b1f203d0b72200db11d30d0312041652c530429830633624b3401e50e82db1cc24034406a27821d10a1730f71432072e501603519f0080dc2bd09015b001, 0x25522425a1121f81553391260061352591593420241a436330f1b201420918f1c808728a02d24209b1b209733503417b33107e3600252a303f3431261fe0dc2ef00a01b0b011a09905e23f34c13e0e22dc242, 0x30106c10801f1ce34f18815d0c927202f2150dc28031f35c20820404903a1e31a912f04300534b1a01393440591690571930140162dd25d2711540c60ff02a26922c2c03672e00ee06228512228308d05d349015⟩,
   ⟨857, 0x1, 0x12cd11432a1712121ca01d23d22d0f911903613a13601c1512ef0012e021018420305c17a0952f42b93102e512219606f09d18a0ac2390a334b23022418704c22d2db2c031c2cb05e1800c815911c34106b2bb25b28d0b405432f08734817e1e306627311130109118314f1302fa20a15f0ad176, 0x2e41380af0012ba32f1591a60b52a83252fb03505303225a0082b515920213d01d2b21a827e13030a01903a29110a14a23801114a19b2f000931b1db02601124f14830824d04f2f318003b0c704217918913c2520750a22f40e93262811f222929a3002751a22f527731313d1732801d608c001, 0x272d83172391e22bc2c81f902c0b821723f1592d52cd2ce2f719f1a621e03003003c0a010f10e1db28634d0e410c0871d717c1310232a72cc0960b701f12c2cc1ea16f1382a00fc0c80492a726a0a114d1342fe2c22922ce09e1e51791932e42e40911fc1061860b026e3170f319d0290ba, 0x1370400e90c41060a401a0f713615f14f26e0641850412eb0fb03a2340a23372a712f1c10c918204c11a26007725623c3080dc0f404404831800831433e15d2a30c729e06918b3400ef32c10c2850902362f223102920d2852ac12903b13d0fe1552eb2ba2bb11710903a14b21f09e12a278017⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked934 : Irreducible (OMA.S_oeis_a002893.g 934) :=
  irreducible_by_cuts 934 929 cuts934 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts935 : List Cut :=
  [⟨911, 0x10b917b, 0x10383461301c61872d220b1ee38121a08e33f0760b106037b26712e2460a82e9351, 0x29127b0822a420121d23d1201f61a632b04f1af2f635006c1743223451dc357001, 0x5618408b38038b1a438e05138b19d1ba1151742761670fb04a2d10c80e62c2, 0x1c531e05010331918213807e20c2f504301d1811402d82cc1040ed01f178306079⟩,
   ⟨929, 0x1, 0x10481a52383762c739c, 0x3662f632a076359001, 0x19d1b208f0f10c8, 0x2110062542410b724c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked935 : Irreducible (OMA.S_oeis_a002893.g 935) :=
  irreducible_by_cuts 935 929 cuts935 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts936 : List Cut :=
  [⟨907, 0x103a082089, 0x12cd18834315d2da35c34b2123302e30790a622823405e0101390961ee11c1742f037f382163389, 0xc30de0ea0ba0d22980c312f0b129335922529631707633b2ff01b2a621a25e11707e14f0be001, 0x1be23e0402ce31f34005a1451f12602ff18010024d00801d17e0ef16314b0b32021ca09623c, 0x17c1c01343891182682573542210e511729b19334e2b82b232a0c12b01152401e70662162e600f⟩,
   ⟨911, 0x1, 0x11532b006804f2511fb0441431191d301f01f3340153200f30e52ff07312c3352e802637c199, 0x8817d16e0bd3361123852ca04718223f1da2cb2cd1e901b2d22cd20e14e02927016623c001, 0x2470240e322501f31212b2b928c06509321a02302028a1d70fb3871753300181340620f8, 0x962391561af2980ed0a634637b14932526c00c1752351751962a602007922c3760be0e7164⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked936 : Irreducible (OMA.S_oeis_a002893.g 936) :=
  irreducible_by_cuts 936 929 cuts936 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked938 : Irreducible (OMA.S_oeis_a002893.g 938) :=
  irreducible_successor 937 (by norm_num) (by decide) (by decide +kernel)

private def cuts940 : List Cut :=
  [⟨881, 0x1, 0x131b2752c134a06727d1d018804206723f26623023f2740281d22f00bc1d20542bd05c0960c903022703d08018227932110107d1932ee22123934f1d92773063280d82e51940ed11033c04f18c0911440b30e435a34a18b2e3, 0x2101115114515833611433015a1210b121e00034c17e19816a2b62962c81e80b40d92002931842ee2c317f36f0bb09d0080e612a31d3270182df23a09d2711a30fb29215e02d01f0c335305627202e2cc1f9145258056001, 0x1be2b312b2e20f90440510fc1c91ed0070bb00a0b42e21ee12e1180a631300d32d27e2a20522d528805001330527911f0550bf09907f0ef1ea09a18a16a36425a0a80520aa2342c305a2092310ad0d626a36f1df3511ab, 0x18e34d2dd0a12e728400611f1ba2aa3042b31ec30f2ae17e27b1bc1a130816611d2a433b1f92d30f912e24c1a822c2bc23632828b28c22b0070450f318d24d28e26b1630a50871de12b1c035e16f1e716509517720009d116⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked940 : Irreducible (OMA.S_oeis_a002893.g 940) :=
  irreducible_by_cuts 940 937 cuts940 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked942 : Irreducible (OMA.S_oeis_a002893.g 942) :=
  irreducible_successor 941 (by norm_num) (by decide) (by decide +kernel)

private def cuts943 : List Cut :=
  [⟨929, 0x1, 0x11881c119c23a30833c03130f04c10229b02233720a, 0x24c0052a330330f33d0e233a0ee0a620235b219001, 0x1cb1a82aa1e528c31e10923a1f21c72a41e6357, 0x19c1db2e937635d1ef33a1cc1f32480be10b15b169⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked943 : Irreducible (OMA.S_oeis_a002893.g 943) :=
  irreducible_by_cuts 943 941 cuts943 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts944 : List Cut :=
  [⟨919, 0x1, 0x114b22307d2c90f03180be28911306631c12203721b16b1f52b13372fa2212291bd1ab390240, 0xda26119d29a04531a25205128c36b30733526834527a05f2a61a51652be0e331623c24c001, 0xd0f811d2580fc0461832bb23d07831d2220a70812d217d2171fd0aa05d1a51e51a52e2, 0xf02720d403017c1221c105701314935c04f16e1d71e804b0ca1042422382fb13425e1910eb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked944 : Irreducible (OMA.S_oeis_a002893.g 944) :=
  irreducible_by_cuts 944 941 cuts944 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts945 : List Cut :=
  [⟨907, 0x1, 0x10a710f17b1ca0262e228b0611d200e38320d0c121a06a2b435123c2461c11d712228d1af1063521be2191ca1c827e18e09d2e61fe14b1d5108, 0x38512d23e19c19836f0f72222680fb37d1872f91f62b11ad22206e12403b2533462741df00b01937c25930a32b23519b11b28a1441982e4001, 0x2e62f425618e0210812c30bd29d09c0052891bf2b618622525c1751b020f1e319e1c328214430c22c1450aa01d2262ac2170231812c12b0, 0x1e035420f1ad00e3760aa0d72ad2b32d41ce31936b05400a30221604127a0e02bd3131b918d0351032e82682ac2690e10511f02cb0b002e17b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked945 : Irreducible (OMA.S_oeis_a002893.g 945) :=
  irreducible_by_cuts 945 941 cuts945 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts946 : List Cut :=
  [⟨919, 0x1, 0x121b14a0d61390b102e2ee0e81c42ba38c32a2fa24034f16820f0400623152c300f30c2a01b218d1cb, 0x37410b06e1452690ee20f38f3741e91bd2c316927b2641b716e3360760a10ee1d60240dd2c217c001, 0x1880f22bb14c0c720100402b0262b50300fd1c40bc05010931a08c2ae36f36914b17b0cb3310c5, 0x12233e2ab31d30d14f23a09b2682d10881ca33e2a02cc0a716121815027c0951bf24830c2e903a0ee⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked946 : Irreducible (OMA.S_oeis_a002893.g 946) :=
  irreducible_by_cuts 946 941 cuts946 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked948 : Irreducible (OMA.S_oeis_a002893.g 948) :=
  irreducible_successor 947 (by norm_num) (by decide) (by decide +kernel)

private def cuts949 : List Cut :=
  [⟨911, 0x1, 0x109b35c0750ec30f04b0a73463030081bd2b50962f03222c912019b00434c1f501f0b435b0250e50c110b21a31f2ee1ab04b2b613b2dd34916b, 0xf92110342420310371512dc3830db3771ce2252da37b0891f50eb23504809a28328d21b1bd29228c1e41b62710c613e2ae1c02fc1862f4001, 0x2ca0f016c1c20431ae20f30d16511a2e014f17f37129a24038e0481680d427d3721840110a433b37f10d2e535d2d31bc3291a70051441c4, 0xbf1c431d30e35b1881852441271523352eb1f527116c1b805305c02f22423b2e134e3831ba1ec06e2da22517f1080df1652f834731527223d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked949 : Irreducible (OMA.S_oeis_a002893.g 949) :=
  irreducible_by_cuts 949 947 cuts949 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts950 : List Cut :=
  [⟨883, 0x1, 0x109420314228e2912391812463110040e133d2b306f17025b15928309f1fa2780410b117602a0662a907104000730401636001d2732cb18918132404e0041f52c106f2e116405e0992cf0e70c207b0ac15c1670b61df12326912e0400982231fb21533736e, 0xeb0b702120701736d2843061b40d328624a18107c06418008d0b40d219f36c0e912034902428b0ff25e1191ca2601d42af0580d40f622d1dd2e41933411340dd07c1812fb1ab0da1cc14b19d0a827e02e1c40a332d1962032ee2060b730e33a0c52df001, 0x1ac15a35d29930d1ed32221c0e12070b22cd1d906706300e3052bb1a50ec20410f3021851e91f612c1b91861e027d2a02f20fe12c20d08b0f13170c02442bd3321d11482982f032e10200c07728b03008211916421911c0fc1d817d17420f1db13930d, 0x20412b34a1b51710370f128f11925227f01504b26c13a05a1dc2610261dd34315717e20c2282683482e826e2981b420705e25229e3411c905b0bd2df2ac3691bd0c935c12e27c1bc1001531991e319132809b1122f801600506d1b507c19c18c0950180bd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked950 : Irreducible (OMA.S_oeis_a002893.g 950) :=
  irreducible_by_cuts 950 947 cuts950 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts952 : List Cut :=
  [⟨911, 0x1, 0x12751ec0d832f3482893152f920117b04932007d1f11592c63261c730614b22b0560140652520362d90311662772012201771f61f92b727c3371b70e0043, 0x1493542370db11633e15e0f717f28d0450360441ac1d311c22218005a2221be18f1a10b51451f635200133b11a1941fe1f11af1490cd2ae2e72ae11a001, 0x3673500bb37c1a43151cd3520961560711622b935f2d202819712a3602cd0fd14d2f32bc1ef23d0612e72bd02b16b0d107f3291d126e05d0540381ba, 0x9f23534f1883772df13e19a10f17510a02005d2710f91552a71950a32780eb2db1a61331520b11a30ab02a35417813e32d1dd23a34434006120d1d8340⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked952 : Irreducible (OMA.S_oeis_a002893.g 952) :=
  irreducible_by_cuts 952 947 cuts952 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked954 : Irreducible (OMA.S_oeis_a002893.g 954) :=
  irreducible_successor 953 (by norm_num) (by decide) (by decide +kernel)

private def cuts955 : List Cut :=
  [⟨919, 0x1, 0x12f210f06213934426719322534023d04d05d0ce07b37e29e22800d28e01f1452b60ac33e2641581cb0221ea2601540592bf0472290f4, 0x30a2f62f621a2cd2001e90b72052742aa2611d809c29603015d3152bf03533737402414c1b912b1de32523612333b06124b12f0a5001, 0x1320572f409905701a35808f29d31a04b11206e09d09a37007234f07e29015b2c00f40760051d21e60f51c31bf0922fa1dd309061, 0x5e2ed03b2b13481f61791d22be0490b70fb1c91dc2e72bd07d07724525220137e37d0ee1592390cd3882362451080c02d606e08225d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked955 : Irreducible (OMA.S_oeis_a002893.g 955) :=
  irreducible_by_cuts 955 953 cuts955 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts956 : List Cut :=
  [⟨941, 0x1, 0x11c21180641472ac0421f800817d03e2ea1ec1b20cf101, 0x1192382522b519c1cf31105426b2633150d334e1eb001, 0x2b812d09906934c1c731014c12812a20811b1b6349, 0x3a709b2062ce3422d50772cf0c900a1d11dd18f2c21a6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked956 : Irreducible (OMA.S_oeis_a002893.g 956) :=
  irreducible_by_cuts 956 953 cuts956 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts957 : List Cut :=
  [⟨937, 0x10f1, 0x122f16a1c80bd1160d51451d62d633a21712935c2fc33512232e0092a3, 0x9438a25b10e07010911c3611f731035d2000e70eb18700b06217a001, 0x12302110001003121e04831d1a02af26e28f37e28911925b1860ac, 0x20812e2570d41ce2d50ed2e426428935c2542c928a18221104929b01e⟩,
   ⟨953, 0x1, 0x10200d8140046, 0x2ed328399001, 0x2e10482d4, 0xf437d05625f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked957 : Irreducible (OMA.S_oeis_a002893.g 957) :=
  irreducible_by_cuts 957 953 cuts957 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts958 : List Cut :=
  [⟨941, 0x135b, 0x12941a51f209023e22b12b0321b119d1cb0ad3663492ee311, 0xbb0b622a0d703921810728e3882382dc1d60ea1b5119001, 0x671eb3170710030c72980f22480210220fb2c231a080, 0x1d30f920a16930605a29530e18d0110e510e1942162b0299⟩,
   ⟨953, 0x1, 0x103225805e31d0fc, 0x542973b3387001, 0x1b802a21f09d, 0x2ba006342168382⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked958 : Irreducible (OMA.S_oeis_a002893.g 958) :=
  irreducible_by_cuts 958 953 cuts958 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts959 : List Cut :=
  [⟨919, 0x1, 0x11bb0840f12b31642a809a1003512b913a1e407b1b70f02640070a23190cc0672ab17f1b70a819332119f09103c0c60490c811d1d806222a2630f438c, 0x1f52221c21781e025514c05e1112913241db26131b10e0490aa05b1dd2540612300f309c1b21e80220ce33e06611d2fa3910bb0f21a300a1721dc001, 0x4c0bd11b2d72681c319138c1430e23753260bc0c330d0e02161443631e61af2eb1b52630281bd34132627d19110410638206510c08e3463161c2, 0x1ab10034838902300d07538d1d22672c60da2af11632128b1822af1c417e12807205a1932b00c537c26b35c29a13130f0bf01222832c0041e900528e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked959 : Irreducible (OMA.S_oeis_a002893.g 959) :=
  irreducible_by_cuts 959 953 cuts959 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts960 : List Cut :=
  [⟨919, 0x1, 0x125d38d0bb33b3471d429237819b1b43252cb11e1da2c70530ac2f60971860d205f0cb13e0620a41df05d2d909622900630525e0bc053372370214328168, 0x18930c1f228720b13c1010d903325106c0f621615438d3732bd1e31d90db38206e21b16a27b1401130693941a70270f708b2eb27024b0fb1c311113a001, 0x7832e0570dd0cf20c21823d19c02a1fb0c61a603a0ae28e1c51311ba0551682e72a133402d38c1522181da3613352660fd23b30e07313112d2db003, 0x2f42bb2af07029326f2173850440651672960511522b61642b20df3271250ed18e05a1ff29129f2f009d2aa1db1a701c2fe1e226920e1690113240df396⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked960 : Irreducible (OMA.S_oeis_a002893.g 960) :=
  irreducible_by_cuts 960 953 cuts960 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts962 : List Cut :=
  [⟨887, 0x1, 0x125e32732b2e609b2042f026e15f1ef2cb0ea1fe2a52891421a131714322f2aa16812503705a3580d30e12472c313d1b40c92d135007c0f70580e02061ec34335c1c606224a1880b51d10f72ea10d0ab23c26a01d2a31d721519f1162bd2c62780cd18418718f01d09712820d312297164, 0x2563491e02cc07d33202e36a3531882571893301180e02290981be05b00b31f0bd19537235d1dc11d14e2f036d0a809b1221bd1e90a707a1c70232e617b15621a02123804d05218a2f931d28f0381ff0201c612411d12a0b91c91390b12eb33009c2f929816e0aa3522a91a6062119001, 0x1f127417007f1203662302bf1ac01d17026637209427016b23424e0fd20d2fe30d1d33141581470552af1ff1ba07902d20b35d31e21d1f00b824c0e127d06f13336336b23103319037622720d03929503d1ca0241521b921235e17a1be36128a2752e72a526835419330f0e41c917b, 0x1ef0712da04f36601213000e10e23d1d032a0052d22ea23d16b07028a0611832f81e508506c05e2ba30e2a92dc2a036813d20314e25b2bc1d403b04b0c322b3750fa23e30102703112531831012f0d51692511543631ed30131815502c11d24616904808305c0e62c10902480762d333b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked962 : Irreducible (OMA.S_oeis_a002893.g 962) :=
  irreducible_by_cuts 962 953 cuts962 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts963 : List Cut :=
  [⟨907, 0x1, 0x133e24816310217901c2253312c530f08d02125702f23b2811d20ee0df3640022470ee16505427327527d1a010a24132c18a0cb2081cc16a2fb1ee27921626106e02d0391b42d811a2a81282b62b513729428f1c2, 0x25308e14b0252682ac1231581b70a307318e0701c611a3291d737024309119d30c2cf11f1d12e21d61141a41812e60f224111d1ff0372973131211790202e01630d20100e336a31425e0c509b0dd2d132a04d001, 0x523032c0b20f90ff00e2cf33201809628b2a00c810f17d1da1a028801c2841f324316c24e2791e12630c40f525a2fe3012643843171e203e25638032329b0ff0c31ce1f338820d37924b35c26a03404b032, 0x16c01810e12e1601e03311d536924018111227e09a24604613c1440470f916c30c29515d37310434d1a02331090600971dd0453813342fd28426011a2ba31910a0cb1e72652002070bd10b0c800c02622711915b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked963 : Irreducible (OMA.S_oeis_a002893.g 963) :=
  irreducible_by_cuts 963 953 cuts963 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts964 : List Cut :=
  [⟨911, 0x10c0, 0x13672da0d23133880e036134003513104b1a62ca04422a37e2441bb2ba0331110a105104b25532205c07a0662bb21104016f0272e41311231cb26515807c02b24710f10e2712523490fe14f3000a7, 0x940f80353110c611423c3822f70450c513013b1862cf2c41570972b80723050ce03136a2581ec0ea0842b212618433e22f2802912fe00e1561ca02b0d01c224908e2a417405e18a343366028001, 0x3209f31008015a26b1b50e832b2ea29b24822623d18e1420db22f2d42a121200a2c72fe0ad0fb0ff28d0b334e2151c70272af2ab17636c2be1c12403330ab0680aa32601934d0dd3022082c1, 0x1336718737226d0e12310912b615d20809e1612b80e029019a34938408626e14911e2110af02534716d00b2be34c0862b50fe17818f2d634805408e0ee2ed1ee15026a16010917f2e90302ae0fc⟩,
   ⟨929, 0x1, 0x12501c838b28617f0743973323670a02693161b52151a91020e136b23607f11938605207702710e0dd04f2ff19d11700920225106a, 0x5c21926324203b22a0560ca2e912d26a03138531735820a09a0731862de07434333a15619e1e314332d32327d15b3952c0151001, 0x10433a10a22708718726f1f11c10260d11c736929431d0381e11e014234715926a3272250be14520707217811119b278357149, 0x16727304221a1840ea34c1df2ed30606a0af2b301f0bc34f2972aa0290a33112ee37f2f21531b11a932e2cd0e123337230902d132⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked964 : Irreducible (OMA.S_oeis_a002893.g 964) :=
  irreducible_by_cuts 964 953 cuts964 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts965 : List Cut :=
  [⟨947, 0x13801893ae1d9, 0x12bb2030530610d73580b41fd04923f3ae02809d213, 0x25e18d30430803d0db3a61e137b1a630917d0f8001, 0x3691cb0cb0a31e82cf131396397199220104247, 0x2ce14226a33a1e828e2871fa0de13a17d391285352⟩,
   ⟨953, 0x1, 0x11201952c12610e61850e41d41690480201ef, 0x2af0072d80dc34f21f29c26e045245299001, 0x16b2d73ac24606f18126d1c827338b323, 0x29216d26a06d1210ca1f70f923c1bd37b183⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked965 : Irreducible (OMA.S_oeis_a002893.g 965) :=
  irreducible_by_cuts 965 953 cuts965 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts966 : List Cut :=
  [⟨929, 0x10560332e822c0b21202dc, 0x131a0a206e2a531c35b3240213402860d239208e15c1ac2c82762f535034f12833e17833d0b72492f62d22532d5, 0x1123620f207d0af1cb04916c0592122e20b610328b2b333c2b33322f53351051280ab21d1c135a0c419c087001, 0x10d01e2aa2b421026c1b63251271cc15c16838c35e2051801270a82ab3280281ab2dd2430072881740ae2d7, 0x16215017a2ec22b28927c00308009732d0521040e60eb0a633b01b0941743480571f735c1d223918510e1a32e1⟩,
   ⟨941, 0x1, 0x113532722318b2db01219d05c36324e38938e2a529610c32a1841f611d3921a61d20622e433b, 0x7405d33234d1180d421421f15b3a105820027a0d31c21de0732531e42aa24036b23e278001, 0x2053462f40921ea0241f836b1ce01c2532ee1970fa11839d1b61bb03b39f19300d38e3ac, 0x3302e314236f13d2d528827a1ee2bb2d033c2ed1f81f51db04a23c21208b0ba1e631f31e183⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked966 : Irreducible (OMA.S_oeis_a002893.g 966) :=
  irreducible_by_cuts 966 953 cuts966 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked968 : Irreducible (OMA.S_oeis_a002893.g 968) :=
  irreducible_successor 967 (by norm_num) (by decide) (by decide +kernel)

private def cuts969 : List Cut :=
  [⟨953, 0x1, 0x12002761330f10f034824f39d1100e83a02232e809a3281a2, 0x5720d0250ea0c80220f533a34438e2af0ec2061881b9001, 0xc702712317f10b0db1593361932be0eb15f27820127d, 0x1f30463150a102d35c02421a2d21890921542502d6033349⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked969 : Irreducible (OMA.S_oeis_a002893.g 969) :=
  irreducible_by_cuts 969 967 cuts969 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts970 : List Cut :=
  [⟨929, 0x1, 0x123f2aa33a06034b2d50a832c2ff3733842941931ff13b2f901d18004106b27f1bb08717201624e15014a2380502c70012020c61a72f400c0c632b27431f, 0x5811207137b05a2382a526e32628723d15934e19a07c16811602515f0670f83151800ed01b1a60131f309629f2c32b62182a525904e25c247094162001, 0x3331673390a706804a37004f26114119a1db23435122818933d0d60ba37c1a13791cf2b63220d422235a36a2f203907316b30626433027e0be0c4282, 0x23502f29936838d0622173340040d60980111a800d31703723f0db0de14a1a11ae2f03890590b918107e31c04e0df2b22383121c02a80c30b810d1c30cb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked970 : Irreducible (OMA.S_oeis_a002893.g 970) :=
  irreducible_by_cuts 970 967 cuts970 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked972 : Irreducible (OMA.S_oeis_a002893.g 972) :=
  irreducible_successor 971 (by norm_num) (by decide) (by decide +kernel)

private def cuts973 : List Cut :=
  [⟨929, 0x1, 0x109c3251ad1af10f0640df3851740df06737606e20f2910482090922961041c537139a2c213f38900431d06419814f08317c13f3491a132f1501ee0b41cf1461b1277, 0x36e2c400817d15926e32d01414938c29610f2dc22f00324d0671ee2bc2f90af3591d919e08c02d17a26235627a26d1591c81210ba3420e0234349289134132305001, 0x7e1da1002c933e0fd00c2c114c2572562fe10920c2293782f50570e70f81c111406f1d70c20481712cb11b24637604e28e02e22118f2fb1400831c52580291ad, 0x23a07d03312028520d30728409916c0d927b2fa06729b29d1d129107c33b22a2a92d606e2182e50891ca16e3050b72820c22b639720903c1ea0eb0540630c11c415f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked973 : Irreducible (OMA.S_oeis_a002893.g 973) :=
  irreducible_by_cuts 973 971 cuts973 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts975 : List Cut :=
  [⟨919, 0x1, 0x12f62d32613471863512d631b2e809808415210302a29702221c16a2c236528829c0b91a53713261d93742f235e0810d116538b16104105a07127e1753272d529332a33011d25c02007e16432e21d01605235f0ae, 0x61b716d24f07e06532426c13b2e72002f90170643401d61930ad11c26026405c2b51ff2312621fe2b81b51540001c32e612719414419a2ef1ae1b81a307b0693901470b90851212f61c21931170711810a1001, 0x21a34e2962161490140f234f3413490f22e216d04a0341ef29027706111d28710b01034636935519326506a2ff21025a13714f2ab2c728126a1902e509d13514e1a927126e27811b2ec2c113c2280cc13b0e4, 0x2f02c93222c814b19d2ca2272371a91cd1d11a201634223704237f1bb34021539612d0dd3481f41eb10603c0f932435c3300a12cd04d0010c603713a0d42060070540db26b1b325d1e60bf1cf20036b0de2ff0d1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked975 : Irreducible (OMA.S_oeis_a002893.g 975) :=
  irreducible_by_cuts 975 971 cuts975 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts976 : List Cut :=
  [⟨947, 0x1, 0x12df15c0cf3821452f62ef37d0980e30da0df2860a527e2260d512a3153a734711837f0072e30a02151ae2f9, 0x2752212ad21503129238c3553882e416e2942141fb00539b1f61f627800126b27e1811a71e514e0570d4001, 0x2fe20a0ef3632c725336630d1400b13612be3aa2912f533439407130626527102910d1c30c908a350284, 0x1fe0762982490bf39e0010200633960f81bb0342af15a1a42d225926d1e22343a901e15535b16f2102601f5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked976 : Irreducible (OMA.S_oeis_a002893.g 976) :=
  irreducible_by_cuts 976 971 cuts976 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked978 : Irreducible (OMA.S_oeis_a002893.g 978) :=
  irreducible_successor 977 (by norm_num) (by decide) (by decide +kernel)

private def cuts979 : List Cut :=
  [⟨967, 0x1, 0x112001b0210473482f232326d3a12ed3181a8, 0x83823810f91211130a42cf3af2d22a7001, 0x721d20a81650cb0b50a41b918c0b623e, 0x2593292a71ee3bc0a50cd01c0a11cb1bb03b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked979 : Irreducible (OMA.S_oeis_a002893.g 979) :=
  irreducible_by_cuts 979 977 cuts979 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts980 : List Cut :=
  [⟨953, 0x1, 0x11f927718d1d216710511c2bc0020111b813c2482f32731b41731ab1571ca33d1cf14a2920050321be, 0x8919f10632c2931891642750180160881623680b90d304a2de1af20f0211dc3a52440973801c0001, 0x2083760593230882220cb1210fa0cb24104b0fc2c408a11211b00f19929f28038d0fb185129268, 0x1c42f02260140bb0731142213ab1d20182bb3820b01fa1762271d325926805c1772772a50841b4076⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked980 : Irreducible (OMA.S_oeis_a002893.g 980) :=
  irreducible_by_cuts 980 977 cuts980 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts981 : List Cut :=
  [⟨971, 0x1, 0x10c81f22480bf3a018131006e0cb10a, 0x820292991830462f5259296303001, 0xe32601c110134a3582ee1dc11c, 0x11a14f1ff16729123c32b07425f1b1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked981 : Irreducible (OMA.S_oeis_a002893.g 981) :=
  irreducible_by_cuts 981 977 cuts981 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked984 : Irreducible (OMA.S_oeis_a002893.g 984) :=
  irreducible_successor 983 (by norm_num) (by decide) (by decide +kernel)

private def cuts985 : List Cut :=
  [⟨919, 0x1, 0x11b91352493351bd07d16d1a535b2f12841ed06b30e11219c3171d12881c101428d2ba3703270c513c2f91be18313e0133673783373522561693491fb35135f27018203e2141952223393602f714a0142ee24f0272fe0350ae32f092203312069053045, 0x681e018927514f1cd0ed2d81031f81d40071c30a423438f21801a09a36820911835309911d04d2602593930a81b102e0031fb0670ff01f2c817905e0472fe1792b60f51b404f26f0e82ea0010622441ff0c62540981f016c1a91e31c51921071de001, 0x21e0c30012422d531711d2f71722b10ff0452a31e20c22911ba15d2181ce0232a72b32160bd1f427035d37b3462762b91bd25200612d36c2de31636a25b0cf2df1301de2d81553772f72aa2ec2932cc03b34405636703611d0bf22a11e0610822a8, 0x1781f200f0050d736e06e38527b1f50730223821813623780323511332bc0191252050fb11c37520c1872e315f0632ae12e2d72652ed2a204a32b13b2361e216f09e04316311708a0b81d30892de29901028e36b2111100392ca1920483931ef0071bd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked985 : Irreducible (OMA.S_oeis_a002893.g 985) :=
  irreducible_by_cuts 985 983 cuts985 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts986 : List Cut :=
  [⟨937, 0x1, 0x10752d117533e11a07334a0221de2fd1d120f3651400f736124437b0410db1932253361400821ea23a1820350a932d0582b422a2281510ae2752c823e39f2a02ea2d127421a2c334d213, 0x15300e25b3690962b31262dc05c39607316323815b07436622d16d30e08a1650360dc37b32108202803b3a82b125c32e3711c304f1a435b1a23723922751bb15937f351152313334001, 0xac13834827f15b2093463962542851c920134e1921550e232e2672290121fd02905e28c31d0893920003831871b40f91af1970083a229b35f2ea12a2333a71dc0162270292ac1df, 0x3682901453222e914f36b0273060b41591da0a714c0e924c1950943200a02d10211a92343971cc30e34f11909924330003705730102b3a72ac3830532e336035315211a2642fd25a04d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked986 : Irreducible (OMA.S_oeis_a002893.g 986) :=
  irreducible_by_cuts 986 983 cuts986 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts987 : List Cut :=
  [⟨941, 0x1, 0x11d41402f23523213070ae33a0e721702923721229710d39236333601907128723333d29f35611a20d1ed2612533400fd15912b1c72981b52a803c0810820642ea26c13b18a, 0x3782db23c1e92ed07e15d1f52b81b72443a62650e11c62612361671ed1e014024630b16206718c08e1222bf13632d15038e06b37817230e2b02cf2752600f816f1881d9001, 0x2cf0f02fe37e29227f0270c90ae26c0a90ef1b60b83813670752e42cf33c33807b2011780f92d60620303392f32ad2d801715134c0802200dc13006005a37e0611f01a9, 0x27111d2952710cc2f808508835e3740500bd0c212421604b00921e2f00360980b326336632b2ad0412bc0ea32c0330b61ef13314f36f10f2390f00623180741610222863a3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked987 : Irreducible (OMA.S_oeis_a002893.g 987) :=
  irreducible_by_cuts 987 983 cuts987 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts988 : List Cut :=
  [⟨977, 0x1, 0x10f22341371be08209712114c3532e3026, 0x12c26534a0f42130d917b3a51652df001, 0x2550bb3941021580e92b42b938208d, 0x490f018407c3293a10ad1da2a508019e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked988 : Irreducible (OMA.S_oeis_a002893.g 988) :=
  irreducible_by_cuts 988 983 cuts988 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts989 : List Cut :=
  [⟨977, 0x1, 0x11202de3022032d125c1770393930e124b31d, 0x2813511ad01c21c1821623a22c108e2b1001, 0x322e306307d04f0d42061dd2c73282b6, 0x35f15533432935230a03703c34004000a0da⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked989 : Irreducible (OMA.S_oeis_a002893.g 989) :=
  irreducible_by_cuts 989 983 cuts989 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts990 : List Cut :=
  [⟨967, 0x10550e0, 0x100618401200b03f2263091a428b09a1190c123303f33d31b32f2fc06712c345, 0x23e06c0551103753953421ca05414f2d524f0fb1270d134936622a2673c1001, 0x34f03a04e12601120917410f2fa3753a411a14d0a006f20e0b403e2c3364, 0x8829c34f1af2c933d2812860e009b25131c0a93583360941fe05816b29009b⟩,
   ⟨971, 0x1, 0x12d229a0502541d90c80991f60cd30b20401011f30a30512d1d726a245, 0x35415a2a915f00925d2c03aa23b2ea2700520e93801c528e0a20f9001, 0x3b505d03c2480582c035829a3c039132805824f05d0332750ff080, 0xbe3b016513203c07c1282402c616a34e30924e03f1500c82f12fc3ac⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked990 : Irreducible (OMA.S_oeis_a002893.g 990) :=
  irreducible_by_cuts 990 983 cuts990 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked992 : Irreducible (OMA.S_oeis_a002893.g 992) :=
  irreducible_successor 991 (by norm_num) (by decide) (by decide +kernel)

private def cuts993 : List Cut :=
  [⟨967, 0x1, 0x118116d33d3040660e61651182423b016a2690bf05921c1370843050143311a72ea2f7058263230, 0x15c1640b02e82fc35d1e623a2bc13032f00b05f0c723216d1761d806d0491951b929f36c246001, 0x5023701128006412314313f1410761ea0fe36828c2980c33741052082243a616f02317a1b8, 0x3c106c2602e71161b01243753c008a3bb0cf25437318f2f71722430490f903d12121e3282f122e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked993 : Irreducible (OMA.S_oeis_a002893.g 993) :=
  irreducible_by_cuts 993 991 cuts993 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts994 : List Cut :=
  [⟨937, 0x1, 0x136c33a16c1170c512305b10016b27434a0ab2b22ed0ab06a1e913a2cf1f11e624001111e02920b26c32600230413415818d0201b504620026b1f008c2380f002e15b2b40ad02215421c3753563191d333e17638937e, 0x15b18f01a3091f209339110b04d12520b0c11222642ab2830f005d0ba05634536f1431f42e31950292a027d0ea04d23e13803a0712f128b15502c30e0712fb1d127125c37b07c1ce1410502c703325811f05403d001, 0x26b1c00b505b30b2d52cb19333719f1841792b21151210362031751990f12ef33a17d37a2631b717f23415d1a618e30013339821303d24b0e52002aa17a00a2301b03112a706b0dc0b600c3750e637c30c1661dc, 0x5d32714c03037e18c2372bf0170aa1f619b2d818423f29d2b911c12b1023403611930ec02e2431d00d803001334709430a2cb3442aa3623902d60170b639a1dd1d82962e33483202a817a1bf16129205c07a236147⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked994 : Irreducible (OMA.S_oeis_a002893.g 994) :=
  irreducible_by_cuts 994 991 cuts994 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts995 : List Cut :=
  [⟨929, 0x1, 0x115f3932a70291c33260cc1ac28007d19c15c1021302010272bf03e3931c91da0523361d136f02907b32531122936b2af2bb1e733b1fe01a37c08c02f39e3153170c82c40ee2402f235a25d20f35e2b018b1b531821c32516737308e1272f034a1b7084, 0x26217c03f1720bd2ca2ac07421b32d2420b91252a21150132252003170f307b1833153792f800514e15221312333625e2a20b22fd24816b2b00012640ef3922f92a327107c07321e2fb10337f3180ee2880c31f215611119812027f21c0b624b242001, 0x2a827a0700e124f30415f1eb12131808b1cb0e00601af0501090060a82d21e514b2c12ff23d2cc19534e1b918e1550cf2923733371910442932e81cf04208328d13902121910f38c0d809d30f0182f62a620135b20f3360902fa09812b0a924c2e9, 0x6e24e18f16408815205331639013d3352a719906e05826b2c711f21926d2bc12d03a10322a0220690b227e1db0fa3a00c026832c2ef1873760763563540701a41660f800a33c03003823319d0d90440ea33830b2fc10c03b25b39600b2b11e128201a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked995 : Irreducible (OMA.S_oeis_a002893.g 995) :=
  irreducible_by_cuts 995 991 cuts995 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts996 : List Cut :=
  [⟨953, 0x1, 0x13472c115017d2aa1a00012641480b60673a90f00ac1780722ce1173871230ef2f90461e615c2e90230063ae22220d08b2782962b028d0b903d2b522829804b2ea, 0x3650e80b30ef2441981b515f2a038134c34e04f26a0c707808907f03833a07c0e511d0991a007c31536635705c0821643880373240b72ed1c90f0233357072001, 0x29901d2a500d0ae1b91be38b36f37e3011963ae3630941390172653ab3132d205a09f15239b32625f1203a42a20f32a90ba16e29f1970862bd1433980b61df, 0x34738e2d10a60062e40ea2e417b0c91ed16c35a1781b617418c2940cb3aa0f414f03924b18d0560ed06c1881f11712f50f30842330c511c2182d901623d036214⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked996 : Irreducible (OMA.S_oeis_a002893.g 996) :=
  irreducible_by_cuts 996 991 cuts996 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts999 : List Cut :=
  [⟨953, 0x1, 0x11a413e02701435131b39533b1c808d1230fe1210a52970110ff20821022326627c2021d21980043a211633d2ac33f05012f0d319221b38e2b015927105d2c52551f0383073, 0x1d92690461e00f938c1dd29205825918438136e01c32c07936928f2211902ae00003406e0000ff2553843ae2180562973491051e924510d37214229814331d16f2da215001, 0x34401113b1fa39f1380861df2ae05916d0ee2471b53241cd3a217d2ba1b137c05716e0562e131c00e35c00d1e72ae1732552c20ee1fa2d90b704a0f916a0112f41690fc, 0x20029822c24c25d25c3b31e127e26217c1871a027c15403b21329707e2ed05e22c2311a130707716a12a2b821c0b52af00011320431d3483950960331df3393061a80fd1c0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked999 : Irreducible (OMA.S_oeis_a002893.g 999) :=
  irreducible_by_cuts 999 997 cuts999 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts1000 : List Cut :=
  [⟨971, 0x11b6, 0x111118d1f800b06904c03e2430330443120ea10312605d35a0962322973c538535e0b80522f51502ab2ed, 0x3a723535d04d3ad1ea33c31535b0bd35c11d1b519c30e01112f15b10f1eb19802339b3ab2651502ba001, 0x1b61f325a19901b27b1273b112d35d1e23552ff3872540170502f80190383b52381e60e137b1503ae, 0x32a1ac13f38d0c91ea19a0fe2e024d25a30603c29008c1e82970fc26b18220015a10f0c52342bc13a045⟩,
   ⟨997, 0x1, 0x1012036014, 0x10e3d3001, 0x16132f, 0x7f034116⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked1000 : Irreducible (OMA.S_oeis_a002893.g 1000) :=
  irreducible_by_cuts 1000 997 cuts1000 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)


theorem range_irreducible (n : ℕ) (hlo : 600 < n) (hhi : n ≤ 1000) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  interval_cases n
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 601) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked602
  · exact checked603
  · exact checked604
  · exact checked605
  · exact checked606
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 607) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked608
  · exact checked609
  · exact checked610
  · exact checked611
  · exact checked612
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 613) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked614
  · exact checked615
  · exact checked616
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 617) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked618
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 619) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked620
  · exact checked621
  · exact checked622
  · exact checked623
  · exact checked624
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 5) (by norm_num) (by decide) (by decide +kernel) 3
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 313) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 313, (10 : ZMod 313) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked627
  · exact checked628
  · exact checked629
  · exact checked630
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 631) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked632
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_211 0
  · exact checked634
  · exact checked635
  · exact checked636
  · exact checked637
  · exact checked638
  · exact checked639
  · exact checked640
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 641) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked642
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 643) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked644
  · exact checked645
  · exact checked646
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 647) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked648
  · exact checked649
  · exact checked650
  · exact checked651
  · exact checked652
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 653) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked654
  · exact checked655
  · exact checked656
  · exact checked657
  · exact checked658
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 659) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked660
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 661) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 331) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 331, (10 : ZMod 331) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked663
  · exact checked664
  · exact checked665
  · exact checked666
  · exact checked667
  · exact checked668
  · exact checked669
  · exact checked670
  · exact checked671
  · exact checked672
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 673) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 337) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 337, (10 : ZMod 337) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked675
  · exact checked676
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 677) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked678
  · exact checked679
  · exact checked680
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_227 0
  · exact checked682
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 683) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked684
  · exact checked685
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 7) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 7, (10 : ZMod 7) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 2
  · exact checked687
  · exact checked688
  · exact checked689
  · exact checked690
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 691) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked692
  · exact checked693
  · exact checked694
  · exact checked695
  · exact checked696
  · exact checked697
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 349) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 349, (10 : ZMod 349) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked699
  · exact checked700
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 701) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked702
  · exact checked703
  · exact checked704
  · exact checked705
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 353) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 353, (10 : ZMod 353) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked707
  · exact checked708
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 709) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked710
  · exact checked711
  · exact checked712
  · exact checked713
  · exact checked714
  · exact checked715
  · exact checked716
  · exact checked717
  · exact checked718
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 719) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked720
  · exact checked721
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 19) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 19, (10 : ZMod 19) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 1
  · exact checked723
  · exact checked724
  · exact checked725
  · exact checked726
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 727) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked728
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 3) (by norm_num) (by decide) (by decide +kernel) 5
  · exact checked730
  · exact checked731
  · exact checked732
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 733) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 367) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 367, (10 : ZMod 367) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked735
  · exact checked736
  · exact checked737
  · exact checked738
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 739) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked740
  · exact checked741
  · exact checked742
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 743) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked744
  · exact checked745
  · exact checked746
  · exact checked747
  · exact checked748
  · exact checked749
  · exact checked750
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 751) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked752
  · exact checked753
  · exact checked754
  · exact checked755
  · exact checked756
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 757) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 379) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 379, (10 : ZMod 379) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked759
  · exact checked760
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 761) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked762
  · exact checked763
  · exact checked764
  · exact checked765
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 383) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 383, (10 : ZMod 383) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked767
  · exact checked768
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 769) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked770
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_257 0
  · exact checked772
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 773) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked774
  · exact checked775
  · exact checked776
  · exact checked777
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 389) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 389, (10 : ZMod 389) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked779
  · exact checked780
  · exact checked781
  · exact checked782
  · exact checked783
  · exact checked784
  · exact checked785
  · exact checked786
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 787) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked788
  · exact checked789
  · exact checked790
  · exact checked791
  · exact checked792
  · exact checked793
  · exact checked794
  · exact checked795
  · exact checked796
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 797) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked798
  · exact checked799
  · exact checked800
  · exact checked801
  · exact checked802
  · exact checked803
  · exact checked804
  · exact checked805
  · exact checked806
  · exact checked807
  · exact checked808
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 809) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked810
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 811) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked812
  · exact checked813
  · exact checked814
  · exact checked815
  · exact checked816
  · exact checked817
  · exact checked818
  · exact checked819
  · exact checked820
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 821) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked822
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 823) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked824
  · exact checked825
  · exact checked826
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 827) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked828
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 829) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked830
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_277 0
  · exact checked832
  · exact checked833
  · exact checked834
  · exact checked835
  · exact checked836
  · exact checked837
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 419) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 419, (10 : ZMod 419) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 839) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked840
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 29) (by norm_num) (by decide) (by decide +kernel) 1
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 421) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 421, (10 : ZMod 421) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked843
  · exact checked844
  · exact checked845
  · exact checked846
  · exact checked847
  · exact checked848
  · exact checked849
  · exact checked850
  · exact checked851
  · exact checked852
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 853) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked854
  · exact checked855
  · exact checked856
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 857) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked858
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 859) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked860
  · exact checked861
  · exact checked862
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 863) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked864
  · exact checked865
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 433) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 433, (10 : ZMod 433) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked867
  · exact checked868
  · exact checked869
  · exact checked870
  · exact checked871
  · exact checked872
  · exact checked873
  · exact checked874
  · exact checked875
  · exact checked876
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 877) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked878
  · exact checked879
  · exact checked880
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 881) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked882
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 883) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked884
  · exact checked885
  · exact checked886
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 887) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked888
  · exact checked889
  · exact checked890
  · exact checked891
  · exact checked892
  · exact checked893
  · exact checked894
  · exact checked895
  · exact checked896
  · exact checked897
  · exact checked898
  · exact checked899
  · exact checked900
  · exact checked901
  · exact checked902
  · exact checked903
  · exact checked904
  · exact checked905
  · exact checked906
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 907) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked908
  · exact checked909
  · exact checked910
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 911) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked912
  · exact checked913
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 457) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 457, (10 : ZMod 457) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked915
  · exact checked916
  · exact checked917
  · exact checked918
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 919) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked920
  · exact checked921
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 461) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 461, (10 : ZMod 461) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked923
  · exact checked924
  · exact checked925
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 463) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 463, (10 : ZMod 463) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked927
  · exact checked928
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 929) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked930
  · exact checked931
  · exact checked932
  · exact checked933
  · exact checked934
  · exact checked935
  · exact checked936
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 937) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked938
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_313 0
  · exact checked940
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 941) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked942
  · exact checked943
  · exact checked944
  · exact checked945
  · exact checked946
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 947) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked948
  · exact checked949
  · exact checked950
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_317 0
  · exact checked952
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 953) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked954
  · exact checked955
  · exact checked956
  · exact checked957
  · exact checked958
  · exact checked959
  · exact checked960
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 31) (by norm_num) (by decide) (by decide +kernel) 1
  · exact checked962
  · exact checked963
  · exact checked964
  · exact checked965
  · exact checked966
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 967) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked968
  · exact checked969
  · exact checked970
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 971) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked972
  · exact checked973
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 487) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 487, (10 : ZMod 487) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked975
  · exact checked976
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 977) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked978
  · exact checked979
  · exact checked980
  · exact checked981
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 491) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 491, (10 : ZMod 491) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 983) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked984
  · exact checked985
  · exact checked986
  · exact checked987
  · exact checked988
  · exact checked989
  · exact checked990
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 991) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked992
  · exact checked993
  · exact checked994
  · exact checked995
  · exact checked996
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 997) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 499) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 499, (10 : ZMod 499) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked999
  · exact checked1000

end Barrucand1000

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1.H3 := by
  intro n hlo hhi _ _ _
  exact Barrucand1000.range_irreducible n hlo hhi
