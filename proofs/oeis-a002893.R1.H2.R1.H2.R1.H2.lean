import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1
import Mathlib

/-!
# Barrucand polynomials in degrees 301 through 600

For a monic factor of degree at most n/2, reduction modulo a prime above n/2
forces divisibility by the residual reciprocal polynomial of degree n-p.
Further primes successively lower the degree bound. Each cut checks a
factorization and a Bezout identity with a product of Frobenius differences.
The monic factor keeps its degree under all of these reductions.

Original conjecture: Zhi-Wei Sun, https://oeis.org/A002893 (March 21, 2013).
The reciprocal-polynomial and prime-power results are due to the preceding OMA
reductions. The coefficient-list and packed polynomial arithmetic adapt
https://github.com/lefttosolve2/open-math-agents/pull/246631 and
https://github.com/lefttosolve2/open-math-agents/pull/258139.
-/

open Polynomial
namespace Barrucand600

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
    reduceAt p A ∣ R := by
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
  refine ⟨c, ?_⟩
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
  have hgdvd := shift_factor ha hab (hhalf.trans_lt hl) hv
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
    have hf := shift_factor ha hab' (hbad.2.trans_lt hp) hfirst
    have hr := natDegree_le_of_dvd hf ((reverse_monic (n-p)).map _).ne_zero
    change (A.map _).natDegree ≤ ((reversePolynomial (n-p)).map _).natDegree at hr
    rw [ha.natDegree_map, (reverse_monic _).natDegree_map, reverse_degree] at hr
    exact hbad.1.ne' (cutChain_zero ha hab' hbad.2 hr hc)


private def cuts301 : List Cut :=
  [⟨269, 0x10210280db, 0x10840010b60b404f0260180b602a0bb08a1050a40aa0bd0110a205e0e61090560060240800b30a0017064068, 0x5c0aa07107b02a0160d60b20700e10250ce00e09010002108009003b07705b0a40e706d07d0400cf089001, 0x10a0fa06c09b0fc0970be0d903605400305f0ee0480e20a50850520cf0b00fb05005102b07f03a07a09d, 0xb601f0cb01d0a504610303f0640070ac0a10bd02e1040fa0620ac0270080c803900801502d10c032002014⟩,
   ⟨271, 0x10ab, 0x10030a00f002b0bb04d0ca0e809103e0a40f505904a02a0710f20880880ca0ea0dd04e0370cd10100608e00f, 0xf20fa0750c31020d400d00101307e0b105103200b07c0a20ea0d50b50af00305c04b07410909707810c001, 0xf70d60ef0b70c500a0570ec09d07107d07a0c40e40b80780db06c0700a10340b60d90f60db02c0300da, 0xfc0900d60ec0890af0bc1090f508a0710c407208a0370680680a60b900e0240560b003200c08200f07f0e4⟩,
   ⟨281, 0x1, 0x10ee0e603e0f903b06f0cc11509d06607f06b09d02909b0890480270e1012, 0x1181011090350680400f10d80740880441120e40c20600c405d0d602b001, 0x3b0fc00104008d0660a109909403d0b61170740920a904b07c1150bf, 0x1b00d00a01f0b703503d0090c90a31010fe0a404607a0e30a60760fa0a5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked301 : Irreducible (OMA.S_oeis_a002893.g 301) :=
  irreducible_by_cuts 301 293 cuts301 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts302 : List Cut :=
  [⟨281, 0x1, 0x10270b30640cb0480040b20560700b30930530fc05800205a09e0e100804610f, 0xdc08c0a40ee10102408c0120400a710f05f0800c403309304b0410da0f2001, 0x780100b206b01410204c00807210701b0610550bb0b10c3076075011052, 0x9b00a0ca0c008903f01407c0810340fe0890060950310d80080ff0d20ca080⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked302 : Irreducible (OMA.S_oeis_a002893.g 302) :=
  irreducible_by_cuts 302 293 cuts302 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts303 : List Cut :=
  [⟨271, 0x10df, 0x10c701a0e40e10cf0180110ab0cd0cd02300108002c0470790170590c50ac0160a60c609e0a50530c40a308d0d8077, 0x8b03709710e1020080d90710fa0820ce07105308903402605d0260630170480650690a40880491040ae009048001, 0xaa03101108010100c1060df0f10f50880f60a10590060eb0c208a02405e0521060900c60f00ae0720df0ec0a5, 0x7f0180150890ea00d0d40060830b80d005e0ca0f40750ee0281010790a50950720671070b80110420840c6052035⟩,
   ⟨293, 0x1, 0x10c80891120f50e300b0c51170fb0a6, 0xb203d04509906e10e06400f05d001, 0x11303e06a1240bd0140280a3097, 0xca00510e0240a90fb0000540f4016⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked303 : Irreducible (OMA.S_oeis_a002893.g 303) :=
  irreducible_by_cuts 303 293 cuts303 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts304 : List Cut :=
  [⟨269, 0x10f70560370ec081106, 0x103305607808e0120f401e0cc06a0690ca0e30bf0450eb0b900c02a0f00571020d40490450c90661050f2011, 0x4c03e0320d00d003a0cb05e04905605309a06b1010ee0da0bb00b0a70cb0e80e70540bb04a00a05e0da001, 0x1090a50d30750cb0e605a01c01609805a0ed0970ff0360fa04706c0df0ef0a40ee07400b0170c201306c, 0xd30f604510302f0710160eb0f70e80030b505703800e0d90560330a80d000504009709a0480540680f9015⟩,
   ⟨281, 0x1051, 0x10860200030c102201b0910c10570e806f06905f0540df0510db02a0710430dd0f9, 0x510290c90eb02910209601b0b10660910680720b302b0d50b10310f20dd093001, 0x8a0b710c00c00b0810aa0b90ef0240f00b805301f0650580530d50c50a908c, 0x4f00d08f09204809b0cc0e307b0eb0090d510b1090ae0400bb0bc023047058096⟩,
   ⟨257, 0x1, 0x10310950d40590180c805b0f30130d60a60490d503c0880340940060fe0300880570800490160fc09504509301307f0790990400bc0de0570210820dd07e0b203b03509e0fb045, 0x5f0d108d03405c07e0d204103c0d70420b70530a50600b70ed06c0660cf0420b504f0ad09e05f0520700ee0130340b503c08004101b01b0470880090570990f50370c40d0001, 0x880d40e00db02302208a0c803f0830390fb0c30820890060530ad0ee09a0fd08c05e05009105a01e06b06e06a0770d706408c0bd0830cc07c0e70150d60f30ce10001a07a, 0xc20e804f0df08e09d08b0c60950c50550ca08e02b0ea08809601a0440a50490a30dd0200fb00006d09c0260fd02e00d0530120690ad0750290a40a306505a0530ab038082080⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked304 : Irreducible (OMA.S_oeis_a002893.g 304) :=
  irreducible_by_cuts 304 293 cuts304 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts305 : List Cut :=
  [⟨277, 0x103c0ea0ff0680e010601a, 0x107b08302a05701511304304b00409309908c0ab0390270240d90d9041101106, 0x660121080a010b0df0c603e0de0c30cf10608110405b0410f704702809a001, 0x480d303b03705004f0c30f60bc07f09b01e08d0091000d60760270e4070, 0x270e703d01c0ba0bd0d30da02000f08910d0010ff06e0a111407a07602f00c⟩,
   ⟨293, 0x1, 0x112003b0dd0740fb00200e0400b610911803b, 0x211d08412103d04a0ed11d0c1103005001, 0x820a80570590870090600c90ee10605a, 0xe804e00210a0e802511604a1090480db0c6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked305 : Irreducible (OMA.S_oeis_a002893.g 305) :=
  irreducible_by_cuts 305 293 cuts305 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts306 : List Cut :=
  [⟨233, 0x1, 0x10ad0ba0490dd0ca02409f07c0930840c505303b01c0cd04c0bc05108707b09f0b10c00d10bc09b04d08f04202d0e50ca01607a0820b901f0b004504e0080db0a30030640db03e0b60530cd0d205e0bb09205805c05201e09c08503d0610e507a0b50d90290ad04207402402a057, 0xbb09c06809e0280ce0a804c0070c009001c0bb0b00d409f08a0d00470220220bd04c08903b0ad0ce07c0920660930190dc08203d03c0c70a80d802f06e07d0c407501107c0800d803f00402c0170a003302106d0470a50a90cd04401c05305605709c0b10030b90d909803c001, 0xd50030b905f0ac05400902707004c04b0610190d10350370b60d30d607c0e701e01202f0170470300870b40cb0b209f0a40b107d05f08302f05009909901c02d0d207709c0520b70b500106c01204501a0b600c01b0370b206d0a30a100c0e10590630410850e106600c, 0xdf00e0750450b602700e0e000900d08401c0bc0a10760a800203702903f0c006e0c403a06509e01303207c03701504504d0370880a402401e09609908005a02b04f0ac04805506908e0000d803809b02107405f08a0900c000c0250cd02b0510c60ca0d007608f0ac03006d087⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked306 : Irreducible (OMA.S_oeis_a002893.g 306) :=
  irreducible_by_cuts 306 293 cuts306 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts308 : List Cut :=
  [⟨283, 0x1, 0x10760240a701d02c0930650d703b08900b0ae07d02c04f0ff0400ad0310ac0160d300b07904b, 0x280bb06c10907205b0440e702b0370780070520280a904608004406d0310850bc0150a5001, 0x250ac11709b09e0d70f80ea0bd0c303c04a0db11504609109f0040d203a07e03b0ba088, 0x1100da0aa0c901f02b0a509808e0d403107504f0ba0c10c70700aa0cd03b10d0e1114040004⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked308 : Irreducible (OMA.S_oeis_a002893.g 308) :=
  irreducible_by_cuts 308 307 cuts308 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts310 : List Cut :=
  [⟨271, 0x1, 0x103d0d202301f0d306608b0d209d0700cb1010c405b03609500207d0bd0a809c10401108c0570b403a01e10c0530b10b20b300a0310ef07e0f8064, 0x7f0560c503c09e0b700703b0fc0fa01f08b0700f401a0af0240700eb0af08900503801c0ef0631090110db0d70e004a0eb0e00c90e41030d2001, 0x510af08e0c305b0020ef08e0670f40f10a50c80930d904700608b03b0e51080930310340dc09606a04404107510d0a901b1030cf08c0190c8, 0x800500fb0d81010540bd0b203a06105e0f80580d00cd10501b0cf0600f505003204b0460d40440270d20b40ae0520780e200409e00609804b021⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked310 : Irreducible (OMA.S_oeis_a002893.g 310) :=
  irreducible_by_cuts 310 307 cuts310 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts312 : List Cut :=
  [⟨277, 0x1, 0x10ea07211306a0010b80ee0ea0c80cf0cb09e06603f0a503104d05400301708f1070a801a0ff0210df0bb0810070d902d0570a3060, 0x9d0230ea0130ca00c0820e40d800c0440960430120ed11100705b10a0cc0ce0340bd0c10270fd0d303902800308f0b204902b001, 0x240ac03d0ac04c01707103204e06b03b05a0420f203908d05f03605608e0000a00e609103200e10b0720ad03705e0080f6074, 0x960070ea0e708d0af07507305100710a0e50bc02d0220780e20ea1010e90bc0310ff0ad0ad06c10c0d40240380fd0b307b053046⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked312 : Irreducible (OMA.S_oeis_a002893.g 312) :=
  irreducible_by_cuts 312 311 cuts312 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts314 : List Cut :=
  [⟨281, 0x1, 0x10d30c00560010ee10505f0f608c0340370ef11205e01001104203106a0420d508b0d907b0f90e70930a20350300c806d103, 0x2c09907909d0d609b0170ef01803f0eb10403f0350020fd0fa05809b1080a808c0240ed0330b806e0c100e0be0d4046001, 0x802d01d10b01d05c0ef0ef00a03b0bd1020870720be00810908f0860cd1160cc0e40340f70210ea0dd11204a0b9030, 0xc203e0c10b905d0b00c60180700310460fe08406507905500d03b10f0e31040800db10d00b0d90de00c117078067060117⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked314 : Irreducible (OMA.S_oeis_a002893.g 314) :=
  irreducible_by_cuts 314 313 cuts314 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts315 : List Cut :=
  [⟨257, 0x1, 0x102e0a70ed0e20c901106107f0ac0370fc09f07c01e0b204f05503704506704302f04f0e30780db0690130f504a03504f0d30f60530160610da0c00de0270880680690f800c0ae0f20570ab0550160880490a80e00bc03b, 0x930660bb08901d0b60ef0670850f605106605400e09b0c204a01d0040530ab0d508409f00900b0e907f0ab0800c30920c108e01c02f0590780740690760e206803607a07709a0c50c800e0df08003708601f0960d3001, 0xd90ac0be0d20b909b05001505406b05f0320760eb01c0d902e09a0d50b008e0bc0a305805f0e206405f0f90760690370af00507a01e09708a0950b000b0bb0020f10be0a708e05f0a202b06c0670ee0a90a60c1009, 0xc40a702b0d60f50f30b70dd0f308d0f104d00a08f02e0fe02a0bc1000ec1000820d60d304e0d207f0670790b105b0790560a40410e40770850230180490fc0370610f40c905309207605e0570860460560c208f014075⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked315 : Irreducible (OMA.S_oeis_a002893.g 315) :=
  irreducible_by_cuts 315 313 cuts315 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts316 : List Cut :=
  [⟨307, 0x1, 0x10a20650cf11f0eb1240380cd072, 0x470770bd0b700405a030091001, 0x9803111708d074109015030, 0x1310e205a0af02e0c501f0d9090⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked316 : Irreducible (OMA.S_oeis_a002893.g 316) :=
  irreducible_by_cuts 316 313 cuts316 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts318 : List Cut :=
  [⟨311, 0x1, 0x106209e0f20e10690b500b, 0x10c06910a08e0740d5001, 0xdf02101711b02a0a1, 0x1e1360b505408d075055⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked318 : Irreducible (OMA.S_oeis_a002893.g 318) :=
  irreducible_by_cuts 318 317 cuts318 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts319 : List Cut :=
  [⟨313, 0x1, 0x10480620af06413412a, 0xc00a400d04e0f1001, 0x900780ab079103, 0x540c20e31120d4002⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked319 : Irreducible (OMA.S_oeis_a002893.g 319) :=
  irreducible_by_cuts 319 317 cuts319 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts320 : List Cut :=
  [⟨313, 0x1, 0x106208e05612d0110cc12e, 0x730420730c90480d7001, 0x1060bd05a0570190a5, 0x11c09408b0180cd0ba041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked320 : Irreducible (OMA.S_oeis_a002893.g 320) :=
  irreducible_by_cuts 320 317 cuts320 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts321 : List Cut :=
  [⟨283, 0x1, 0x103a1070160fd0a80ef0f804700703b04e0510df06107c0d508707d03c09c0440fb0ae1080440840f60460840d40130e010509e0850eb0d8034, 0x11202d01f01c02d03400e07b0fd0080370bf0020990090450850830a20621000ee02d0e30b00f909e09a0c40710cd0bb05c06905010f0e1001, 0x7809a0c906405006d0380400430ee0f510207f0d10c00ea0ac00b09c0790620290310c50e104d0660230b40861020930531060190900fc, 0x4210d0b105509e05d07805410603906e0c50eb0d206b0a40ab05110700f05f1040320b10910630920450ed04801e0c404506c05f07108b0ec⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked321 : Irreducible (OMA.S_oeis_a002893.g 321) :=
  irreducible_by_cuts 321 317 cuts321 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts322 : List Cut :=
  [⟨307, 0x1, 0x108f09112a0b10f009f0f50e40d11190bc10604d1200f4, 0x1220430530f90770e712c0750a30f808e00202a0a4001, 0x800d711202610408407b04a0b90ae00c12900b02a, 0xb41140580e30b204b08b06e1100cf0320c00de0fb082⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked322 : Irreducible (OMA.S_oeis_a002893.g 322) :=
  irreducible_by_cuts 322 317 cuts322 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts323 : List Cut :=
  [⟨293, 0x10c5, 0x108a0260fc0b802408c05e11b07e10204d03d0890b204803009c0ec00e0bc04205511e0640ae0ea0160090f9, 0xd60fb0960b90830df00304504b0291160370060430eb03e0ab1120d203a00c03a0630de0150770fe09b001, 0xda0ff1180cf0e402a0fe0b80a300611f02b0770d00081040c80a509e01b1100b70a00c808706e02d117, 0x2c1000311121150170a10e80c60a90d80e209507504e03902c07200d03701c0ef0a511e01602c03d006054⟩,
   ⟨313, 0x1, 0x10c81000280c21010b61230760ab056, 0xc0ce00902a0d0000121132071001, 0x210c410c0f810b02010910d03a, 0xd103f0cc1270331030280600650b6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked323 : Irreducible (OMA.S_oeis_a002893.g 323) :=
  irreducible_by_cuts 323 317 cuts323 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts324 : List Cut :=
  [⟨311, 0x1033, 0x111f0610590271020b012a0c305b05a09e015, 0x5905112413110302a01904a03c0a8018001, 0xd300a0cf0530380670af07408d00b0c4, 0xe502912b1180b50230720c50b211f0ac133⟩,
   ⟨313, 0x1, 0x10f21350c10c605a01110805b0f304d0f3, 0x930321200280ac0b90bd0d6025047001, 0x10f12812d13712f1080450d1072063, 0xe60db0d50f20f50651070771150c90f4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked324 : Irreducible (OMA.S_oeis_a002893.g 324) :=
  irreducible_by_cuts 324 317 cuts324 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts325 : List Cut :=
  [⟨311, 0x1105045000063, 0x10830bb0c802513305d08d014071046, 0x9f03e0440320e211105f0b40b4001, 0x90dd05b0930c50a90230410cd, 0xc207711501a0c00000fa0c1043072⟩,
   ⟨257, 0x1, 0x10fd09a01408d04a0e70ce02101403707f03b0c108702a0e70940730ba08a0f902609f02a01d0c206c0910fc03702d07608c0c10b40810ca05002b05c0f508608702d09e06a04c0d00060d906d09e0110320c308e0690e80c60ac05a0600ba0ef0ae0a706b003, 0x320530ce00b06707208d02c0f301506506106003e0a908005600003e0fa0090d70270ee09702a0840a40b40540a70cb02e02705b07805f00a0210ca0e909700804409d06609e0f30ad0b505d0d40f806602709c0570e000c0a7088064081058061077004001, 0x590a90ff01109c0160b903906d0040bf0b207101304306d0f00d90260050fe0880d403805f0ef0210850bd0af06d0ed0fd07a0cc0020030300a30e203f0e30b10f901407c02d07503a0100ad0cb00505d0550c703c03e06a0ff060047073081078058095, 0x130190e70bc02e05d0dd05806d01f0ad0ac0450fe0e20d805b0210710f908a0ea0050ff0680f001701204306101f01209307009c03e0290f20380e80dd0630e90fd04d0330010b200f07801006d04a0270c50170b90bf0710c30b10dd04c0360af0cd01d0a7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked325 : Irreducible (OMA.S_oeis_a002893.g 325) :=
  irreducible_by_cuts 325 317 cuts325 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts326 : List Cut :=
  [⟨281, 0x1, 0x107407100508a03a06a02c1071180ea0e201a0f20820d40d40e003a0d40b404206905104503203a0730f607c01a1110bf00f06d00201e0530f309c07d0b005f00d09f03a, 0xbb0dc0fb0580b10620980ce01e04702c0690fa0c60b508f11404e08e0820110120c107a07702706106c0bc0820030a302d03a10f0821130d711004c05c0890880a5001, 0xf06509c0170bc00b0dd04210806b0780b60e70ae0850b60e507e0d60770140ab11503c0130540970390a40c102a0920b210a1180ec01b0bc0540640b410f0bb0b9, 0xbf03607200600901806f08a03804e0a81160740870a706104f03f02b05b0100970e608c0111130b003d0bf07d0c80ca0eb0e00de0a304b0ce03506c10109b05a030048⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked326 : Irreducible (OMA.S_oeis_a002893.g 326) :=
  irreducible_by_cuts 326 317 cuts326 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts327 : List Cut :=
  [⟨311, 0x1064048, 0x10650210410e30f20b11041240130d00cd0f0015058, 0x3f13308201803809b06909402d01b0700d80d2001, 0x1609d03408203205502d0fb00d0b704b0a4063, 0x980d51290990070090b70fe0080ef05306a0c20d8⟩,
   ⟨313, 0x1, 0x104f0e803e0d507d00e0ea0c301a0380600170f5010, 0xe90d106300b0220c910204f00e1330de03e0ea001, 0xc90540110cd0080c70860060830c00b708a0fd, 0xd0cf0701050490dd0ea0f60770350ce06012a018⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked327 : Irreducible (OMA.S_oeis_a002893.g 327) :=
  irreducible_by_cuts 327 317 cuts327 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts328 : List Cut :=
  [⟨293, 0x1122019, 0x106d0ca0e40730a80ed0e10000050a609a11708006f07511700207511d0dc07a10001f0bc0f40a40f70920070a805210b017, 0xa60fe0291180d803f0d003c03a04e0980cc02e00202111d0530c70d80c404e0fe0d90970a90d002c0251210b60fc0b8001, 0x9601f0010590b20aa04905e12300a07104f0ff0fd0960f80d411e04a0dc00c02f0d30fc06408f0bd11902a03f03307a, 0x650bf0660610550080970620a408c0b100a05805c08205910208506408d0c203d0aa0a60f200a03d0b90ab01001b059098⟩,
   ⟨317, 0x1, 0x10f20510d30651170480d71050b400206b, 0xff11002e0bd04e03f06710b09b04b001, 0x541020b304f10403a11407b11100b, 0xea0730690a106610e0db08c0a61260c0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked328 : Irreducible (OMA.S_oeis_a002893.g 328) :=
  irreducible_by_cuts 328 317 cuts328 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts329 : List Cut :=
  [⟨307, 0x1, 0x102f1100c10960b707d0341290a80b401b0270e101500d0970c811f01711b105100, 0x2e10b02400306912110f0d707e0880a008c00212002311507e10309005f104001, 0x3b0ad05111d01a12d0770ac02f1110e10b30030740240d710f03b05e06704a, 0xa71140a909a05907a11203c1260d704803000910b06e01d03f1240a90a610907e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked329 : Irreducible (OMA.S_oeis_a002893.g 329) :=
  irreducible_by_cuts 329 317 cuts329 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts330 : List Cut :=
  [⟨281, 0x1, 0x10190cf06511809e0a20bb0800700b20ae02e0ca0b804f04500e1180640af0320d609b0380f211505204402710c0c306502600805101504905904f07c01809a1040ef0e81000aa0d9058, 0x5906001b0ed0650d90b210a01f09902404c03310406208309304e07a09104708102f07b0f102504d02f0d80b40b804e05c04f0300fa0c90271160fe0ef06007a06a0650f4089100001, 0x4a09d0d50a700c08a0290320171180751100bb01f0420740f50af0ee11805b0010050f20ec10b03004209410b09e0750951100c70bd06d07f0d90a10670240dc02b04102c065111, 0x7f0d30460d10cf01f0ad07602904e0200d90ee08c10a0b002f03d06a05608e00704d0ce07108d10f07508f08e03a0ee1170be10b0ea0300cb10002604710d0070f00f80c300c0ad090⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked330 : Irreducible (OMA.S_oeis_a002893.g 330) :=
  irreducible_by_cuts 330 317 cuts330 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts332 : List Cut :=
  [⟨313, 0x1, 0x10600a609f08c09a05f02607d05500a12011a11712005206705e0c109b, 0x190d403c0e705e11702712204611210a0810f90560da0d711e0d9001, 0x10606913308707c1020190aa0c60e90440c30d10d408c0500ac030, 0xfe13210706d0070db1000ab08d00b13300d1140400b401b0770400d7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked332 : Irreducible (OMA.S_oeis_a002893.g 332) :=
  irreducible_by_cuts 332 331 cuts332 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts333 : List Cut :=
  [⟨293, 0x1, 0x110e0ce11e09306211211f00408e0770340b20610a010b0df00a0fd0ac0160850c30a90ff08107f0780dd02a0970e00830a70e200c0c50ae107106060, 0x1d0fe0b803002304d0960230b30fa0b109b06903f0e002009809f02605503701e10010302c04706908d10b0370c11110f20170140da03d01e017001, 0x6e0fb0d908800e04a0de05a02d00b0d10fa12109e1240290da0c706904911906701600e06f0b20580710d00c300a11e0ed01910608e0bd11c122, 0x950d10a603a0e202802e0df02c05d0330cd0290ae05503909e0b60e302b0f504409601c09208805f0e90db0580ae0f31040eb00208709b0990fc07e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked333 : Irreducible (OMA.S_oeis_a002893.g 333) :=
  irreducible_by_cuts 333 331 cuts333 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts335 : List Cut :=
  [⟨317, 0x1, 0x100e01710b12507c07304c0621300050020c80b20ba0e10320e4015, 0x1d02607600003602a11713c0be0f901b0390ce10e0a90ad12f001, 0xd60500de01a11806f0c302e1060ab05f05300805c0850a0137, 0x12a12503502b0f711d0c10cc0f10420b90980400621040880ef00f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked335 : Irreducible (OMA.S_oeis_a002893.g 335) :=
  irreducible_by_cuts 335 331 cuts335 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts336 : List Cut :=
  [⟨313, 0x1, 0x10770030b11330fe0f403a0f40630cc04811402b0b90f50d00520be0ff0150281370a1, 0x6007c03607508c10008406d00112b0580c110901a0280c80930b211b1010490c2001, 0xbf0290810e30fc03e00604904f0b01320ca0ad0820b300610209411c0de114136, 0xd40771201060500620fc1370091210331210f21160770ab0891210c212b08d04e0cb⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked336 : Irreducible (OMA.S_oeis_a002893.g 336) :=
  irreducible_by_cuts 336 331 cuts336 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts338 : List Cut :=
  [⟨331, 0x1, 0x10621490060150f710407a, 0xf60b50dd0690070e9001, 0xde01304a06a10a143, 0x4f01d01e0ec07711b11d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked338 : Irreducible (OMA.S_oeis_a002893.g 338) :=
  irreducible_by_cuts 338 337 cuts338 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts339 : List Cut :=
  [⟨229, 0x1, 0x109b00a0940a80c605d0ac09009c03602909c08c0d607d0b70af0510740200cc0d603a0be00905c02d0e00ba0df0de0530d208309f04a0170b609a00a00702107208b0180b403202108007702603202f00e0d60c30ce03206c04e0200410060220cf07d0710e40830d80c800107400a0140bc0490b30bb0d30760d207a0700990470a90a404c0c30240460900aa0710bb0dd0a809501400700d0180c90c707d01005904804e, 0x2f0cc02d08302301c01009c00407409f0c10420350800370a80020c208d07a0b30d90930300870e008c0a20e205d0070d700f0890c50af00309c06304b0e40ce07c0d609a0350e005e04f0310660280ba0700580ad03c0740b30a905908904107d07c03403c0a400f0560b303b01404b02b0110850c20370c90b501c0510d002108706e0910410de00c0d00000120c50c805b06808008d06a09206d0e00600620c704a001, 0x1a05909309a0070c902800709909c0dc00f06a05201407e0d207a02903409608e0b50170ba0950c402306403a06c08801900e0c00d302a04406b00f0030b40b70960bf0a701005309c03701f0d80c20210ac0b80b608d02d00800004f08409709305b00406501b0360e102c0db0480c508907909609803000206103e00a02e0ae07f0560c90b105806b02f08000901600d08b09a0cc07100208301a0b50550de0270b2, 0x760c80480100990520640c609f0850100380450550890310050150ac0780c900d03105f00107707707d0dd0810770690dc0d10ac0bc06e08007902b03a0b407000b0b402406701a05206a0ce00a0590ba0a206e0a30920b102a05c08e0c804003c03101f0af0c908a0b201e0290330a20370580b407f09400b0850030420940ad05104204e04e07e0d401404d05c00907402e07509a0cc0c50c60db0480e206702200901b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked339 : Irreducible (OMA.S_oeis_a002893.g 339) :=
  irreducible_by_cuts 339 337 cuts339 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts340 : List Cut :=
  [⟨293, 0x1, 0x10170a90ae0920bc0b40eb1140a50d90db0540a000603101b0280f411702b0400cf0ba12100d07602201c12009d11412202107e0220cb0d70ad07e09605811f00e02502c01a067, 0x140c30c20760220b607f0c20b20f90ec0840cf0000f60250ca0a81110a800e11f0400740650c41190730e403a04c0ec09e07206300d0a103c00e0730a10f800507904310e001, 0x130b00690ac10c0380000c70550d40f20510db08511c06b03a0b00c10a611504a0691210bb0b80180f40dc0e50d90430920af10801007700d11111a01307d07a05c1090af, 0xc10ec0271150501080a306907301006d0681030f609c0250230640e311011711504000d07600508e0500920f60220f30090560ee0581080ac00a0d601102e0f30ed00f0440dc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked340 : Irreducible (OMA.S_oeis_a002893.g 340) :=
  irreducible_by_cuts 340 337 cuts340 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts341 : List Cut :=
  [⟨311, 0x1, 0x10f50c80b602a0f210805505c0fa12e03510106f02212110f0e711312e02110e05b10111402102810e0aa1270eb, 0xb503206400f06c0be05812b0e50360c408013308e10b0aa0df01500d04a07d12e1200fe09d079128071042001, 0x3309609e07e00b02b0790710a60cd11112d08c1040970120ac04611d1170f505310d1090070fb07010403a, 0x780f40fb00a0ce00a0ba0fe0da0060ee06a0ea0940580ce09c02f0700081040e00020c012d0440ac06c0fe031⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked341 : Irreducible (OMA.S_oeis_a002893.g 341) :=
  irreducible_by_cuts 341 337 cuts341 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts342 : List Cut :=
  [⟨307, 0x1, 0x112d0110cd0b112708008f0da02c0390cd1161160d002b0ba05b0510da0150d30d70ae08408112b05a11301612b0da0200ee1210a4, 0x6012202204e10c0b804311f0b00a105c0910af11307208803d02401d08d11112803006008800b07001a09402a0b6072013006001, 0xf304e0ec0e711f09f0250d00fc0fa03e08706c0d30d703e12a07409000f04f0700360210951260be05f12312005b07500e0e3, 0x650880a612502f1140af04e00f0220c011f0500bd0f307d00906101204a06c07904c0010b505e0290f501a0bb11f0ae12d0be0c0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked342 : Irreducible (OMA.S_oeis_a002893.g 342) :=
  irreducible_by_cuts 342 337 cuts342 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts344 : List Cut :=
  [⟨311, 0x107e1180c2, 0x10ba0421170630eb0680df0aa11e0de00908b05612601711b0430860200f70d604c0d507c0c906d0b70ed07a09d, 0xea0cb0b40250e00a312c05a0d805d11005307a02304f09305b0af0260ea0e204f09001005c0e903c00907d001, 0x8e04a0f601d06b04f0d012907103903d06a04a07e1010a80940180250050c70b30a00e61110520df02107f, 0x80aa0120c20ab0b712102306d05f02401812905411202f0241240920900f802f10901002f0c107901310b065⟩,
   ⟨313, 0x1, 0x102c11611d0ce1320ca11c0c309c10e05105004a00b1061370520a501002d11103207912b06e1150920ba09a0cf00f, 0x1290d30be0860fb03f1110150ef0a20ac11401000b0a30f30930bf0a600500800f04a0250db0f70b801e05d10d001, 0x1160ed1240ce04b0af0840c412403e0d800104702d06512a0f408503c0e311205a0930b80300b905b0d80f20f1, 0xbc12f0770f30a10dd0ec0940d607b13612d1170690450df09b02a01702e0670450250f312d0f509404d05107d064⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked344 : Irreducible (OMA.S_oeis_a002893.g 344) :=
  irreducible_by_cuts 344 337 cuts344 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts345 : List Cut :=
  [⟨281, 0x1, 0x102b04b01d02d0050b70dc0db0890fb0d20330f204b0640110b503f08401c07c0970af0a502306d0630280040710a50df0ce0fc05a0fe05f0f407c04004c0c004a07f01d0a00ac0d30c100a0b10b909506202f0e50440e911002e0a009106f0ef, 0xda0940f90fe00b0d607b0d805d07c0cd00e0fc08c0cf0d30fd05d0a901703509710f01a0f90f70790c70990f404d04d0f70590ff03d06b00e09d0550270740391051120e61160f30231110de10b0a80480320030760250bd0d80ff0580ee001, 0x7e0f80400a90971150540de0c40e707e0b102d0280540860a602600507706801d08a0c702100b0ba0ba0560460f00b21030060a407b08302f0c21180bd07e06c01c0110f01000940410100fd0ea11606710d0a00ce0900ae0460210e90e5, 0x400420240c00fd0f108e0bd0f507005c01700609b0e60e607d0750e805a09809b02a0e50ae0ad1060261180080630fa01110d0640c60aa1070fb0f80870d60e70980010cb0d600a02c0060ed07903a0a403b10201c0db10301a0610290da10c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked345 : Irreducible (OMA.S_oeis_a002893.g 345) :=
  irreducible_by_cuts 345 337 cuts345 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts346 : List Cut :=
  [⟨331, 0x1, 0x10771190150a50ae09a0d80940311340bf0700f2030148, 0x1150ca0bc0851170810d912914308603e1201350d4001, 0x8a0b20ee0d700e0ae1420c612c00d1190cd0f4126, 0x5300f1001451480ea07603810702308b11c00f03711c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked346 : Irreducible (OMA.S_oeis_a002893.g 346) :=
  irreducible_by_cuts 346 337 cuts346 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts348 : List Cut :=
  [⟨337, 0x1, 0x10f21210f503c14905300506e1130f405b, 0x408d0e714a0730fa0350a013705f001, 0x10911a05e01f11d1020471310780a7, 0x280150970ee0e40c010e13500d14f130⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked348 : Irreducible (OMA.S_oeis_a002893.g 348) :=
  irreducible_by_cuts 348 347 cuts348 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts350 : List Cut :=
  [⟨337, 0x1, 0x100106c07a03909e13210e0de13209712202206a, 0x6908a08607609005102d08f04605d0e6150001, 0x8a0d60fc0bc05814f10309001803202d134, 0x11f14902009d0c70280de01800504014c0de038⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked350 : Irreducible (OMA.S_oeis_a002893.g 350) :=
  irreducible_by_cuts 350 349 cuts350 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts351 : List Cut :=
  [⟨239, 0x1, 0x10e80180da0be0d70bd05206a0ec0a10610aa0dd0c100f05a0a60b504a0c00a909f00801306a00402a02009704b01f04d04801601b09b0c806907605005403605c0e40570eb0110830c805803d0600b00d102a07b09d0d60e000300b03500f06600b0290ea0a70a70830160720090950e203a0e500c02605702c0eb0bd07e0170d60310770df08e09404b06105707a07301006b0dd06605b05e0e901a06b0ae0b20180b90090330aa, 0x1303b0440b80d503c05b07b09e00404d05402f09e0800c40170d10c906706b0e101f00f0610bd0090c002d01f0cc02307003509100004909b04e0ce0760bd0380de0690350c00660630ad0790250d503403f0910d10a802a0b40660040e50ea0010070c602e08d04b0eb0150e201a0690a00b000801d0220740dc07505600805e0af0d60cd01d0bb0a509d0d00730150b30c905803f0350bb00800b07802c0c601f01c019007001, 0xa50a60d305804d02f01d02400105b00c0a90ba0990230010a204304202b0df0b90ad0a50b306a09b0dc0ac01903e02808e0670e30da0320ac0300e60bd0410480870130450eb0820010eb0920c70ce01405600b0450b20a401105c0d50e30ab0430e609000603c07809f0d80010bb0cc07303006007c0d20e607b0840c20d60080840630cd01a00d0b200e00b0e800708e08602a0850ea0dd0c70ac02005e03102f02003f0cd, 0x5605e02902804b0a50200d506e03105b0690dc0d90530060e704b0ec0bd0310d303d07c0510dd0b400501b0dd0a10be0c408505b08906b0a00d20290b00380a40d60890450d00210da0130520960800750b90d90a70100a70b201f0df07c0c60640b00210310000910da0a204b0360270ec0d40c706d0ee0960af04802c01602008f0150a70b709a05b0950a30a20e405306e0950090b20630bc07508007f0d90780bc014075054⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked351 : Irreducible (OMA.S_oeis_a002893.g 351) :=
  irreducible_by_cuts 351 349 cuts351 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts352 : List Cut :=
  [⟨269, 0x1, 0x103b0170cf05701207d1090c104a0d60c10030d70600740c01090710890030430331050760ec0b50dd0a810a03205500e01e05f0180f80720200e90cc0b30431040440b60c90e70c50f40460f80280140de00604e04f1050d10300e90bd0ad0ae04a0be04801705f02003809000e0930870ec07d00e0a605c07d0c50d4, 0xb40e00120cb03909a0430790a60110ef0f104410310b1060c60da09b03d0f70e00b81020cc07907e07a09605807200d0f601403d02a04d01e0420ce06b02309304603904307a05d00c08e0940c401707e0070320030510b20860990b804f0f20f50490680e00950d305400e0be0360d204505a05e0870df0e60d2001, 0x790d408b05308e0f70e70b10230b706905c00906f0ce0cc0820f80bf01908d05e0480a502f0590210ae0fc0bd0a606802e0380f708a0f20be00909105f06105d0fd0ae02d0810080fc0d310c08507d0d50ef02909f0430520171000c101c0570210890e403104c06f0ff0d808409e01e0d70bc00c0e20fe089109, 0x7f0130820c31020f405c0cc0020950bc0540610800830bd0700fd0fc0bf0f80b507c0090f309b0f809e0fd05c05f0bd0f70fd07006c00304a0610ab10508200a03a0f50bf0bd01008c0780db0af07d10c0be0540cb05f0150160030920950930171040900f60f506e0fd0180420020530220d80340560810490cf067⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked352 : Irreducible (OMA.S_oeis_a002893.g 352) :=
  irreducible_by_cuts 352 349 cuts352 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts354 : List Cut :=
  [⟨349, 0x1, 0x10320fb0ff0050fc, 0x13900809b12b001, 0xfa113052148, 0xb70690e60d1024⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked354 : Irreducible (OMA.S_oeis_a002893.g 354) :=
  irreducible_by_cuts 354 353 cuts354 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts355 : List Cut :=
  [⟨349, 0x1, 0x104812f14202d15b0e2, 0xd001c0d8158115001, 0xaa0b90b202c069, 0x740b10f812907912f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked355 : Irreducible (OMA.S_oeis_a002893.g 355) :=
  irreducible_by_cuts 355 353 cuts355 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts356 : List Cut :=
  [⟨307, 0x1, 0x10c510400d09210d05b08803204c0c807d01c1130ce0740930490af0e20030c007a0ef06a1310010e10090750e106f0ed0c50b30de04a0501030ae0a006a1000c30870ea0e309b043092, 0x1b03806e0de0d40d609302e0071301190f30c406b05c05a0a60a60fc0f002c0550270730891111140fb1021281050680740aa0d60b603c0830bf09005507608c11a05302c0ae06e001, 0x4a11e07107410901e0510430be0480bc1270f104301111b03310304b12f0d80fb0440470b400c1220b40180310570820a905a02b03201301106b1070a81160580580110750d70cc, 0x8811a0c411c05100a0d10e500f10e0f208a0100ac02b09d0c20ba07013110e01700710e0cd0010781180350ab0f103d1260670970c400104c0dd10c0be01b1280b50310d20010f6110⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked356 : Irreducible (OMA.S_oeis_a002893.g 356) :=
  irreducible_by_cuts 356 353 cuts356 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts357 : List Cut :=
  [⟨311, 0x105a0f5, 0x106305807d0cb06900007912d0f106c06407506e0dd0cd0950ee0240f50490cc0500eb06d01608b09405310d00c11207e0fe0620e703604b0bf0c207707111d03e097, 0x340bd08d11411a0310c203011409d05d02f11e0fb04a0fd09a0c107c09d0190ac04a12a11b1171040fa03f0731080c50970aa08508201d01f06f0650d70480d4001, 0x4e0ae06310707f0520790d608d01f09b0e00d70b60e802912c0ae05b0fd0761150a90bc04a07b06d0a40bc0300f403e07311c0070640cd0bf00f13609d0ee036, 0x1251070e30e70ad0ce11c04512411a12e07a08908406805512f0530800d105605009510c0db01b0500450af03301a07800605e1290430490550421220b407601b101⟩,
   ⟨349, 0x1, 0x10800a70f911a0880f107f132, 0x1c04c0430151070a30dd001, 0x7201d0c10b80c1026087, 0xae1501460620d910409e0e4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked357 : Irreducible (OMA.S_oeis_a002893.g 357) :=
  irreducible_by_cuts 357 353 cuts357 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts360 : List Cut :=
  [⟨349, 0x1, 0x10f200203c08e0081060020dc10d119067, 0x13200e0cb05909b11805110711706b001, 0xef0720fe0cb0310c30a113e0b414e, 0xf206c0a812e0c101f0e803810d0690a2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked360 : Irreducible (OMA.S_oeis_a002893.g 360) :=
  irreducible_by_cuts 360 359 cuts360 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts364 : List Cut :=
  [⟨311, 0x1, 0x10140820040a61120810f412b0070c710912e1131220c30171050110950be08701e03a10513507805b0ab10a02406b00a11911110503f0721091060d50e003108c11a0f20391160a50fa04c0ee07e05b, 0x2611b0330320ce07c02f0e40b71170eb11c0cc02f0730400e70640e808e1130de12a0e20c209809c1200cf08205f0c502111503f1221240480751050b402508f08703108407f0e803913210e123001, 0x5d0500c410b05d0b00fd06a0d50bd0eb13407309401e0450f209406801c06a10c12f0b20ab03304d00310c0dc01206c01411605a0700f70840c90d00d410c0840f90070e30c105507c03c0bd11e, 0xdb13507e09305c11b0aa09206e05105f13010809d0c61080c00080940400170230ac0710be02c0850bf1150400c806513508a02907309106c0520fa0131000060b504d08b05a0d10f70db11d0370d2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked364 : Irreducible (OMA.S_oeis_a002893.g 364) :=
  irreducible_by_cuts 364 359 cuts364 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts365 : List Cut :=
  [⟨353, 0x1, 0x112000e04a0ba1310230fe1030d90ca0680b0, 0xf0e015c0e511804108f0970d7148041001, 0x1220d40c80980c900b11506f011133145, 0x11d13809c05209d00f0730bc0a50d310c01a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked365 : Irreducible (OMA.S_oeis_a002893.g 365) :=
  irreducible_by_cuts 365 359 cuts365 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts366 : List Cut :=
  [⟨347, 0x1045095, 0x11320730b709c06711406c14511d1370af06800810f10913d0ac, 0xe70ac10114106b0aa0570ef0460bf09e1400b113e0b2029001, 0x1330850160a615a04014b13a12d0d80c311f10d0ac090068, 0xfa0cd0ce0dd10313d0bc0430d71390c015305a11712f0e70c0⟩,
   ⟨307, 0x1, 0x10d007912200409204b08a01d07a0e70f10fa1130c604b0800c00de0e60d301e06e0b910c05312507a12e01f05107d10f0ba03a12504a0cd0af0c308706207300d0400100db0fb0d211401c05303e10f08d1010f302210302d, 0x1512611a01a03c01d0ff0910e20440260e70ce0ba0f70d60450760e20e50120c704205903501a0a20300140810ee1200c60820030b80580e00d90bf04d1290390640920d609311705b0ae0a005105103f0ac0b80a3063001, 0xb912e04a01f0050820160961011260831120930150b008d0f403210707305c1100e803d09a04601111a00f0740160a905a0e30941310bd01a0c40ba0d208e00408002a11d0af1191210ed1110f906b0e80b308706b0f7, 0xd10b802a01b12509d0f504b0d206110912b0410da07c03802a11a0c304e1040230270a808f03d01b0240a200d0e003909001c0c00be0330180580790950c30af0d00c712608c0a30ff11b01012b12400d10210905909112d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked366 : Irreducible (OMA.S_oeis_a002893.g 366) :=
  irreducible_by_cuts 366 359 cuts366 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts368 : List Cut :=
  [⟨359, 0x1, 0x10a20ed0210d70381300dd12509b, 0xae13113c06504002609f0c5001, 0x600430e50dd14a0bc0a2102, 0x15010911e0571490ef074053071⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked368 : Irreducible (OMA.S_oeis_a002893.g 368) :=
  irreducible_by_cuts 368 367 cuts368 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts369 : List Cut :=
  [⟨359, 0x1, 0x10c812f05213e0e006908e09103f0e6, 0xbc03b14408a0a308c05b0cf09f001, 0xe80ca0fb02b06413b0b904d017, 0xab0b106506c0f60e51140d513713a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked369 : Irreducible (OMA.S_oeis_a002893.g 369) :=
  irreducible_by_cuts 369 367 cuts369 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts370 : List Cut :=
  [⟨307, 0x1, 0x11070f610b0790730ba0ca07c10312f04a0770680f40d301d0160a50b90f40e60410f70c811e0d703e0e509703608408801b0fa06702311903f0ce01812801909701c0eb0610b80ce11607f06910009d0721120e00ef0fa00c10100f04d103, 0x7e0c80970490350c911f0c102c11210812709005b1000670d503a0280fc02f0920f801512011309a00201b0f90ce1190d903702a0c005501709f0a303e11602d0f801c0260430e710904810001f09c0930130fe09002800201b09b02c001, 0x9601a07603f1230a01000d109b0db0320f701b07a00812911000a0bf03501a0c909302c08d01102d0930a303908b06d08308311c0bf06c07d04609608d0440e306d0ae0fe1150ec10803d0ce12d12300e0b510f0230a50670a30fa061, 0x12011410b1200520060f203507f03a01701f0ef0fc11707a0db0f40370680130970bd0b910e0ca00e0980c80f509c04a0590ef0fa0780551011110bd0c203d08e0ea06306a0fa0050f906e0c10c00290500900b807c01c0ac06a087109131⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked370 : Irreducible (OMA.S_oeis_a002893.g 370) :=
  irreducible_by_cuts 370 367 cuts370 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts371 : List Cut :=
  [⟨347, 0x1, 0x106f03913512f1370b40bf0c208301b05205f04f14a08f09102002d0ff0491011340b60d7, 0xa711715a0f01440a50c501206404704707f07b0c011910010e06b14d0f80600770ec001, 0xea1390b00bb08e0961230fe08e00a07e14906412a0520e810e0190fd05c10201d037, 0xb100e0f815908b0160960bf0ad0d01060790d00d414d11604a0a90b90a60421271530b0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked371 : Irreducible (OMA.S_oeis_a002893.g 371) :=
  irreducible_by_cuts 371 367 cuts371 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts372 : List Cut :=
  [⟨359, 0x1, 0x11520f513c10f16304305f0ce13e02c03901f00b, 0x11900512709d1661240b207207405b0c4015001, 0x1560a516607a10405f0ab1510bb0d913c078, 0x15f1120060a20c213207e0c814a0b61350ed139⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked372 : Irreducible (OMA.S_oeis_a002893.g 372) :=
  irreducible_by_cuts 372 367 cuts372 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts374 : List Cut :=
  [⟨353, 0x1, 0x10b00cb15410e08a01d14c15d01d10a05509c0e30070810fd04214509c0d00d6, 0xe207c03705615c1500090330320d80eb0400bd04712115310f07703e0b1001, 0xf90301240ef0fd06c1360c10e21140710030120bd08313d0140f9047122, 0xe407a1580990350e50ef11f12100007b0cc0a70c30a310905a09607f0d00fd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked374 : Irreducible (OMA.S_oeis_a002893.g 374) :=
  irreducible_by_cuts 374 373 cuts374 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts375 : List Cut :=
  [⟨251, 0x1, 0x108204c08308f0900220c20070b10870d006f01b0c30f90ab0180210990c70070310180010850180d70ba05409104c0c701e03d06a07903401a06200b0c400c02d0cb0690c40750e10d10b707307406b0530e40c30150f20d70d30c603f0f202a05f0040100a60e603f0960cd0490e20560b60a301302f03d0f304c06003700702305e0a604608a06e05d06c07105104c0450dd0290e30020d10b80680150ec0a10c60c008a08b0600f10060660100280d50340080430ce0ad05e, 0x690250dd02100700c02d04d0590480410b10e40c80db0b00520b603c0c80ec0700660500770a10660560f301d00009d0330b001c02709d00f04108806a0a000f00200704c0bb0b10040570ac0300be0660e005b0620800710a20cb0b90680a70d10c400c07a0a50c407d04703709808f0020b40c80740b20180770fa04f0280f302d0570930df02e0c605708f0e703f0b403204702c08f0d20ad07c0560f709607e0a909c0e40db0e80730eb09c00c06b09d030036007079001, 0x8f0440c20e601307005e0c403602d07105f06e07a0f30720290dc0be0e00610ed0c60e408a0320410c50ec0610e808d0c703e01d0480cd0740f303301008603e0d60a60e00aa0bd0be0210ea02801704c06b02d0150a90ca08c07401a04e03b0740120f20b90bb0e90010330880a300100a07d04309d0c406b0390c40710380390ed05905403f0b00d10e204f0650200a608b0460410bb0ab0c30ed01007100e0280690c60a000503e0310b00560200a406407406f062008, 0xc50930390950f40420970960cf0c405806007708100d00b08b0bb0bf0ea04708f06b0e60860f50630e20580930d204004f04c07c0850610740b70630b401207804e0b10250bd00408a0f20440370f40330880090f909905f03305002b0260160eb01d0f60d40ef0d90b40960360a509504c06a01d0110cc0e70290f40cf0ae0e200903b0950f706d0640d607107a01b05c04a0ab08a0740850c20180f50290f90cd0420b208905709603e0e304a0d10180610130d308205e079⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked375 : Irreducible (OMA.S_oeis_a002893.g 375) :=
  irreducible_by_cuts 375 373 cuts375 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts376 : List Cut :=
  [⟨281, 0x1, 0x10420920090e107607c0e305503910c0b10e511705f0f70080c40140740f506a10207e0560e102406605a11709f01208f0ba0d110707303d0b106a0080b00f305804b0fc03a1080ca0540760a108509d03103006607b01808809310f1180a90cd09306a0070c210a0a90290471050b50180ae01107e02102504f0780e80530ad07c0f20ae06c0b50f008d06a0ec056, 0xe30b70540e90350aa06606205a0540490ca0a008a07b0ae07804507b0460cd0b611800c0720090ce0be0fb03c10404a0ed09d04407c05f10e01e0d90ea06302311210404006c05e0e807b01f0fb0151160ab0901130c409210708805b0170de05301805800f0e10f90071000b306f0350000df0d303203901b0c702311204e0d309f10705104807a1140d7001, 0xc009b08c0f301506b1170e40120d50ad0a010304b02509a0e00c20110a20ae0190a50310d00e10eb03a0830080d90e50910980d10b10e30bc04a00a05e0c60c107104d0ab0cd0390d004f09c0460170100b20b70d205605907309309506a0df09909c0a204709e0c00b50a705802810608c0941120130660b60c80e20e009a10e05600c0a40bb0fa0430c70f0, 0x780450420d109c03e0aa10d03a07a00f0420f510008102b10f0100be0430f01080cb0ae0b90cd1060300fe0e90a808e01a09e0320b20cc0a508301f0d20480950ff07004b02611100510d0e50b90820990f20850630d403b0a30f002f0981100f00410c70411090770cb0170e80f40c209f09c0770f20c00010e608109a0550990b504706109a0150b60710580bd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked376 : Irreducible (OMA.S_oeis_a002893.g 376) :=
  irreducible_by_cuts 376 373 cuts376 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts377 : List Cut :=
  [⟨353, 0x1, 0x105d1120dc16000d10302b11815213914602c0910731070010b701f07408f0ec0e4151153, 0xc13f0a30a904315d0ba0dc09908201c0e809808c0b013d11a0a113e04302a100104001, 0x60930aa11110c10705e0fa11f0ee06e1181161270ce12a03a1130a10050780df047, 0x1d0a108f0aa1480fa10107a08608e00313114106300202200f0a804a00b160083063108⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked377 : Irreducible (OMA.S_oeis_a002893.g 377) :=
  irreducible_by_cuts 377 373 cuts377 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts378 : List Cut :=
  [⟨347, 0x1, 0x10bb1081060aa01812f02d02c11c00a0b80a012714411d0140c30ba12e10700606a02e04114a0500690bd0420de109, 0x1040600a80400be04b0cc02202c03d12a0b414b0e107409309011e03804a0ee0c70ae08006710006c11d0050a0001, 0x1230111040570541010e410812612d0c70b70c000c0220da05a0ec01202805b0e00c003304405f01b05b10b001, 0x1911700214108103700513b0dc1451520780ce0b106f12013a10508013c1330190bf00003901a15904d0940f5159⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked378 : Irreducible (OMA.S_oeis_a002893.g 378) :=
  irreducible_by_cuts 378 373 cuts378 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts380 : List Cut :=
  [⟨373, 0x1, 0x10620230ff14d15f08f04b, 0xef0090c80970f4113001, 0x470ce02f0a101505d, 0xb603e13b0e900f09107e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked380 : Irreducible (OMA.S_oeis_a002893.g 380) :=
  irreducible_by_cuts 380 379 cuts380 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts381 : List Cut :=
  [⟨373, 0x1, 0x10800e40380d51020321440bc, 0x16d1470ad0fd15f0750f5001, 0x1706708d1470a215f0f3, 0x20bc06600e0920c711c16e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked381 : Irreducible (OMA.S_oeis_a002893.g 381) :=
  irreducible_by_cuts 381 379 cuts381 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts382 : List Cut :=
  [⟨353, 0x1, 0x110e10703900105a15209d0f405e09e12b0981110391230100360d310907e0940e511815c0730dd1110370da, 0x14e0a70030b00300ea00e0fd0610710a002504802f05609d1510f809909b1440400750c5040151110053001, 0x4f14405c06205b07800f06007105201710703608811611c0311090f407f0c70a50e714b0e10ee05310f, 0x8c0930aa0fd00001d04d01f07c0df02605e12c0b90b300b08111f08c10009e06206b1130bc0f00ab08d021⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked382 : Irreducible (OMA.S_oeis_a002893.g 382) :=
  irreducible_by_cuts 382 379 cuts382 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts384 : List Cut :=
  [⟨379, 0x1, 0x10320dd0690ea0fc, 0x8c053005149001, 0x230711790df, 0xca13c0de09510f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked384 : Irreducible (OMA.S_oeis_a002893.g 384) :=
  irreducible_by_cuts 384 383 cuts384 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts385 : List Cut :=
  [⟨367, 0x1, 0x111910409e11415e02506403d16609e0880ae0750dd1690310f1025, 0xd913d1500b309902b08716615802b1660810491521340a3056001, 0x3d08e0e109d00301211015105301305313712112713b167049, 0xfc0f709411715b11c0790d212d01e08415a15e01e14707710508b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked385 : Irreducible (OMA.S_oeis_a002893.g 385) :=
  irreducible_by_cuts 385 383 cuts385 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts387 : List Cut :=
  [⟨331, 0x1, 0x113a0f10720690910d20b811d1030511221060340d510a0940601320a810d0ba0d309f05a12e0640df0750ad00909207409a0e501207b0320b40cf06303b1360b713c03d09d09a08e0fe0ab1371420b70210e90b6, 0x8b0820e810e0600d50ca0c20dc0251280c504c0b10bf10a03101511904304c0cd1270540960f704601c09f0390240720f206e0ec0600520b30781010250ce01701a10913f0530ce0c90b80550aa0f6030011001, 0x6f08405d1220e103d0bc02e00d1160710211070d10ed11c12d10904113e10809d09f0cb0020530e012e0421360791330521130121330de14505e0f70d104e00807410a06805001513e06612f0990ff009084, 0x760560d607a07a0b312a09a0f911a0d105c0cd0ac00700605c11213a0d002a0240250d102306814210213d04503314a00910912210514105e0f20f202d01802913e14500102a1140bd13a0e109614605112904a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked387 : Irreducible (OMA.S_oeis_a002893.g 387) :=
  irreducible_by_cuts 387 383 cuts387 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts388 : List Cut :=
  [⟨379, 0x101706f, 0x108b12b0bb07b13f029153, 0x13300313b1200480f0001, 0xe00e902315309016a, 0xee0180750e41090a20af⟩,
   ⟨347, 0x1, 0x10ef0b206a05402d0290ee0d505711702e05a0aa12510300511804402e01d1271021290e20011350730141520ac0801560590060290f611d0180ea005106, 0x351430bc00d01c12f0c50260950a30e11140700aa00e14705306c0e10f91480df12c0b909400c05a12b1350950a80b90f509610707d00f04102306c001, 0xa81030601320d509d1070ed06d0220db0f60c314b0b70020a00ed0bb0930b80bd05512a0690870160bf06c0661350950a103d0ee14b0d70db13b079, 0x4c08b0df0f113f1180350451100b311e13c0ba09205c0680b003f0cf03313203600d04608402713e11d0360d009914908306d10b08a0e7026009114069⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked388 : Irreducible (OMA.S_oeis_a002893.g 388) :=
  irreducible_by_cuts 388 383 cuts388 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts390 : List Cut :=
  [⟨383, 0x1, 0x106215c17315503e052170, 0xd115207810c04011d001, 0x901270aa0b714406f, 0x10513f0440480e40f80a6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked390 : Irreducible (OMA.S_oeis_a002893.g 390) :=
  irreducible_by_cuts 390 389 cuts390 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts391 : List Cut :=
  [⟨349, 0x1, 0x102610e09e11d0c50450eb10b11110810b01f04b0c11190920fd08f08807f0a314802d08c11206715212c13c00c1470780030ee0a80f31030cb0f70940ac076, 0xd30e00460d212512606905212f0ba0731590ae08a06c00901015a0560c206611e11704c0950790740ba03f15315112b07f10f14a0c010e0ea02907f137001, 0xe41240990a60f802113806410f08f08010101608e0f60cf09b0361130030050ba0a00b010c1190d40080741010ef0fd10406912813d0ea0920d102112d, 0x1e0491471030550550101041050a315501f0020b20dc0b50190611420e20570cb1480da1180180eb0f711d02404c00507200e0980cb01d13105609901f01a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked391 : Irreducible (OMA.S_oeis_a002893.g 391) :=
  irreducible_by_cuts 391 389 cuts391 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts392 : List Cut :=
  [⟨347, 0x1148, 0x10fc10c0c914402304a1470d30150bd01d0b50b707507e05810301510801013203f0c001d0950f10e50230e41010fd0e90a608f0a211c0f70fc0760241250560cf0f9, 0x12a00c06803514a05908f0de0cc1580ff0f90df0300d10cc07606f02e1460be03002e0860e208c01209007811110f07100a14614b0f70d200e0e30180ad05205f001, 0xe11271120f914809c0ef08f09a0160ff0390940e013b09c1381400260c91360a512209a06e13a12a0a409910f0dc0c407e06b15500204806815201f0770e80b1, 0x1491580c209d0a01390310ea03806b1320300a112c0cb13e1200d60a414901c04e0d606713c01c10212004c0210a50e913815709e1130f60980470ec15911307200c⟩,
   ⟨379, 0x1, 0x115207809c0bf0a012b08803215203f16d176052, 0xa812a0db0f102a0310d90071400b402d029001, 0x3f1430250930f30c513f04206c1120dd0b9, 0x1730f508006a0430b90190200530a40d9058118⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked392 : Irreducible (OMA.S_oeis_a002893.g 392) :=
  irreducible_by_cuts 392 389 cuts392 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts394 : List Cut :=
  [⟨373, 0x1, 0x108808f04505815808001f0bb0cc03305d15a1490ba0950b51101730680c910b, 0x1120530a603d09701503210602d08f1010350220681371300e205b04c0ed001, 0x5a14a08116a0e715e0fe06d00c0ed00512e03d0050b812309b02409a017, 0xde0c300e15b09310e1560ab15709308a0880d808610a12202302a0d80ad0a5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked394 : Irreducible (OMA.S_oeis_a002893.g 394) :=
  irreducible_by_cuts 394 389 cuts394 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts395 : List Cut :=
  [⟨373, 0x112b07b, 0x11281170690c907716c03c03800a0d103d17214415503d01915807f0c60e2, 0x6b01a14710210e07c0580eb0ba0190a307f1230dd1060920b203704d001, 0x3b0be0250530e211b08003107b03c1391510360790b3162076125050, 0x2a1170bb01a13a16400102f09306f16202606002909e0d005a02011b00d⟩,
   ⟨359, 0x1, 0x104f09903116105609a0e314215e0fe01f06806e0a614a15e10401601f01e03a0170920e60d803408301d14209008a15801e05f0b6134, 0xf601c0790030960e80d001b08f0cb0c711214603d0f61270af06207f0e10a20181330d206d06c0bc02614613c12308e12b158118001, 0x2213101213e0a00121140e909f1440960af0070da0260100fa0580860540d40f914c0750630fa1300bf16607e15b12e16401a127, 0x1804413606d0f90f80d709312012016312811400d06d1050420210f90920dd0d10430d10190f509d0660f10fc0f603707d0ba0f509b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked395 : Irreducible (OMA.S_oeis_a002893.g 395) :=
  irreducible_by_cuts 395 389 cuts395 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts396 : List Cut :=
  [⟨367, 0x1, 0x10d613e15d16e1150e114c16305d0130c103b0910cb0020bc0e810013c0c61640951090aa14c147026151112, 0xf30ad0750d900f06a0060d71630b01090c80e309712814904013712a14d05715c06d125150164151099001, 0xe803015b12810c08f0b715d0410f708b0940690e50f300b0b006709e10c0cb1120f202216416e0fb139, 0x5414c0580e907b1670780c907814e0000d310f07a1120ca0e70d815108701f11202115a08711f0ea0ab08b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked396 : Irreducible (OMA.S_oeis_a002893.g 396) :=
  irreducible_by_cuts 396 389 cuts396 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts398 : List Cut :=
  [⟨383, 0x1, 0x104311210e04f06c14e12d10b16607714d04e1070510de, 0xfd0970fc0910df02c0ee04717d17e13915000213c001, 0x10d1740950550d20400cf05811c06a1390a400a168, 0x2d01e17305404f03611b0d10b405f13907d121110053⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked398 : Irreducible (OMA.S_oeis_a002893.g 398) :=
  irreducible_by_cuts 398 397 cuts398 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts399 : List Cut :=
  [⟨383, 0x1, 0x10810e11770b70db08702212e1621250fe0631210cd0940be, 0x4714016b0c809708413509805f0d41680a20fb14a0fe001, 0x1504b09b04b0c811d07e0a1052109119014029004046, 0xb915f0ae01617a17907e0261400660150c304712215c112⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked399 : Irreducible (OMA.S_oeis_a002893.g 399) :=
  irreducible_by_cuts 399 397 cuts399 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts400 : List Cut :=
  [⟨379, 0x1, 0x107c03a0f510615d03c06800a0af03000b0110e90ec11500e0f50620f81450ad, 0x751480a00b000e0460e11660fa0fc0db14b06615808c0b20a60f109e0ff001, 0x11309913d11f1111260fb00b0870361290b30f80d415b0661780c401b0a1, 0xe09a0680b115b0f90f81760e80f60360550ae16215e0430b40940c70240a3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked400 : Irreducible (OMA.S_oeis_a002893.g 400) :=
  irreducible_by_cuts 400 397 cuts400 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts402 : List Cut :=
  [⟨397, 0x1, 0x10320cb00f0a20fc, 0x5c05d13815b001, 0x18013e08a15d, 0xe010b0fa14d0b7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked402 : Irreducible (OMA.S_oeis_a002893.g 402) :=
  irreducible_by_cuts 402 401 cuts402 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts403 : List Cut :=
  [⟨397, 0x1, 0x104809f03c10b152082, 0x11f0ba08b105145001, 0xd911910d1550bd, 0xd30a60f3069082111⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked403 : Irreducible (OMA.S_oeis_a002893.g 403) :=
  irreducible_by_cuts 403 401 cuts403 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts404 : List Cut :=
  [⟨383, 0x1, 0x107414a12209f15c03403706f17c0c30530f406200e06b05012a09c008081078, 0x10a0630c111a10106c0eb06a0ae1460b202c09f11b0b40da0d210906810b001, 0x13509715a1711100b800313c12501b1461771180a106c16c106009118094, 0x1904800b15402a0ef12c0d414111403a10402b13c0610931750da02b13809a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked404 : Irreducible (OMA.S_oeis_a002893.g 404) :=
  irreducible_by_cuts 404 401 cuts404 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts405 : List Cut :=
  [⟨359, 0x1, 0x111b0ad0db0e706d13613a14715f0fd0a70a11411470051160ef0cc10214d03414b0830a414112712602304e0f106413416014f0cc10b1420f30970520c812c1580420530a1, 0x7805f0a115f03c1460030601011621010e51490ad0c60e912505706104d0230750aa0f008712005503514a0a50250210b70150f214803c1090811500340d41490da04c001, 0x5b07312d04004d14b0c10b01030fd02007c01214c0bb0ed1040d609202b0ed13a14a0250460a60550d40da15014b01406102c03004600a1140a809c02808207a12c110, 0x8a10101c02300c1440570c00611030bc0d70fb12103b1550f205b0d90f40561490610d80490eb0440550511520cd00b0890360520a214809706811211102313a0d9108031⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked405 : Irreducible (OMA.S_oeis_a002893.g 405) :=
  irreducible_by_cuts 405 401 cuts405 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts406 : List Cut :=
  [⟨383, 0x1, 0x112412013a11a08204d0931220f401f03c0e60bd07201e03505414010a13100f0ae016, 0x7907505c17d02113e0f502c13102613b0820a20af11105a08b07f0eb14e14d05b001, 0x2405d00406312210217d01c08b08117a0b416f0461680e405e08f091077163056, 0x7e04111516d12217b0b815210112405b05e0de0070810b305916108610a079089156⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked406 : Irreducible (OMA.S_oeis_a002893.g 406) :=
  irreducible_by_cuts 406 401 cuts406 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts407 : List Cut :=
  [⟨311, 0x1, 0x10530da0bb0a20030f103b0a70bd08100c0170b00971150560b109b1280cf03f0340b504212a01907006f12d1121241160d70e50e905b0370ed1071190890c50f506001e0b800f10300507312b11605e00e0d906008511e06b09507f07e1240a90d301f0540330900a90e609202e06d0440c70ca0a90b40d00390920ec0200ae02c0df0840c912c07a0aa0ff097053132, 0xfb0f20a10311071030050530df04d0870240de0101150ef11107400a05306f0ad0d302f04c0ba0e101e06301c0a312b04e09f0760b011d0ba0a101207f0af0b30590520ef1350f20960040b902e0cd0240350f30750210bc00811a10b09012805a01800410c06204607106801e0531061200250ac00611d0aa0e30a112b10503e0e300507811b07907304308c0e4001, 0x6102409d1061150c60dd0920720370f307811f11a11e0ec05c0fa05a11f1310ff08a05800401c0811280bc12b0cd0f00ec10500208a0c704e0390df0820170ec07f10608812e0490d70210570620ce07e0530180140a800305b0030c206305d0dc0e11270631011270bb0ad0c811103508509612801b1140ea0e00b001f10802c05508f04d07b09610902a0260b5, 0xb90fc10a1340e00290e002d0d50b212f0920790de0a013310312b0e60ee05008c0d40cd11c00c0c507f0980851050cc09906c11604b02e04b0950090b90e00a303e0a401d0220fb1141050bc0be08601f0e60bd01102f11b0680730f40ee0db07f08a12e0400fd04d12e0920c60c00bd0d20e00fb0ce08807a0930bc0930b70f309003111b1081110e30f812b02a116⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked407 : Irreducible (OMA.S_oeis_a002893.g 407) :=
  irreducible_by_cuts 407 401 cuts407 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts408 : List Cut :=
  [⟨379, 0x10b910a05f, 0x116802b0340a80d712e17100e12c02404717300f0010840b10d80d30290410a100515106f020139, 0x1160bc0f211212413915f0cc0bb0fa1620680d20cc12a0bb08910f07605c07d04d0f613e013001, 0xc208700215d0af13a11c1290e40220e40c60811190f20d51540f715f15a0be0460a6102177, 0xde0b90f40a406812f0d316c1480c806206d03506016f06e02c1340e10ae0ac05f16d1540b802e⟩,
   ⟨389, 0x1, 0x114d0070f50691220e40d00c70230850b71631690830d10ec1840df104, 0x15e02116c0c20700e410c0a71531060b202f1761450c313b011038001, 0x12d0410511420840ac0880431111160a916e06c0d70c20c30f80da, 0xb100510811a14801f03614204c11f09d03607d0830ea17213110f02f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked408 : Irreducible (OMA.S_oeis_a002893.g 408) :=
  irreducible_by_cuts 408 401 cuts408 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts410 : List Cut :=
  [⟨389, 0x1, 0x10680500061481000860d214d0411350e11231721070770d514b1840e10d507d, 0xb202d12716c10407714814c1840a104403a15510c14b07b0d801f0e911d001, 0x6101c0561360cb17417e02d0b60940650691330f31800c802d0a80e2137, 0xa914b1000cd0ab03113a0e318103804313613a0120bf0a603602e0a104b0a2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked410 : Irreducible (OMA.S_oeis_a002893.g 410) :=
  irreducible_by_cuts 410 409 cuts410 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts412 : List Cut :=
  [⟨397, 0x1, 0x10350f80bb08612b18006e0d612b0e407a0c709507c05c, 0x610b61480f30540bd0fa02d0b90d10de1260b3158001, 0x5217f12404c12c0f118801d0b314517017b09e014, 0x1170e110415a0f60ef0c500b17e10810d0ab10d12f046⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked412 : Irreducible (OMA.S_oeis_a002893.g 412) :=
  irreducible_by_cuts 412 409 cuts412 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts413 : List Cut :=
  [⟨389, 0x1062, 0x11140a313b02108a11e16a11210514117904603308e00306412913b0bf09c03f0ce0ab, 0x6d05511e00b12313d1340e906a0291820700980a303316e0211680e011f09e071001, 0xa308116014106e0c802605202014916d16801a02507d0a21261750f403001f0aa, 0x13311c0bd05005807909a0de0ae11504306712b03805c0620f900516c1561220bb109⟩,
   ⟨397, 0x1, 0x10730fb0c20960fc03e08403e11a12a1680080b418908109e, 0x1290730d803e0c60fa1240b218410115e06100310e11a001, 0x13e14900503516715913606701909704a11e08f07a0d6, 0x8302409304b10507409305901d12205106b16d08b0a815b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked413 : Irreducible (OMA.S_oeis_a002893.g 413) :=
  irreducible_by_cuts 413 409 cuts413 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts414 : List Cut :=
  [⟨389, 0x1046025, 0x100d1200910350b507714b05909a0a713f0fe0660cb0fe0471470970f1062068039118, 0x520a30890a207314511d06c0621371691520030de14d00900b15514605910e178001, 0x17208404617f13812302e08c12010515917a1800450f70c91660b4155150013089, 0xb10c901005102510d0590e41081830cd15b01f01408c0de0a00c21200380f1140020⟩,
   ⟨383, 0x1, 0x10070811080521740250c112216e0960f00d702417004d03b08212b0d909907814a0d217008008705700c00c036167, 0x2a00a08b0fd07c0170d50a80220e317301b1160d815509a15d13305e0c20ce0ac0090740410800f603212f178001, 0xe12515a06e0eb01c12f0ca06615d02610f07c12606e03000e00d08b0220520a711212801f1650120af102165, 0x6415814d1350011530590e107509e0ed1201100c902704600211e1640b404706f0a016515715704406712d04508d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked414 : Irreducible (OMA.S_oeis_a002893.g 414) :=
  irreducible_by_cuts 414 409 cuts414 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts415 : List Cut :=
  [⟨311, 0x1, 0x10ad1090e00480750f80a408e0d201704601d02509a02809a08112805612504b01404a12311006005a0ac02509e05e0750f701410f0f30950db0761340fe06803611108b0ee01b0170fd06708e00509e07d10a02a0760580590731110030020020451070fc10604001c0650711080af12e11f1030010af11204a06a11c01c0560970a612a0930df0a508e03301301008f02f0df0aa0091360de12e0a2, 0x990090d90e408509b0ba0c60560ca0440101280b809805109e0290480d411f0bd06b0db12011810a11012012913202607006d0990fc07d0a704c0480400a30ae0050530c206613501013610507e0bb0890df06606604a09812f06111300e10203a06605113511c07c0480380dd08200010d10107c0d102d1180c70160c411902811610a02612d0680b905e01f06900c0c701006a06009a07708a001, 0xa60b30370ee06305202f08202300c04e0e906f10b10e0db0dc0db0ab09606704f05a03612b0260c70f30c707212707d0660e610808707509d07d05107c04909905803502808d0d813400c09a0110c612412707f08e0d20b10880910670311280290780c40f411206f09c1161170a509f03505f10800f06212f11200e0260f00a702c03b07406d0810c313206704a02913501708d0ef00412b0d5, 0xe70a30e20910b30af1350d20540660ca10d1130df00c0220750f80381010c705e04a0530751280a601b0c006b04513610902b0d30830d20410a505300204e07907a0110540ec0e808c00309811200208d05d05a0890590d308e0b109711807107e09509307410d03a0ff0eb0430b005105c0f510400312c01c12d11302e04111705c0c206c00203f0431340fc0f71020470840fb0b90bd0fa0bc072⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked415 : Irreducible (OMA.S_oeis_a002893.g 415) :=
  irreducible_by_cuts 415 409 cuts415 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts416 : List Cut :=
  [⟨397, 0x1, 0x114517114618711a0f81110f403a08d1220c80b816b0fd0720dc0f8049, 0x12e16603312c17d0230191880860a30530780ee0c81760c9033048001, 0x14e10b16900a18214a16604e0f403116b03b00801312107509317d, 0x1e01c1871040df09014106a0e20b605617c0ce05f0cb0f4184113070⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked416 : Irreducible (OMA.S_oeis_a002893.g 416) :=
  irreducible_by_cuts 416 409 cuts416 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts418 : List Cut :=
  [⟨383, 0x104b, 0x104d0021751411170531201130150da0170fa16412709404404811f03d15807810313305e0ef0ab02b0470420f61210450dd050, 0x2300e14916a0c90720b314a16e0a60ff09a13606105900f13e06516b0620f300308206610202e08d1680ec0ff1410b6132001, 0x560f20a50480c106d08616816406705f14a00708217101114016e04912312702f0e912714f09409109315e1450bf045166, 0xe21400be15915a0461120a202016217916c0f30aa0b406f0121360900ea00a0c014703411117009714813b08d17d010084095⟩,
   ⟨409, 0x1, 0x10a200500f04314311c196152166, 0xa00f30d61030f219503f0f7001, 0x3405c02015f15f04416818c, 0x11e18f07616502103c15f04d04d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked418 : Irreducible (OMA.S_oeis_a002893.g 418) :=
  irreducible_by_cuts 418 409 cuts418 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts420 : List Cut :=
  [⟨397, 0x1, 0x110809b0290d517b0c804e17803b0b317d04717e1821050a60060200450060900a9104, 0x7702e0f90910f906e04601812714d1610a909e1500b504f17914a10e020042085001, 0x11807e0f10d00b70e209a16200e0c815d10a14312417e0e202808111d0e0039178, 0xbc18700b0a80810890840b40f00830aa00c0e105f0b106803a13a0b90a7132098042⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked420 : Irreducible (OMA.S_oeis_a002893.g 420) :=
  irreducible_by_cuts 420 419 cuts420 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts423 : List Cut :=
  [⟨409, 0x1, 0x11880c50090fb0611211120170b40ab0e00be0fa0f4, 0x2a14e13616412703717209610b0360fb05c011001, 0x1361081690091641260fa02003901109b03705d, 0x8e02d1690b11170120a705903a17a09a0b610f00b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked423 : Irreducible (OMA.S_oeis_a002893.g 423) :=
  irreducible_by_cuts 423 421 cuts423 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts424 : List Cut :=
  [⟨389, 0x1, 0x10740d211f06710609e0af14c00702e0d11600600a714b08112606a05b08c0b50d40a315a0790a31040cf0961010b407a05617804b, 0x850970610ec1620e61120fa17303713116b01713013714605315902b0f50690500cc02113e0311580b905b03d12a166014111001, 0x8509110515108e0cb07d0910f112c1481621770340e416100b0ef0e317d03f1460440c902706316b01815908d06403b13b09e, 0x8006708317d0d80a00aa0be12907809104f08e05104306f16013610f13100b05a0301440fb10b1301791370e30d304f00b1000f5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked424 : Irreducible (OMA.S_oeis_a002893.g 424) :=
  irreducible_by_cuts 424 421 cuts424 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts425 : List Cut :=
  [⟨419, 0x1, 0x104805d0270f7111056, 0xea11501a03f15b001, 0x70dd1701540c8, 0xa700207312b0c3124⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked425 : Irreducible (OMA.S_oeis_a002893.g 425) :=
  irreducible_by_cuts 425 421 cuts425 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts426 : List Cut :=
  [⟨389, 0x10d4, 0x10c014809609407409f0a511f14b08e0ad05007000014a08505203f07305616e14315e17509913b0330e10d50e900617206c02e0ab128, 0x17709f12708b0ac12702d11c01a14808e06d04d07506509a08418105e0a20851721241501510300b605607e13107011e07a1670c5001, 0xe313a05c0fa17b13417c08c1460f60cf05712405701e01316011b17c0e901917b0d713f0f20c70be1670ea07f1690051490ac01d, 0xfe11412010d0f713116f0240640ea10100a1550bf0db0030bd0fa02a03f05b08c1150ff0fc0dd05b0740fb0cf08f0fe02b14214b033⟩,
   ⟨409, 0x1, 0x10a908906505712a0080a417511117802f01c00f057014091116, 0x12e16a0ab14415f09c0360030181151320b50320c50cb0f0001, 0xcf0ca1390b019414c00814e01314709811f0e70720b517e, 0x1430210e407b0cb13215413d19408f06f1760500cb0750e0070⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked426 : Irreducible (OMA.S_oeis_a002893.g 426) :=
  irreducible_by_cuts 426 421 cuts426 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts427 : List Cut :=
  [⟨401, 0x1, 0x10950aa02b00116002606413d0c91720cb1891040cb0410c406318d0a012d15013d0cb05501a16a, 0x16e0f811b14e17c04c0c816606a05c0581060cf0ea0bd1860b717d0e608707d0c61881790fc001, 0x18d0c60cd0500f402f1100910b70650ee11e0220061760cf0950e107f09a07f17d0d511d0e5, 0x1400d514103d09f11815011d0300161811440db14415f05614d1520290400f20cb0e60ba06e039⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked427 : Irreducible (OMA.S_oeis_a002893.g 427) :=
  irreducible_by_cuts 427 421 cuts427 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts428 : List Cut :=
  [⟨419, 0x1, 0x10a20ea15008408c0680bb1a1010, 0x8c0c31140b70a507d020101001, 0x12601e0b012610908305d0bf, 0x450131700940c808f10105a06c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked428 : Irreducible (OMA.S_oeis_a002893.g 428) :=
  irreducible_by_cuts 428 421 cuts428 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts429 : List Cut :=
  [⟨419, 0x1, 0x10c81a20930e308d0e70a917115718c, 0x6618b0fa02008818b1020c40db001, 0xf812303404019d0bb0ad159088, 0xaf0470ab0cf0680390f70d8079173⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked429 : Irreducible (OMA.S_oeis_a002893.g 429) :=
  irreducible_by_cuts 429 421 cuts429 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts430 : List Cut :=
  [⟨389, 0x1, 0x10fa0510750330a40fd1080e70dd03600715a02e09a03b03e0a610810814e17a0a707b15e02d13107d1600ef08b05e01405f07205a11811111400d16115d, 0x1801671460c314d0ad03a18415c07b1200e00cf0bf05d09903a15f0e00a10e21090be17a00802a0fe1830f30090fb0120861650b90e90bc1170b308b001, 0x770c914110b0480c506014c13011012f00617a0c110914203b1650c216814f0c30290b51370c81680031200ef01305b1010ea02f16011909d06e081, 0x141020e204a15404917a05515700908205e09e0fb02e0370d801111e0b314209f16504c1721620af10a0cf16104907214b00d0380cf0d610c09c184085⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked430 : Irreducible (OMA.S_oeis_a002893.g 430) :=
  irreducible_by_cuts 430 421 cuts430 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts432 : List Cut :=
  [⟨401, 0x1, 0x113e07317107e0a402201d11507d12615e06716c16d14700e06d02b0dc16510b0861480d909b03316e15918d0190da, 0x5e09d10013007e07e0f117c1471650e109814608303713601c06a10b01f07316a08c17e0a3021167097166053001, 0x9117a0ed0a104213e0550aa0aa0ae0a018e0aa0c715011618801f02903c01718800417f1711410b917703d107, 0x16a03b10e0c20ef0d617f18e09003111d1531110350ad0280bf0a517b0110960030f005f1181220c40521720ab0c7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked432 : Irreducible (OMA.S_oeis_a002893.g 432) :=
  irreducible_by_cuts 432 431 cuts432 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts434 : List Cut :=
  [⟨431, 0x1, 0x1012036014, 0x10e19d001, 0x16404b, 0x13012d185⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked434 : Irreducible (OMA.S_oeis_a002893.g 434) :=
  irreducible_by_cuts 434 433 cuts434 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts435 : List Cut :=
  [⟨383, 0x1, 0x102e1300f603d0130251171670c210215d08416906215f03d0e113a06608005002e0610a50451231500010400ab16f04203606e0f517705c15a10a1440ea0930b515011500d09004d0cb16005b018, 0x4d01107512b08c12416b14113208b14607a02c07314102a1730e103717b0fc0690e605d04510111d09a0140c40610d206f03b0ff0ff17e0a30050310ba0b808f0dd0a005804f02305c118151001, 0xb10820690a214007a11611b08200a12d0d800c0430cf0bf0480e706e0e10820ff0ac15b0b515d1780c208009e1731430e604710a16611d0640690f609805804705c0e309b13209308c0000de, 0x1008806a12206d01d00809a0e104b07a0c20f30d80451211350f110b0520511670c90cd03a0c60c20ea14d0f502a0d11041671230ad0c704710e08a0e100400f0f60ef07f08916a03613f0d002e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked435 : Irreducible (OMA.S_oeis_a002893.g 435) :=
  irreducible_by_cuts 435 433 cuts435 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts436 : List Cut :=
  [⟨389, 0x1, 0x108b01e1470c304a0c70b51530af06f04e16515c0d713608914500512612503605c14909a09f0d401e16307a10701402c11612e0170f31830b804e02d0740690460a808902f097, 0xcb0a301208510716c05604c17d0c914809d0870d50a400804a0d904f05902906011116001e11f1700bf09b07702102a1330b50701380b50511831470510b203210e0e60fa001, 0x291120be0a71360b705112a0250ab1010071481690e216e12900d13415b0650f514e06809907b15703810a0500d01370d40c011607a0c40bd13310817e0ab0ae139174089, 0xbf04312b11f02718000613800012d0f70831450e114d0b811d0d30b40f705808214c16b15c0ba16d0f314a1180c01390e510311d00515705902f0340660b40640c005b001133⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked436 : Irreducible (OMA.S_oeis_a002893.g 436) :=
  irreducible_by_cuts 436 433 cuts436 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts437 : List Cut :=
  [⟨421, 0x1, 0x105b05f16b09115a14702e02c17317208103d18017d0ee0a6, 0xd714605500409f05016c13e0881810d200406a0bb14a001, 0xe908610e04c14616b08e0e217103a05819907d0900af, 0x1a41491340b30be0e916a18b1521170ab08f0da05011806b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked437 : Irreducible (OMA.S_oeis_a002893.g 437) :=
  irreducible_by_cuts 437 433 cuts437 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts438 : List Cut :=
  [⟨431, 0x1, 0x106203c16c19c16d01519f, 0x590af0dc12e03e14d001, 0x1571530ab0c6013007, 0x1a019012e1a1166181007⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked438 : Irreducible (OMA.S_oeis_a002893.g 438) :=
  irreducible_by_cuts 438 433 cuts438 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts440 : List Cut :=
  [⟨431, 0x1, 0x10a20120b70ca0d200717f13815c, 0x250fe12919117514d16e10d001, 0x709e13707004d14d10a034, 0xb90a80fd1030150fc14c14d02a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked440 : Irreducible (OMA.S_oeis_a002893.g 440) :=
  irreducible_by_cuts 440 439 cuts440 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts441 : List Cut :=
  [⟨419, 0x1, 0x108203216a11602306702b0d70af0df12017116f07e07210018719604701503516b, 0x11601b06b0fd1110f312f05a0f906c08f1250190fa1021600500f813005a121001, 0x3c05017b0b416607e1040f10bc1a10ca1781640d113b05716618605400c18b, 0x11916b18505513401e05608217c1571990b906602f18b0921100f2065021140053⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked441 : Irreducible (OMA.S_oeis_a002893.g 441) :=
  irreducible_by_cuts 441 439 cuts441 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts442 : List Cut :=
  [⟨419, 0x1, 0x10dc0fa14a17f0b404a15000c0bc0670dc09111604e0410cf17c11614b07519a07d07f, 0xce1580c60e516106914308607211517607911002618902c0a71590701661800c7001, 0x3904903a0ce15f0ec15c12d0771480310471950d115e1660ab0350bd14f16a116, 0xc309213514809e1681410350951590cd05b1590340c413214211913c08a146063038⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked442 : Irreducible (OMA.S_oeis_a002893.g 442) :=
  irreducible_by_cuts 442 439 cuts442 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts444 : List Cut :=
  [⟨439, 0x1, 0x10320a10f41b10fc, 0x1ab0a7090185001, 0x630e01b5111, 0xd810109c03205a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked444 : Irreducible (OMA.S_oeis_a002893.g 444) :=
  irreducible_by_cuts 444 443 cuts444 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts445 : List Cut :=
  [⟨401, 0x1, 0x110706a00e13707403b16804414315312414813c12b10b1590530e10af12e00d0f006307b03b14c0f10bc07918915a0a40dc16d11f1190ad01905802117704e068165, 0x50d700d0330c014105c12414006510416e16c15205e0c70a315e0d50ae0430ac12e06c06909e0fb0ad17700f07011a03915e0b80d318613802904214205b08a001, 0x4316a12b18f0ef0c40661430010da08a14307c0430b811f13907415a09909f0cf1610bb17605906502715f06801a18508a1560441061650d40130d40540cf104, 0x1711600980280fe17305b06a04e11212618f0230a403612607e0b40bb0180d10130031220620af12e04b0051840d50ea15204304f1500270fe0ae00d0000eb0c5144⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked445 : Irreducible (OMA.S_oeis_a002893.g 445) :=
  irreducible_by_cuts 445 443 cuts445 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts448 : List Cut :=
  [⟨431, 0x1, 0x10930d10210440ba08e1370690fd0050700fb17111014e0c50fb, 0x4806809705f1490c91a711007f04c06d0cc19809e11911c001, 0x11401b0e018a17a03904f19110b0c00731a61400fa0c80a3, 0x8608219f03319404804807817914615c10408f0c205b004021⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked448 : Irreducible (OMA.S_oeis_a002893.g 448) :=
  irreducible_by_cuts 448 443 cuts448 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts450 : List Cut :=
  [⟨431, 0x1, 0x112301d0770c709b0bd0e70fc14602003415806110a1980121a712910c, 0x10706613c03b18b0b707703413b05b0a50b312f0f00840cc0b008c001, 0x11206e1520ee0b218015c0e912b14000e0e315c12f156168131191, 0x1f05411905d0c004c01402a1741710c110a05e14c18404016f163160⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked450 : Irreducible (OMA.S_oeis_a002893.g 450) :=
  irreducible_by_cuts 450 449 cuts450 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts451 : List Cut :=
  [⟨433, 0x1, 0x10d70a20cd19f19305516915607d03c1150070450210e609718300e, 0x1f0940cf07b08d0e809b0e115016308414b1490430100a50da001, 0x16711515809807c07c0621870e915207816519e16216b16e038, 0x5e09717b05c14315f0f713819f1620c20f714719012a07f16f041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked451 : Irreducible (OMA.S_oeis_a002893.g 451) :=
  irreducible_by_cuts 451 449 cuts451 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts452 : List Cut :=
  [⟨439, 0x1, 0x11520430ce0e211411f0bc1a803e11115b1230fb, 0x17403e14215f0d80b803c03d19e114025065001, 0xd31b010d15300c0c40cb1ae12703510a0c9, 0x7d0ba07601e07f1ac1080751b60430450e7068⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked452 : Irreducible (OMA.S_oeis_a002893.g 452) :=
  irreducible_by_cuts 452 449 cuts452 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts453 : List Cut :=
  [⟨389, 0x1, 0x10171250a613204a07b0570f115904d00608a0360e70711150100f60ce07201112d0b103317509e02d0590b00db11f03716216216f0e20461151411160930db05804008e0cf02202603a13c01b06702e0900640a405d02e0911330a01770af170, 0x520ef0fd0621450690c60f901e0c00230b209b0980ff0c901015612501c17d0e016e13405400714c0bb0990090240f901e12e1650391710ed09b05000116e0be0e711a00e0de16f11e13300a0ae09c1620c510b0fa1680f80de16f0ec16e001, 0x15d0260ce1681630450fd0051120fc0f204e14903901a08312f08610217705217e0300d30ab1340d811b0ed04206c04a02403300901702817203518308c0a713507c0850370f71650f510c00602610a0480c804a12f09605d09300f16c07f, 0xbd1260b503207900a11111816c1530c80710f41440e515a0ef06201306509e14e17309e1151770c512303e17912e0e80ef0a10b907a05915212c0550e201a16a0ff0fc0601140890400a20810f31070bf11105508a0390af14a10103305e093⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked453 : Irreducible (OMA.S_oeis_a002893.g 453) :=
  irreducible_by_cuts 453 449 cuts453 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts454 : List Cut :=
  [⟨367, 0x1, 0x105b09816b0410d40d209103b0050630ac0090d20b00cf12209903214b0a507615c1550691170d91010ee0ec0a114c0290f60c30c408c0de0d804715f14a1350180c30470050290ff03c0ac0231570d60e607815d06d10105a07002111405200b03513b1520220e70d00a900b02207913e0b512b0d408700f0911400a90330021190a4, 0x12e04500909110c12201a1430da0e913d0060a212507e07e0c30ec0251580a70ad0df07905908911c08e13e0e916506f0a114a11b0f613a1600280be0d40c10af1430ae0cd06701510c04b1630ae0950d408e0341030ee04415a02d0730ed0500280ac0d306b0dd14f11502101611814402b04f056142101149141080017037114001, 0x2906007309511e08815405604d0610ae1220ab0211261300240191221480100da1050d71691221420130490531410d60b403e0a003411f0270f10c20aa0ba12f0360a21200e007e10100e05503511f0db0c906404f13f14705a06d15800506b0c70ec0720610180cf0340630670a30541620a912e0700ef15606215d03c0fd127, 0xbc09505f0ae0db13506807f0fc0e20800831500a202515f0a00ea04808f0e00730380780981240440e201a0761630070aa0641460e604d14d06d01307607012c11414c0730e40ab15f1520e614107a1080fd0580460dc0480ec10a13a1590c31671280dd06013e00906c0f00a505800b00d0e400d13f05c12404c1350c916709116c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked454 : Irreducible (OMA.S_oeis_a002893.g 454) :=
  irreducible_by_cuts 454 449 cuts454 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts455 : List Cut :=
  [⟨431, 0x1, 0x11220c409013b02a1730db0d70170840681a018013b0fe01d0c90a314c0dd19c0dd01417e, 0x11410705e0b916c0ad0e405102d1430bb09606c19a17f1700d40ce11c0480b412208d001, 0x1030af1850590a504806f0210910ad08c13a0631460eb1350d40881960a1046055014, 0x16f0130580a70420bf0d40c315d0f30d61a31480af0e30bb0281080610610b419a096110⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked455 : Irreducible (OMA.S_oeis_a002893.g 455) :=
  irreducible_by_cuts 455 449 cuts455 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts456 : List Cut :=
  [⟨433, 0x1, 0x10c01a006e0630e710614e0f709510c0e91840470750f60670490550440151a10c3184, 0x1351aa17f0e70d41520831950ef06a03b16f0c50810ca0dd0dd1291a80dc04c0f1001, 0x1121850af11717307a0300201b00c70ce03d03c1180170970600380470d61780d6, 0x8f15418004310e05f1251251230da03515c11108218c0e20621560b702002d14612b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked456 : Irreducible (OMA.S_oeis_a002893.g 456) :=
  irreducible_by_cuts 456 449 cuts456 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts459 : List Cut :=
  [⟨449, 0x1, 0x10c801b0bf07d0c712f10c1bb0e40d9, 0x720600ea14a11417f07300c0f9001, 0x2d0ae03501507f1110de0c2123, 0x1240b20910940791591880cc195190⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked459 : Irreducible (OMA.S_oeis_a002893.g 459) :=
  irreducible_by_cuts 459 457 cuts459 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts460 : List Cut :=
  [⟨449, 0x1, 0x10f20be13814717e1611570450a20d7035, 0x11800503b1aa0d61910f00f90040cf001, 0x19712e1250c609e0d60ca13e0601a9, 0x4808401b12c0ae0b60450ae1a00c4118⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked460 : Irreducible (OMA.S_oeis_a002893.g 460) :=
  irreducible_by_cuts 460 457 cuts460 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts462 : List Cut :=
  [⟨449, 0x1, 0x11520870d50010dc10e0a908b1b613904611e19d, 0x1641891b60560770c60cf0a61bd14603f06f001, 0x4c1a01340dc0f103718904616603f0af0ce, 0x10f0df02b12005b17302402501209203d14916a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked462 : Irreducible (OMA.S_oeis_a002893.g 462) :=
  irreducible_by_cuts 462 461 cuts462 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts464 : List Cut :=
  [⟨461, 0x1, 0x1012036014, 0x10e1bb001, 0x5f18a, 0x1120b10d3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked464 : Irreducible (OMA.S_oeis_a002893.g 464) :=
  irreducible_by_cuts 464 463 cuts464 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts465 : List Cut :=
  [⟨461, 0x1, 0x10200d8140046, 0x6215b1ad001, 0x390470bb, 0x9010106505d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked465 : Irreducible (OMA.S_oeis_a002893.g 465) :=
  irreducible_by_cuts 465 463 cuts465 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts468 : List Cut :=
  [⟨463, 0x1, 0x10320890941690fc, 0xc308703019d001, 0x17512c096144, 0x1300701ab19416f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked468 : Irreducible (OMA.S_oeis_a002893.g 468) :=
  irreducible_by_cuts 468 467 cuts468 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts469 : List Cut :=
  [⟨431, 0x1, 0x112e1950131360271530d310a0021330d214b11d0bd1920320d70061741031640d907212b10a0b217f12e00509002701816717d15b12b0aa08d, 0x9a19105510d02d01304e06e12500013d09406512f13108a10407e02719f0200c515b01708606d02f02910c0b01950eb0a00f0066121081001, 0x5911215205518f01009407309019718211f13809f0a80101540f314a0af03000a0c911b10216410f12115c1040960f01750f506f0621a7, 0x1ae0c207707b05c19c02c0e81a918116710d0bb1151650e60180ce03204c00b07505201803513c0e201f0a41210481031320870e41440df01a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked469 : Irreducible (OMA.S_oeis_a002893.g 469) :=
  irreducible_by_cuts 469 467 cuts469 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts470 : List Cut :=
  [⟨457, 0x1, 0x115219113d16d17e0de0ed0fa0d20121a804f0c2, 0x5100c1990f014808f06301d18319f032077001, 0x1a210d15b0cb14510503206302004a01118b, 0x1a511102e1210f917e0560150740401b812a13e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked470 : Irreducible (OMA.S_oeis_a002893.g 470) :=
  irreducible_by_cuts 470 467 cuts470 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts472 : List Cut :=
  [⟨389, 0x1, 0x10a303414401a0810c006301b0d312708d00801809314001e01e0ab0ad09f16c0e214917b07a0c204003d0a91630d11840600dd09b05815d17c0ab04e0ee02106e15115907402714d16104302f13218405706f0b00d20770bc13117d01d0960bf0ad0af16a00812613115d01600c0de04f0d60220080b400c11909901d, 0x17501313814b04e05e15806f0a403009902007a11a06501515c0770680e61241600e61520a605616003c0d10930cc04117f08d02613d1211171750180f507308f00007007709b18112811208113601215713f0e20480ca15a0960eb0491330e60270ae04b0a306f0d81720fe1820c50b516602f1731091180410e2001, 0x1760fd0b80a610f1550e00650f30b214d0080490521501640070a813a0db00101c1180dd1670300be0341030730641740760d709c12d0720250460fc0991461050bb0fa0f710414515913e0590050f802601000e11d0d207605d17c1530dc0fa0921391180fc15a0060050d607110e0c60fa1091040be15111e128, 0x10a17616c02e04606d14c13014412509d0d00cd0b611801d05311307910513e07602f0e003c0dc0db04a11906e1241680201110de17308f1460f716d0161170c003403816f0970670cf0a612400407801b0b00c908e00b1191690420e408504812a1611010ee17a09308607308917401a09009305d17810e11c09f151⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked472 : Irreducible (OMA.S_oeis_a002893.g 472) :=
  irreducible_by_cuts 472 467 cuts472 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts473 : List Cut :=
  [⟨463, 0x1, 0x10c807000e0b31530e90b4196025013, 0x1101814301c16107b034046107001, 0x1cc0d110d12b0130340580bb197, 0xd51ab04402110313b12004d0fb145⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked473 : Irreducible (OMA.S_oeis_a002893.g 473) :=
  irreducible_by_cuts 473 467 cuts473 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts474 : List Cut :=
  [⟨439, 0x1, 0x10ff10c1880080d01501260ab06b0e30ea04c0e50960ab18a1380bd0df0560960ba1501491a418f17c19617a0d611310a0ee1071b2, 0xd00340230690f203d13518d04a12a1ab11b02d09215615c19f08201403e03105713914802a1121180ea18b1b408d1240e00b8001, 0x8c1211390f711903f16616703b0490541230ae0280fd08b04a0510510170af17307317615b0151a21061611991281a80f316e, 0x5c10b16f0b514b0c307c0f20e21020d40631370ac02c0861760fb0a30920c918b0c002a0df05d0010d302c0710fb0030681220ce⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked474 : Irreducible (OMA.S_oeis_a002893.g 474) :=
  irreducible_by_cuts 474 467 cuts474 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts475 : List Cut :=
  [⟨419, 0x1, 0x119616818301e13e0ea18914602f09b12808b11a16f04103e0ea1521721510a70490a518816a00e0650ef0b50441440700310e204403908c0480dc02a05404400a1670a511a0a314b0a60e601415c19213b0630e8, 0x321540490390ad07909f08219f0dc01701c15c0d509b1480060f80161980830e60ca12019112210906103110b0360bb1a117700905003b19409416308608903713b0821341541550c214b12a14619b0e400d001, 0x680e009f04615f14b07a0310a410019f06a00202106b1650600870a315f08407c0c60240b31a015506f17010b0bd0c617213502b0490c30880da10e0f301b0720590451000a312c1240e91920f90c20b504d, 0x19104008c0830a00b715a00409c1520a20eb0f715011f16c04d02501606406f06101505e0cf0540bc15f08117f16403319b0a216612f1410070320ea02a0a10af17b0490c70260ee16514006703c13c15400d19f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked475 : Irreducible (OMA.S_oeis_a002893.g 475) :=
  irreducible_by_cuts 475 467 cuts475 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts476 : List Cut :=
  [⟨443, 0x1, 0x119617b18419d11b11c00401401e00102204903d07d0980fe0301b900a0790dc0a80b00ad05113b17603319808a1a31a5134, 0x5119f17104601605b18006c07006d00315014319005007601e03500f12817e12318811a0100d71340a30c7045068025001, 0xfa07d03c0db0f312415005d0da18f12f0640d902e14e1120760ac0220bc1440d402c0e31680f30890a80d803e18817f, 0xb113c10218b16e0c50840b118d11d0bf1a507e0010fd12604213d0bb0460e614501e16200b0d91060971631110530590b2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked476 : Irreducible (OMA.S_oeis_a002893.g 476) :=
  irreducible_by_cuts 476 467 cuts476 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts477 : List Cut :=
  [⟨383, 0x1, 0x103601f15114e1750b509809f15901716714d02b05c13700a0391640ac1211510241600030791081040c41071270140d706c14400a0831700170c901f0d60c814503f0e80501270270b80ec0e61690a91761150fa0b11150930b301712b0fc12815f0ed0a61120ab06b0cb07e0870130f204f07701b1611610a81320d30470b217d12b0a20600db1530ef0d40f1, 0xf50b013f16a15909309111c11c05600014012e16f0a10e000e0e80a60c20c203b0a80290c101e13e04608902811e10e0dd0040671780cf12d0090520341180000ff04515910912a13d0b20b10541750e70f40190dc05f10f09d06d01c0f607f13d1621010ae0da0ff16b0d30630870080040cf01004217114110510e0530e010e1481020431301170cc149001, 0xe611401e1131230e905806e16c0090df1230b80520c00c80950501070ac10a13f1710a716701e0e51250810220f70f40560010e60d41200bb0800cc04306009511815e0d209613014315304d02e1140250d20990ec04511717b00308d0360e21520ba06213612c15c0ae0120a102211608f0680840e709516e0ec06516b06b17a06407c06909f17907901a, 0x15a0250a00420fa0a607d0bb17a0ff09b16b1240770f005308b1730c51320ae16911f07100e0d41590b40440bc09704317d15312706217213e0520a51421600aa14910e03400703803105e04707b0d01140c91410fe0fc0660ca0010020fe04102a14312409b14b13006617c0060b81260ed03a02900a07e16b17613806617a11f13a11f1330e31150091690fa⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked477 : Irreducible (OMA.S_oeis_a002893.g 477) :=
  irreducible_by_cuts 477 467 cuts477 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts478 : List Cut :=
  [⟨463, 0x10e9, 0x10d91361601b50251ae19714502319307a06915d0a7, 0x1181b315201209718d04305314f08600f0100f6001, 0x1413d0040891c91a51220f301a1ba10d1ad192, 0x680bd11f1b90920de0bf0710411030091831661c1⟩,
   ⟨467, 0x1, 0x10f21941bd09f0e50d901e1401840ba106, 0x1317c0e911d06f04c09e17c0fc0e1001, 0x1191580360201be1c50951ac0b41c6, 0x512d1990a416319911817f0710d81bc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked478 : Irreducible (OMA.S_oeis_a002893.g 478) :=
  irreducible_by_cuts 478 467 cuts478 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts480 : List Cut :=
  [⟨463, 0x1, 0x107313f0261640250ea12d06b09304c0e102a1b20a500710d066, 0x620f60cc1ba1001ad05a0ee1270190fd0770fe10219515c001, 0x3f1821340180510131b10b10db04705b1c40c10980ae141, 0xb90801af1c40200a912a01b0240830e414d11d1500dc186199⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked480 : Irreducible (OMA.S_oeis_a002893.g 480) :=
  irreducible_by_cuts 480 479 cuts480 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts481 : List Cut :=
  [⟨467, 0x1, 0x11880b80a219609519c10010c0b30641b90ed01616e, 0x2b05404e1170a40cb0890990d314e1b013004b001, 0x1b513108904f05b0781170f60d50920f617e1b6, 0xf31250160cf00306e10e11314e0f31af05415508a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked481 : Irreducible (OMA.S_oeis_a002893.g 481) :=
  irreducible_by_cuts 481 479 cuts481 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts482 : List Cut :=
  [⟨389, 0x1, 0x10b600604c10703e02017f08705d17815712b05f1730fc0a80990b513815c1840c902b0620a800f02c00e13b11914b0990f500509e09c0de05d0451460cc0c90e90ef07703516f09c0640a60920380d802e15414301314a0860860d41020b30760400b511715d04210501b08206917b0d813916811a13703517b07911e0750ff07d09e0ee1610a4129094107, 0x8c12a14d1210e206715e0330b50370e51340c217f0100ad00e13707e07d0750de1490170af0970f908b07418018215211d1710ed13d0ca10c0a90570cd03c0b60c301f03f09417d0e30460f410e0070c511104107010716b09b1371520010080bf0e60b60701760d90d301f01c0ec17312509912d0320fc13617213f0b109008d0c600b12413d0350cf001, 0xa700705607210c0691450bc01a17a11c18201404406c02e0b90f61840e60c80a30d605d0820a703614900a09c11b03517907c0140c700c14506c0ba0060b70820331660c617816c12a00901001304814213806106e0f80c401c12a0530cf14214510a13711b0c803d08502903c0ab0f00b80ea0140270e100d0d112e0da0d20230e815d0de05116f044, 0x8207e11f0aa0dc07f0470b40e90420b50b70f405d0fb05400f1820e91560911350db14015206b17900208c02a00211f0370df01f13c07d0ad15407116e15815d0101670260200aa0620221620900aa11d0fc15917b0a010b05a1411840a810a0531140f40bb16d13b0fb08a06206d14000a01a0141351260e90a108b0230bc07411014010d15e0800cd092⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked482 : Irreducible (OMA.S_oeis_a002893.g 482) :=
  irreducible_by_cuts 482 479 cuts482 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts483 : List Cut :=
  [⟨457, 0x1, 0x11b615c0ce1120900461c50fb15409710b00e1601160401680e41761b81a90140250d310b0e20a2, 0xc30881011ac0db13d17e03516c17d0a112d00a07504717f0a31c60451b808c15411c00d013001, 0xd808c15c04a05800d01d02314515813f11600406801718f1411901340ef0f30e40a707f0e6, 0x1a805919e1b409807d11607c01c0c60a105919a0ce13f07301b1960cc06f0d615e13d10204608e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked483 : Irreducible (OMA.S_oeis_a002893.g 483) :=
  irreducible_by_cuts 483 479 cuts483 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts484 : List Cut :=
  [⟨467, 0x1, 0x106f1291d20f916e0e701617907f19612b1320d51921780b00d7, 0xbd1201681100cb1161b402b1350b30b71ae1c412c15d164001, 0x12508102910404502b05d0a316e0a317003f0ce0ff192185, 0x591b80020ce16c10c1760a919419c11716218303813d15e19b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked484 : Irreducible (OMA.S_oeis_a002893.g 484) :=
  irreducible_by_cuts 484 479 cuts484 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts485 : List Cut :=
  [⟨409, 0x1, 0x10640c411013113614913e06c03605e05d15b0b307717005f10b15613616b10112e16119412f0b914503f1860cd12c0c904110a11814f0c31590c600305a03e1671970d805301907c0e710118413f16a00101c01612b11c1980ba0b618b06012e14b1060dc03802307812e17603f1810ee0c3, 0x5209713e1401461350ed07614f0700991590cd0f108a02309b03b1801370940a404b03209b16a08e19401b19503003a0ba12a04103a11c0ca0f012402418a03d18f0bd01c16a07216a0441790421340071420b617404600217c13c1410d103303209713b14f03906610a0b304e18d135001, 0x5214409f09314314709806d1580590d614a08003a0ec0ee05e0a51710bd0a910401100c07716a1701340e106312f01d0b60fe0d71360e50d119311214813818a17613a08d0a209413810514402a17e0d20ed06309117211100a06518407317a15518701f0950501581080de0c804904f, 0x13b08a0ae05c0c911b11c07418e0ac1760ee0f311d1301140ff10e09a0500a015e0bc10c06108d0cc0ac09f0b70470b00620ca06212c1800830640d21560220431580fa06800d17b1651601501880b615610c11017a06c03508618007300e0e20550a50ed17813a02c14b0f70ec18002606e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked485 : Irreducible (OMA.S_oeis_a002893.g 485) :=
  irreducible_by_cuts 485 479 cuts485 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts486 : List Cut :=
  [⟨457, 0x1, 0x113704405019515b0610a304a13519101613003d1160640ba1720de0bc0e502313816216611d0bf161153117, 0x1770871050561be1810770f31410361390af08f15505d00604d0a704f10c02d0640df1c600708a0e2092001, 0xdf18017514b0e50a506509810302c18606d0c201006f01b01c0910011ac06002c0e703f14100a011033, 0xca0590490df09504b0901a00781b20261051ac0090bc0bb1601aa05100e1a712a14407f1c400d10718b1b3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked486 : Irreducible (OMA.S_oeis_a002893.g 486) :=
  irreducible_by_cuts 486 479 cuts486 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts488 : List Cut :=
  [⟨479, 0x1, 0x10a207012602809004b1650a60f1, 0x8e09d19817d03609110a13d001, 0x10d1b20701de0cb1bd0d6116, 0x16b04b0921411bb05f1370ed018⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked488 : Irreducible (OMA.S_oeis_a002893.g 488) :=
  irreducible_by_cuts 488 487 cuts488 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts489 : List Cut :=
  [⟨461, 0x1, 0x10b913104c0bf0e700c19810f18d09705f11811805c01b1ad0050da0aa0df1a70960f002c1b407112218b, 0x4f1110b51030f60e214010018c1b202818a01f09903f0871ca0d217903719a13d01a16a02710b114001, 0x7311e18910718d0360af0361b60b70a908e1770eb0571711320e310803b06409400805b1250380ae, 0x17a19e1660fa07b0a80c10c915d0571c014e1860900361bc0ab0d51a50b81a519216510b1260ea1c810d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked489 : Irreducible (OMA.S_oeis_a002893.g 489) :=
  irreducible_by_cuts 489 487 cuts489 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts490 : List Cut :=
  [⟨479, 0x1, 0x10f21ab1640c20140e910407c1d2043158, 0xba1dd0c218e02b17104101b0b20ed001, 0x161461110c216c0fc15300d040097, 0x11205a0691981ac13f00e07e1cb14a0d4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked490 : Irreducible (OMA.S_oeis_a002893.g 490) :=
  irreducible_by_cuts 490 487 cuts490 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts492 : List Cut :=
  [⟨457, 0x1, 0x10a500e13b0b60f11340850530501631bc19a1581540f306f06c1a412110c10b12907815a10b02a0f41a605d07514e12310003a12c, 0x1240960c11be07a12401c0480541a61581040f10980100b90b00c213c0ef0701ad0fd0d215204a19b0bc17f0ec11b1790f8124001, 0x6a18c02806500a0c10b113213a1b217c0fe09f06a18e1ab0100e40b817c09a17e1320360610020a00891440710320f70e602b, 0x6c0e203a13d1aa01a1271170f204f0ac0781630db09e0131a81a60d90620320c205e0bc0b60dc11d14205c17614016315915a104⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked492 : Irreducible (OMA.S_oeis_a002893.g 492) :=
  irreducible_by_cuts 492 491 cuts492 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts493 : List Cut :=
  [⟨443, 0x1, 0x107f0da1061780da1b90671480420d50870f71590b004000a01913501b13c04b19a0db11219a17a0750a901410719909f1a712510c1360bb04401f17f0180f209b0570c30f01980e9172068, 0x15e1851b610600505a01416903709b00a0170bb0861b10550d512a0f40c904d04806c0b40520c31130060ee0d815a0770de17c10f12311f00517a0960e801e0ba1171070ae0e319613c001, 0x1331720840530ac07409408f0750ec02e00602a02c1ac1b508002b10a0380e716c04518f1831180681450a21400531ba1470e918207414518c0321630a40c30910c105e15815013b1b1, 0x1b12911110819c1201140c505106d01506e0fc14114813a01705116f0d40530aa17d00b19c13114e16f1b61a90fd16c1121990b10c703104705205b0050eb12204516615e17e0c11510cc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked493 : Irreducible (OMA.S_oeis_a002893.g 493) :=
  irreducible_by_cuts 493 491 cuts493 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts494 : List Cut :=
  [⟨457, 0x1, 0x11c50e101410319313500716a00a02a0a10f20cf09c0571660150231c106e18d00f0f80c10ca13a07b0f606918d0d00341a318a11a0df0e3, 0xdf0a31b816317b08017315618107e0f005a18914a00f12c13410e0ea08e0860f014317c0a40740ce1bd0fd02612a1401680480f8004001, 0x9f14115f17210e18610e0df0f90d41a70d90cf1951750ef15519e0350861751c812c16105304d09f02f0421c11c70e30c30a0172130, 0x12e0ac0550e31ab12b01c1c017e08804c16d1b008a0be19c10504518d0041441831400e60e30201640b01650a412c06316c0381700b8064⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked494 : Irreducible (OMA.S_oeis_a002893.g 494) :=
  irreducible_by_cuts 494 491 cuts494 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts495 : List Cut :=
  [⟨449, 0x1, 0x10bf16c0c71b914f07103509e1480bc0f91240641a704f03307901700e08903c05911a0de0dc0f30501350e90a917803e12d0ae1301b31521b915206808e17219f0a617f016, 0x13816218a0e11620ca07204714f0b305c0f40d204d0090d910800c16e0101ba06114802308d0800e00a907219c18f11312f1431010ef0f31221a81571a21af10c0c5102001, 0x2f19307d19916c0991490a20221030121360fa02c0480ed1ba0f006c1a408618411204317e1110d90f10d80ff01c1720710300180981b107407903f03010d18306801b, 0x181b90b00d30f802a0f60d202617c0d00c016c0ae1600b40371641530f21781a31280a617c0fa07518e04b1aa0761a20bd1aa0e412c17016514d0380650150cd1041a60e2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked495 : Irreducible (OMA.S_oeis_a002893.g 495) :=
  irreducible_by_cuts 495 491 cuts495 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts496 : List Cut :=
  [⟨461, 0x1, 0x109114307916e04b1a517c11c1b417414f17517c1541c218e04c18e1b101a0af12618b1c613713706f0aa1a418e0e616705513d0ce, 0x19601311f1731a00d212000e19206d0640f405f0e31600441540be13702b0890840f80c412e16f0231b30470d804618b1a213c001, 0x1220ac19d1371851351981560cf14c1710561550c51291a609c12e1891620b40f819806d0c017d03f04e07810f127184180152, 0x14b17100c1ad16f0490f01b211a1540570141b218515119b0410f911e08b1aa05c0220840a50d602518b0570dd05a0061141ac069⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked496 : Irreducible (OMA.S_oeis_a002893.g 496) :=
  irreducible_by_cuts 496 491 cuts496 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts497 : List Cut :=
  [⟨457, 0x1, 0x10011551c40911061b50fe0420de0330f71bb1a40bb12c19d07905211e0571820b30fb00a1110820560b50ff1340c10500e607e01d11311e163080118, 0x12f1271a61a70da1c61c60fe03f1541040201ae1470ff0c819c10611b02601118508e0180370b717412415715806e00f0790df08118d0e50751c8001, 0x1230801560a107615d0460cf1a11940c510e06015a03e0c40830761910ea03a0970790250441c81a20370e804819709a15c0950e40f816512d119, 0x1bb07b0a70431530f70850c109806f0701601610490260a305d10e0fe0da15a08e0b916706209d0f519604f14d0f515202d1920300a213f0cf0330a1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked497 : Irreducible (OMA.S_oeis_a002893.g 497) :=
  irreducible_by_cuts 497 491 cuts497 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts498 : List Cut :=
  [⟨421, 0x1, 0x104607815b05306511a0c018b16d0190a013606f0a41261651250e40b40fe0690c611d12f0c61420b00ab16b17003804614905312d0491a216f08f19b16709002602e0f70670c008b17d0f915a11e06417516412201f00302b12913d04618a0a916f0d014b11b0eb07b18a04c13d048095118051, 0x10712e18405813a19313711a19a1210b40b30b712218b0b80240300fc0f20961290a503c1250a803c04b10713c04707811512d0110f107b04d0be0401940b11660910dc0b118a0d302b07408f01c0261a30bb19e09e00700315e1000d406c05d0e60050ec0380ac07004f0ce06b09509515f001, 0xa41a019906700e07d1360090a519b0830bd0a70361730a603f1570281901a21550000ba17818915f0da07819108b0640340200f513601114607a04e09109208818a11018f05f1900440fe05f0c008303902507f0ce1721171320d417c17101b0851a41880fc0790bc0060ba0d115f014195, 0xde0c60140331840a11960550320df02d13e0d908f1061190f907012112c00e08919e04201a1280ab0a004d0af0ff0d402318707e1a010314700910702219d0be0fd0fb1480c80841090e807b1330e400214b13707019610805e0db07119a0c203714911800917c12307e0ab0ce1420c8027067⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked498 : Irreducible (OMA.S_oeis_a002893.g 498) :=
  irreducible_by_cuts 498 491 cuts498 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts500 : List Cut :=
  [⟨463, 0x1, 0x11a700c12c0a213d1ad14f0c31c619602b01e15613507f1110a50330df13c00614217d00702600d0dd05b17c11e08516e19d0170c01c404c, 0x721b91bf0640c718f09013512a12a1b815618702103f0b60c71a81990e31360c502005f1780d502015a17b11316a0a81960eb0c7028001, 0x231c214e1091360ea00414102e0df05e10c12408d1a105b0dc0510d511f15c09107509114405a13a0351c117a1ca16b15217019101f, 0xd914d1af1810561141030630e41a30a91601360fc14f0ce0820b015a1770a309c1580051a21cb1650c117f0700400eb0c60c51270ff02d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked500 : Irreducible (OMA.S_oeis_a002893.g 500) :=
  irreducible_by_cuts 500 499 cuts500 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts504 : List Cut :=
  [⟨491, 0x1, 0x11520aa18f0c51e71761511ab0341520670ba0ee, 0x8319f1691711e01400881240d61550a2099001, 0x16e02d05d06c1591a419a1e30121bd04a181, 0x6e18315f1b81d4122125044108127164037144⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked504 : Irreducible (OMA.S_oeis_a002893.g 504) :=
  irreducible_by_cuts 504 503 cuts504 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts505 : List Cut :=
  [⟨487, 0x1, 0x10a10c60690a107e12e1ab0361441e311d09d0720ba0df0b305b16a, 0x1bd10606c00f10307706a15116c0df02f0561550850a318f146001, 0xb20c401b03d01a08b19f1b10ca0c710a1b10130330d110216d, 0x1b1df0230260640b60471421960ab1261d901e14d0341df1a4152⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked505 : Irreducible (OMA.S_oeis_a002893.g 505) :=
  irreducible_by_cuts 505 503 cuts505 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts506 : List Cut :=
  [⟨457, 0x1, 0x10e806b0dd0d50e911610019b11218610e1b718b14c0e50b112b0760e90e413416c14e1161421a70750b613518e15f1bf0cc0d81780fa15b0f11430a40101740de0a804104b05b0980b8, 0x1a80c316e0d905118606d07d0ac1501b602f0ec1381130a70360b91aa0210cb1bd0a81031830330b00501170b20b703c15e02307c07503b03f1790210d30100b41250af1ac0f80e1001, 0xc18705c1c101403715517013702c16614c04d04d14603904601904b0631ac19f17604013e1101ac04104200b07a14b10d05c11605d0d002d0e112c00d16a0120cf0b505312317e, 0xea01e01b1760ff0c00340ba0e501716703200706905812100f1a51bf01b06307a0dd1100ad1460da19a14b07008805401f0ff0231140b81bd16c08e00b19601106601717c0100670c8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked506 : Irreducible (OMA.S_oeis_a002893.g 506) :=
  irreducible_by_cuts 506 503 cuts506 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts507 : List Cut :=
  [⟨479, 0x1, 0x108317510b0370150f01db1bb0f515c0bc0760930bd1d40f213611b05e0f517405a1b90ef04e01f05107d, 0x1d210c14819406410f0e813a0700c001307605e1a41830c511b0251a600c0c51cc0e113e04e01715c001, 0xd00f00ed08610202e14a05d03c0281bb03a1b003500e0c91880050501d71a01b812d0611d51551db, 0x1671680f217d04716300a09e12309c0e315508719d05f06a1890d213119f1b401c15915910319f0ca18e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked507 : Irreducible (OMA.S_oeis_a002893.g 507) :=
  irreducible_by_cuts 507 503 cuts507 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts508 : List Cut :=
  [⟨499, 0x110c, 0x118910009d1820720c40980f1, 0xaf11e15005616c00206a001, 0x1c213a1211d2093050045, 0x1a01951010691c402d0de0ab⟩,
   ⟨487, 0x1, 0x118b09f1741371c415e01a1d205912c10408e0500f716015803306e01110d1bc, 0x18418e0950ce0ad1170f603f1d516b18501a0b415103f09a18503601a05c001, 0x530541940380960670cf0a30090851520de01e0610131ae17504c02e115, 0x1170500cf0cd0b90ca16b02c0320ba0d304f02f1ce05a1ae16707a1d718705f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked508 : Irreducible (OMA.S_oeis_a002893.g 508) :=
  irreducible_by_cuts 508 503 cuts508 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts510 : List Cut :=
  [⟨499, 0x1, 0x10f20ba05b1140b31ea11f1a90f0114159, 0x2c05808716f0241ef0930df1ee101001, 0xcf0730e01ec0321c917d02e1a9123, 0x1ad1c31880c110f1611150a31440f90c9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked510 : Irreducible (OMA.S_oeis_a002893.g 510) :=
  irreducible_by_cuts 510 509 cuts510 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts511 : List Cut :=
  [⟨503, 0x1, 0x10800b115c1c903b060154127, 0x10419810c0b303406f177001, 0x12719f15d0740591ec01d, 0x590920641231bc10b1810ec⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked511 : Irreducible (OMA.S_oeis_a002893.g 511) :=
  irreducible_by_cuts 511 509 cuts511 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts513 : List Cut :=
  [⟨487, 0x1, 0x117a0a30220081ad18e0cd0ac06e00a0480420e910607d0b81171891aa1911980a81b91181bc00b, 0x13f17713e15312f0571a91450290471ac02919a12b07f0bc0310d31541de0af00704f01e06d001, 0x1601ba10d14307503512910a12d1aa01c17000607e08200c1881c91291df12104700a02e00e, 0x2915406010c0db0f609216b0ad0e30c300e1140ad1a30bd0a11b31851dd14f1d40f60fd1031c4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked513 : Irreducible (OMA.S_oeis_a002893.g 513) :=
  irreducible_by_cuts 513 509 cuts513 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts515 : List Cut :=
  [⟨503, 0x115307b, 0x11c402c0880f60ee08f0b31d30d107f, 0x11d0e11390a118d1cd10902a033001, 0xeb02e14d1540b21e012d139, 0xf906510f0ad15c00e1c303a0e70a6⟩,
   ⟨499, 0x1, 0x100d0490450a509412214317d0a80dd1d01631dd1aa1c01cb, 0xce18b1061ef02418f05709802401d0d80050830601e6001, 0xd91de03400c1be0241d507a1dd0680be07f0fa04d084, 0x1d11830ea10e16619a13b1af0f60490b40b804406211f1a4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked515 : Irreducible (OMA.S_oeis_a002893.g 515) :=
  irreducible_by_cuts 515 509 cuts515 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts516 : List Cut :=
  [⟨499, 0x119f03d0351a0103, 0x10a31641e00ad1391651ae12c1d110701101e, 0x14905304f0cc02119e1d41d217d109150001, 0x7d15008014119e1ca11818b123070145, 0xa701d1871330041510dc1241df0c90aa119⟩,
   ⟨461, 0x1, 0x10390bd0f402110b1a80b50021a01a407d1300960ca0b311f16910b06316c0e201008118213e0600ed02a0d711611a0c40a60bd06a0320ae13110406d0ff19c1c51111a402d0a302b14715c01b0a006b1571cb, 0x1890941b71c115208b11d15b1b115718115317e16b16d04018e1880f917d04703717511a16a16701f0af18b1ba1071a21b81891c915d1b60710f000305a10302612212a1560650d118c06d1570e1126194001, 0x6a12601b1420ca0c806b05014212814101e0a11600d20080370fa0cd11f11c18907202009609512a1a417712811f15a04a0c817a0b60960991730c81881a41701c31b71360d907603a08217d190055179, 0x15b10e05701b0180141321a114d16b19513d0551641181b40750e70760250811531401b01961ad0590950e015a04015911e12102902e0ef0da0f801f0fe0870be13d0f51660501841c80881371ab16203b046⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked516 : Irreducible (OMA.S_oeis_a002893.g 516) :=
  irreducible_by_cuts 516 509 cuts516 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts517 : List Cut :=
  [⟨503, 0x11c815f, 0x11b703314a16d1d20511b0193067037088096, 0x15814d1d00b90f31d41e81b8109015040001, 0x1860190311131db1081180bb1d01e00ae, 0x1a303413312d0c51d009b0c61b21d219712f⟩,
   ⟨457, 0x1, 0x115904c0b006110c17b0b91be18b0e40aa15717b06a0830670360271b61930810c610305604e0fd12f1770d41a10b20aa0bd18010612303703608615100710e1a80cb0860fe06300101e02000d0f50ad05c05313319b01706506d, 0xd04f0d101c16c0d215d15b14916e00e01b10413b1c20800bf18806e0811571081531b400f1ae1770241111531071b60271880f11c018206607a0d80140d412f1c30770970c41ba07808f08b01c08f0a20be181114081070001, 0xc906d1731aa0421390bf0ee02208717814a1c310c0041af0810780fa07101d18a16d0a30d806401d0fc15702309b1031430b80fb1ba0e11161b217c13e12e0221060f809114a10603b0b716b1b401e18b13e0341660c10a4, 0x1891c814016414e06b17906816511105615b1bc0430ae00d18a07d0450b001b07e0ad0d30520e809805c10617116117708a16a04512918f03c0db16600d14907e02b0561751590020a00c01a30b30f209900307017b1330e8032⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked517 : Irreducible (OMA.S_oeis_a002893.g 517) :=
  irreducible_by_cuts 517 509 cuts517 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts518 : List Cut :=
  [⟨499, 0x10a51e00281c7, 0x103a0e318316d15b1551091ec14c1e515214913b1b70e3, 0x12509b13217e0450d51cb08212e12b1bf1ed08f1b9001, 0x551070870ad1980970c31c60c613e08704b07707e, 0x661e21d70b70df12d0b51070a305e1a40ae1580fd164⟩,
   ⟨509, 0x1, 0x10a208d07f0ad00c1d80e6026109, 0x10304e04519e09419509015b001, 0x7f0ec0bf1770e21bb00b1f1, 0x330bc19c1ed11b1881f501d192⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked518 : Irreducible (OMA.S_oeis_a002893.g 518) :=
  irreducible_by_cuts 518 509 cuts518 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts519 : List Cut :=
  [⟨463, 0x1044180, 0x10b90dd11d0b30601bb0fd1c312811302c06c1c216610815f05f1b500b0c21571ca0640d40380b70d80dc17f08e1970361b10bd1bb04b06b1960e115a03c0e018e14e0211c416b04e02918f1280350550c6, 0x15a0e518a15d01c10d0890821811b305716708f0f90f41b916707514111716e17100d15219f1b413b01f0290bb1660ce10303b0d001c0f90370360f10cc16d05f0eb15c0bc05a0fc0741701680cd116001, 0x500770821200e21600b20c90ff06c0ae10718614a0aa11007f1080ac01601a18c1a104712207a13218a16d1bc0950390ee05a08f0c314f18904808e0e51c90a00a40d70171800d019c09b02b09300b, 0x1b10c306016f1c117012d04d0d80b21ad0450ee0be0320e410b18517f0b90641190501b51620600dd0bd0b80ae18e0780910030b109a1120b619a0c41201ab1740461100d915715819307108401917d182⟩,
   ⟨503, 0x1, 0x100918305d05a13d05311e10516b0151b002415a0ac0931a4, 0x10712b0d007a1d318706a0ce0b71f11311ef06c0c51ee001, 0xd70001091a10c31750ae0fb1a615d14b07509f17e119, 0x10216d0a30ae11f0c11eb04203f0e51c51161c11ec091022⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked519 : Irreducible (OMA.S_oeis_a002893.g 519) :=
  irreducible_by_cuts 519 509 cuts519 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts520 : List Cut :=
  [⟨487, 0x1195, 0x11380771080491111a008b02d1a905611c0d104e1d410c12603d04b11d09b00b1c30980880ca0bd18e1a713b0de0a0018, 0x1d61771ca1780601450d00c71a60060631480400c90ee02714f10901f13a04313609315007104a11814e18b1380af001, 0x951d90040a20460aa06304a19719c1dd1691021980bd18509c17c1b006319a0a20b31710e20ea1190f81c80151e1, 0x19a1920b907008917f04b0af01e04d0420a70511cd12d07b1d01b81cf0861581481e106f0af18909601918617a12511a⟩,
   ⟨491, 0x1, 0x10d108e02a0c41c71570061af0941e21300a71921280e41210c21311040081590020520f01c61e61cc142107, 0xcf0f805e0ec0950ae0ac07e05e08309e1740910591cd1441051ce0c91d50451da1b51941580e414b11a001, 0x261880e311308016a0ba06a0350aa0c213a0980641e113114f0d212511d1351b416c10110116814a182, 0x1070e60d814b1120d71461771421a31330661141300750e111901e1a70100a41400981ca1860d71610a7034⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked520 : Irreducible (OMA.S_oeis_a002893.g 520) :=
  irreducible_by_cuts 520 509 cuts520 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts522 : List Cut :=
  [⟨499, 0x1, 0x103c14301d12417514d0b20af05d01a0fd03700c08c0870541d001c0d114e130126115, 0x19511919d09b1920a305a0071b90800270660ed0721e119f0ee11013917711b1b7001, 0xe710203304c0410410f102911b01f0db1691cc01c1181070dc1e10af0e71d1163, 0x9110b0c817600b07902607d0be0a00790751471d207d19f03d0291540d906a1d3054⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked522 : Irreducible (OMA.S_oeis_a002893.g 522) :=
  irreducible_by_cuts 522 521 cuts522 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts524 : List Cut :=
  [⟨521, 0x1, 0x1012036014, 0x10e1f7001, 0x8a1b8, 0x172085100⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked524 : Irreducible (OMA.S_oeis_a002893.g 524) :=
  irreducible_by_cuts 524 523 cuts524 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts525 : List Cut :=
  [⟨509, 0x1, 0x100317b0660b01530781110e00320900c60ce0aa1550a40fe, 0x16507a05b1320fa10307c10905e14000703a06d08b1fa001, 0x1b41b913d1b00e016b04001c1f905c0f709e0831fa115, 0x1610c31011ec1381841f31f600815f0410ec1850b40b8025⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked525 : Irreducible (OMA.S_oeis_a002893.g 525) :=
  irreducible_by_cuts 525 523 cuts525 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts527 : List Cut :=
  [⟨461, 0x1, 0x119e05705503503308501019b18d1b505013015f05500317b08411b07f14011b14f02619406412a05911418012b1041831760c10e412304505705213003012813211c05104a1980960760a61be08517817a16814f0c10da07a1721351c10d619d1bd003, 0x1006e0150700a30af03516c0d80e91ae14401f0040c20c61c90420121421060850b50ab01115b12d06219b16e0cd0120a505a08915b0b415a12a15018d1720981191161c201103d1ab1cc0481ae12e1180261610111b702d0df1a409108511602f001, 0xc712201b0a70450e804910d0d80040f507103e0410af00509500008802f02d08a1440671a41320a30cd0f817305d0cb1060180241a00f109b0a31040c901213a0ae15d1b009f08e1900c608005e18c09a0061bb0bd06f07703013e0c111201006b, 0x16f0cb11e0b507610912a03616d0c41820380430bc18a0810200f80ca0ce0f11330c803e0170f307c1c90b41890dd07309004211f10f0280ee18910b0a705c13616616c1850360ae09a01704a0f30601b71b41571160150e501d0bb1c60f71770330b3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked527 : Irreducible (OMA.S_oeis_a002893.g 527) :=
  irreducible_by_cuts 527 523 cuts527 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts528 : List Cut :=
  [⟨461, 0x1, 0x10db0011c709c0fd07f0161b206b0841810f603a03d0a209b17414a09a0600080991911110241541950db13f17a1941a006e05112b0a10951711aa0150e21bd07b02505f07d1b719c00a1661050a01720cc18507e06716b16805d1321860a815201706207a, 0xb81bd1411510d304a06f07619d1c01bf1c71be05d11c19d10811315014011d01b1c60a80330d61351220bf16e08c1121c115102308a0b404a02813211e0370110b80340ba0ed0201710fa0451a207f00e0740fe0cc0a202a06411e19c0dd1990100f2001, 0x14f03e1661c70c809a07b0a10bf0d31c00611cc0d70f70b302616106713c10b01408b17917f0c307e0a316f14a0970b70e211912303f01208117e12316f0a117b11e03918f0a90340a101d14d02a00f1be0c912e13204e13f0fa10e00414704b00a1ac, 0xd20c808d16714907714200f1691550d71af17118217d0d01491a71621200c01b71c318d03309116916a15f1721c80b51691bd0630b80800d60ac1cb0e80ac1990101cc0f602405f13800906705f0e41ca0c81a10221a009705013b05603f0150ad07206a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked528 : Irreducible (OMA.S_oeis_a002893.g 528) :=
  irreducible_by_cuts 528 523 cuts528 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts530 : List Cut :=
  [⟨503, 0x1, 0x11c412b1c31ea04011e1230bb16b04311e1231ca02a05815d1831101a11891aa1811e81b300c04a13d, 0x1760f808510f15c06f08203a1771581f006a1eb17908212b08b0a10b401603801d145060122033001, 0x1f412517009e07e0870631be0f91640be07809d13f1281460581840fc0a217e1f00fc1830210e4, 0xeb1db14504b15316200706d10601d0250800400ad1481d017407d06217404a0390230880b006e0e7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked530 : Irreducible (OMA.S_oeis_a002893.g 530) :=
  irreducible_by_cuts 530 523 cuts530 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts531 : List Cut :=
  [⟨521, 0x1, 0x10c80a719804b1ed1d512f12001c142, 0x91330741d70090d70b40ed141001, 0x1411f917b0540730f40971f70a3, 0x1b310502f1cc1111d90a11b20c71f0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked531 : Irreducible (OMA.S_oeis_a002893.g 531) :=
  irreducible_by_cuts 531 523 cuts531 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts532 : List Cut :=
  [⟨509, 0x111914d169, 0x110c1d41d708e06008114d0f80f31d106a0da0d90f715a19b06706a11a0a7, 0x12305b02c1be1b90f21f508911007a09b1d403c11312007b1df0600f1001, 0x18709e1a001b17407d0cd0b40a70e70cc0b604a1a10430d50d7170004, 0x1900a60141cb0120fd1a202304c1e61fa1fa19e1150100670670d0097084⟩,
   ⟨523, 0x1, 0x10a21c61b11d414501a1180831f8, 0x1562061a70811210a20a3169001, 0x710940fd0721820d5108192, 0x17e1ca1ba1620b91ef113064157⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked532 : Irreducible (OMA.S_oeis_a002893.g 532) :=
  irreducible_by_cuts 532 523 cuts532 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts533 : List Cut :=
  [⟨509, 0x101c02f0bd09e0f608a, 0x106a00d18f00813011105b0be0811b611a06000d0f71881a405b099, 0x1fb1bd0861871df0e300109e0020161b502e1e80d916d019193001, 0x1731611eb12208f17e0b814e1d61dc19f0a603b06f0db02e1b3, 0x19c18a0de19109b05309716b1b81d41170851fc1bb1cc0620c5106⟩,
   ⟨523, 0x1, 0x10c807915e0fe0fe1a81b60890c0089, 0xd212014916a0d8174109083143001, 0xcc13a10f03103e1bc0f91ce004, 0x20610a05e1d012c05e1d11f907f040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked533 : Irreducible (OMA.S_oeis_a002893.g 533) :=
  irreducible_by_cuts 533 523 cuts533 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts534 : List Cut :=
  [⟨487, 0x10f713e1981340150eb, 0x11131c30d302106f0980481641db0160960d018f08906007608b00116f1d115e0c30c513a0390881901b018614510808319d06300911f04817006e1e30ce, 0x11518d04e1720cd0260a91d20890a31280cc15c16716e1970600080ec0fb0ff1700910390090cc17605e01e0c302700f1270fb1ba13b0591a00b00d4001, 0x2600414f13a0190d11131e512b1810020aa15e03219019a02f10615d0651be1e61781560271791c804d07112711412d1ae03b0d00ca12a0c7107043, 0x1590731250980551b30981810d30c70b308a1a31270e304012106705a03c1360851951011ae01606003215c06100a0d411303c1af1bf16e15d13517a04a⟩,
   ⟨509, 0x1, 0x10e81cc11612504b1c60cb05c1b31940e31280030f010103410b19204718d0330a31c51a9092, 0x1d50ba15b13d04a08701603b1940691a309902108c1b71f71b10f217b01f0710141ac115001, 0x13e11f0e21930a40131600d70d80270261ab0e115e0950660040a406113706706f1101af, 0x1211600741461460bd0ae07405a14909702a0491be1550cc0bb00d1ed03f12d0d71c90b41e9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked534 : Irreducible (OMA.S_oeis_a002893.g 534) :=
  irreducible_by_cuts 534 523 cuts534 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts535 : List Cut :=
  [⟨503, 0x10130900e21b1, 0x101114a0190ca0320710a11d30a106819d0ed1840aa06e0260ba12b0331e908a1141490550250a70af0cb, 0x12e1f40b40cc0220591c10780e10aa0ed0f204d16e1500460051881240da0ac0691c500e0f61ce1e6001, 0x19c1cb1a412f06a1c20bb1e00f41b21040e11c317e1910b61a81671c501d07a11b10e0fd16910807c, 0x12c17e0f00860e206812e1550650c00860011e91bc1f10121d009217b06517c17407d0920f31cd1531b9⟩,
   ⟨491, 0x1074, 0x113f0e802415e1620111500311570071dd0b108d06d11711007b1460da0e713a1680910890ba09311604116f16f1320b607a07a1cb1d50480b01a50031d504f0a4, 0x5d1120111430c61051cf11a06e0d810a11119417408e06b15912112e17e12404a0b21790c61250bd11d1a00580cd01415214519503c13108b07119417f0ac001, 0x17515105c1ce05f0541720620470840e81530dc0f611416807b0f10970a816304104b18f0840771171880700c312b1d81a51db1e50ea0531711141b10381db, 0x1dd0df00d09d0c018a1da15b07c05009d1820e211c0301780ab18a0710750ef10006b1ca08c1100770b210b0a51bb1761460281290660d212206012c07a079131⟩,
   ⟨499, 0x1, 0x10610ac10e06804e00b15a0ec17702211f04f0b918e14118d0b802014408c1b01e10a91de16d0db0ea0dc18d0010d71410021b801d0f7, 0x1131b604b1bb1c40e40530f603904f1b80951010880c61ad0f703e0bb00614102a03b0d80d50081180570e51021d31bc0a20ff192001, 0x1650041cc15a14605f0ab0bb1a416b0c41ac0d50db03412e0ff1d401d1b917b1dd1c513b1130f812c0700c81e10830b41f11c617c, 0x9c08f09b05418c18306119303002203702d0b713301502012f1371f01350011a010e1ad0d606406b17911c1cd11213601f16014e04d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked535 : Irreducible (OMA.S_oeis_a002893.g 535) :=
  irreducible_by_cuts 535 523 cuts535 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts536 : List Cut :=
  [⟨487, 0x103e, 0x11650830e10ed1ce04710c11009a1911a30cf0a90601e01c60480230021de0e91250151c30681210ef05819902e02814e19f01e1c806413503b0ac1920790f10360560510de145124, 0x41330dc1a016b16f1d808f05013e0af19503a18211d1e00581c008608b02c1e600204a15118900b01906509c0d31921b707f10b15c04f1bd06d0550ae0271e618c1b30d3082001, 0x490ef1451750911900cc0631391dc11410d1c60dc0001bd02813918e1020980d81740f60441c10cd0460f213b1a31c50f81e20ef1511be0791720b51231d20dc0a30090ee0df, 0x400d304813d1c90a41dd0fc1da14a1de0391da12914603b08c05f09d06907606d16419d1c91a803e06e1471ad1c10f71bb0a717c17911b0e80d81be19e0501891371231a11a212a⟩,
   ⟨503, 0x1, 0x10a60e51771c50b612c12c1d71570c80a90db01c11a1341a600b01415d1020a31050530ac1210b301206b1bc1b1078069119, 0x410140cc11414f0b216b1060d402214f14f0d511a1d500810d13f08e1e90b305619f0221940a018f1590b70bd0a5151001, 0x1641661cc07209a19d0100dd17c1151aa05708f0fe0a918216b15914d0fa0f815810711401c1ad1200e71d31d41e01d5, 0x1d91a20cf11c13b09b1720211230d00e21580581800ec00e1a306f03417a1621010481c10051400560080850521741cf1c1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked536 : Irreducible (OMA.S_oeis_a002893.g 536) :=
  irreducible_by_cuts 536 523 cuts536 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts539 : List Cut :=
  [⟨521, 0x1, 0x107f1311680871c718e1fd0970f40821d611720415912604207319f, 0x2010890c40001ee1bc0ce1eb1911361760ab13f0bf0bf0c218a001, 0x13903403315b01d1a70810780bf05907504d0301840820dd022, 0x1c807d1760c30e20be0d10df01b0581d01a51c212000919f0e3052⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked539 : Irreducible (OMA.S_oeis_a002893.g 539) :=
  irreducible_by_cuts 539 523 cuts539 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts540 : List Cut :=
  [⟨503, 0x10c7159, 0x10181770331bd0a804f0b20a506510116b1eb14302a1f61bd18c0d208e1c11e01061af1e61070cf17904b19815b0361de1b00fe077, 0x1ba14e1e91a61cb1a418117711508d0d11b40af0d81d808305a13116f0740190e619307e0190dd0361de03e0421ba0650c91df001, 0x1c519400e04d1b20990f31310c01d31c216f03b1101360ad1f205704f01c1241f203a0731331730bb1f015e07a0ab0320cd02c, 0x2a1e012a1b304816214404517605b1e102b18004b1620b515d0e304f0630731051f508c1940b205612602e1d50e30010f20ed1cd⟩,
   ⟨491, 0x1, 0x117f1bf0be0b41ba0430491461ac12619b17c1d518e01c1450481900c41281a411e0451c30ec10309d05a0610231ce1980101bf02a0a70570340a311306017a17c15219c1531b10ad131, 0x14e0bd10d06c14b18a0980b51d70a91c507010519a1161401930ec08903c08b0aa1330f302d1351571c60e61e80ca1c71c70e21040130cf08d06205b12c0ea03e11601d11a19f06c001, 0x4011b0500d80131a70290da0961a11481651001d009f0761bc1330710161bf1760ee02804910512c0ff16415601006513601e02f0c21e01cb15b1260d119b10d1bc1a804d153007, 0x1b014c07809318601c03e0611180a70d912a1df0b70520170881a40750911291720e403701b1230fc00116503c0280381921e11d10c717d16c04d1d81c108103a1a80560ef1e01181ac⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked540 : Irreducible (OMA.S_oeis_a002893.g 540) :=
  irreducible_by_cuts 540 523 cuts540 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts542 : List Cut :=
  [⟨521, 0x1, 0x11691c501005c0a50fa06c12816a1422071040d00681fb1b208814c03f0ca029, 0x5501818111a05f16d1871b40ab1de11c0290e903b1c00dc0b511908b0a0001, 0x1960051e61910e212b1510d00aa1d01e00fc0501911711c61fb04f02918c, 0x1b904c07914e1ad1760920dd1a304b0f816b0a300114617420608e12e1191ca⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked542 : Irreducible (OMA.S_oeis_a002893.g 542) :=
  irreducible_by_cuts 542 541 cuts542 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts543 : List Cut :=
  [⟨457, 0x1, 0x10a800608e0550bc19d1bd1be05906604d0f30950f011e12200c18e00c1800d014003e10714511010f0c215408e1a80610e410d1b709f0110da0c510b19105b0560d709d0c902b0571601300c10681870951161c61230be0691060ad0531b60e81c40f31000ec12f05c07905717905e1a205c1c112301a01e0ae16203906f06c0f5, 0x390250fc0d81380b50260230b31b11480f518700f08b0c10aa0e603d10410b16e03405f17d1310ef09c13d01418002a1340ea0a409a1480061a903518706a14c07919e12f1a505b18e0da18d10b06b0fd01913204402d08a0510941190eb1530b30221c316a0b502e1200ae1aa0130910580021ab0541c00020300f6155121001, 0x1620ff0b109a06f0c31821461b806702905c02c0760550db0621700871950330ae0a507618117603e18c07c1a30a517010a12d0370281750461aa03913506514c1411be0920df06e0e00030b002906c0651770bf0ac1aa01901a03818c1be02311c0740480590d816b11a12e0ee0d813a08d18212807f01708900705f0bd05c, 0x17f0ba18e19616304e04a0070a40f506b1070b313a1640c712612802617704706e0380c71311631c70c00f618015d0020c21280801090251a20bb0811be0e704714a13f0d107613e0f200914c06411a1630f012f0670540790d20f115a0f60f70d61390da0f314b0f204a18511306a0bd0890bb1be0de07907b13d0a60070aa10f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked543 : Irreducible (OMA.S_oeis_a002893.g 543) :=
  irreducible_by_cuts 543 541 cuts543 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts544 : List Cut :=
  [⟨487, 0x1, 0x10a71061591710a31780ca0ac0fd1e51370f10c612605c1a515611d01c04104311a0bf1500dd1d505b1b219d1851c91a81421830e31ad0531731811681c60030d705114506b0f80611d91bd08b1a01620ad01e05a15b, 0x4d18f0141400b307b09115708909600d1300181980110250dd1720bc0bf00c1c306d05e15510318a0ef19613e0731990800b305a1ca01d1a015701b1af02019610515400006d1a412a0ba1d41b61520c3163140001, 0xfc16d1bc0430a300b0a30910901000560251e612d1c507d19410715e11a0800621af1c213d1da19009d0ee02d18f19108c0191220490391db1bf04409808807f0101120e305801800e1bd1310530ac1111d7009, 0x190c70720c712214817305f0b20f902c0d016d0310b116f17a0b90a504800e13311819a0ad1aa1860b602515d16b18e09312407c11216e1a71da0160dc0350aa0c21de09800b1b501705d03309313c1c417f0be11f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked544 : Irreducible (OMA.S_oeis_a002893.g 544) :=
  irreducible_by_cuts 544 541 cuts544 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts545 : List Cut :=
  [⟨401, 0x1, 0x10a915c18705e0040680b114201014e00802b01a15202a0da0270fa16a0240d210d06e10a04109201915205906e0c51901590a40100f006302416d10613518f11a0e008c06607202c15b01f02f1670890fe14d0ee0d80661000e802514a09b17b14b0d70af03710312b1210831850ab00e0d004610c17a16f00e10a0eb0de0250bc00304b18e1350f10fd06618206b0d90060b613d0f50760db05717710d16c16d05405e0cf0bf17906116014f11801606101208e0cf1420a20e30cb00604b0ca0240b518b06e03a1880bc16e1250a80a30ad0e40c4078085, 0x600800f817d0f609c04e0ab0c903607d12f18b18d02c1290a51360b50ad14011710c0f606217d1011550f302f11a12505c16913016a17d0750a00c60f607916808715110706b1030790e108512008f0f10f80cd0741370730650ef13f0550a00bc18601414707306107a0ee06c0370011680490b30430f416109f18503a18202d0930430380c90bb0fd0900ef0dd00d1281210651181100920a113612a06f02a06116c17c16f04310008710b0690c50321890e909401c08b0630960cd11314304313f0ee17a07103a1260490570ef03f05b0a908f0e8001, 0xc80ee0af1590b804b0e202b13a0570330ab03c01802715809903203f11c09b11615008d02909007a1811410e01240e60ae09c10111c13809f1890bf14512f0f110709007415605703f0f009d00d0f210f13217a10d15707f14717708c14e0f01690b40e607a06009805f18d0950cf0300d415400d07d04e02c0d60210bc09901711306518718b13915c0d50e812e01313714b0fc18b17102e0dd15710412f11a1431270ea09607015109b0240721230ad0f20e70fb12314c0ce13d03d0cb05f09f0cf15e0ac0cf17a02d0b504914404408308b132005, 0x1040d206a05d0581350bb1390f40af03211314302a03b03b1060eb0fc18912f1070a616514f05009a0e700807b0cf01703a0f811306f0c60c30ab17b06515e16d14b0ba0e50d30ff17803e0bb0b906e0400500e202218d00a16a1720820f208f18102004911217901916907d05f1310af04010d11605d1070ac07d0570460e513d13d0fa00a15500e03609811816603a11f1790e00c115e17113210310f02c11f0c20af18618a0f413801a1030610e50b10780de0691410480f419000e0a600104518714005f1780180590c20101610bb17b01818310507f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked545 : Irreducible (OMA.S_oeis_a002893.g 545) :=
  irreducible_by_cuts 545 541 cuts545 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts546 : List Cut :=
  [⟨479, 0x1, 0x11640280150870730f717609b02301d1d808f0f21200ca10b15517b1b11751050b714404a0c90b60fd1ba08c1760fa07e19f1a80b905b00f1d702c1af1a60d70ab0b013905f05718d07a1a40451510a31c010f1a002700b03f09f17e1960ba1630dd12901e, 0x21911cc0c11430490eb1ba1160a40151220ce11a1b309101b1b21af1840410b00fa1cd14114e0771771b009b10e12a03a1b01a906d0781bb0ad0f40231d210e0d419a05d1a808502f0fc1591341270d71b11bd0971cb1a81871791381800960f007b001, 0x11a05913e02505419d13e14117e11d18c0dc13a0851121531271b001a00207715706c02f1981140e30a509b09a1870aa1c611f14703d05b0361071870861ca0391661de0281981ac06614213d1101b51951aa1871a312313901905e0f71621c1167195, 0x16218b0ab09b0571bb07a0f30df1191bb1d106b0d400510e0310cf02f1071c11641170511b500312d1c218d1da02310001a14e1ba1be0bc0a316116c1051351721090dc1c60af0b40040190440f50f708304808b13a0c700b1d503e0581181dc0620020a9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked546 : Irreducible (OMA.S_oeis_a002893.g 546) :=
  irreducible_by_cuts 546 541 cuts546 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts548 : List Cut :=
  [⟨521, 0x1, 0x11a01ac1d615b09e0332020810c108a0410fa1441af04f0670430630e013f04b1d61ca0040801f915e, 0xca1a105302f0df1660b302812f1e31a411200b12f0710f80df11702904005712600910b0b1069001, 0x15b13818f0ca0d61dc10603718e1b01fe0d90f006113412a13320304d0e10c30620150b6186196, 0x11a00815c1e91541720cf0131240a40d00530031b41400e510010009802c0f21bf0ce1d810b128069⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked548 : Irreducible (OMA.S_oeis_a002893.g 548) :=
  irreducible_by_cuts 548 547 cuts548 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts549 : List Cut :=
  [⟨523, 0x1, 0x113218d13c11c0290e51a912d0840fd1800d019b18c1581e51c009112018d0d800b0b711f1fa134, 0x600b81ee15e0341090510ac1aa16e05217103613d0fe0af00a1bb1a204a0260051b60910d9001, 0x1bb1f307d04a0f00c10af0f817e0331fe11720019503918d09b0071271bb1050a1072019057, 0x4318813407900f08c0a40070bd18217319010513803f0cf1cd0d02000b51020291a607c179028⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked549 : Irreducible (OMA.S_oeis_a002893.g 549) :=
  irreducible_by_cuts 549 547 cuts549 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts550 : List Cut :=
  [⟨541, 0x1021, 0x108111106b16a00d1090de0d3, 0x601d609405721908a19c001, 0x20912620f16f1d510d0cc, 0x15017e1bf164087133175118⟩,
   ⟨547, 0x1, 0x1012036014, 0x10e211001, 0x133202, 0xd017e06b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked550 : Irreducible (OMA.S_oeis_a002893.g 550) :=
  irreducible_by_cuts 550 547 cuts550 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts551 : List Cut :=
  [⟨499, 0x1, 0x11a21290330e60c91471be08a1111e21b713c07314217b1e211718508f0031df19c0310f008414c06514d1e40b51261aa06317202415610c1ec10d0211be0a21ba0fb19a18903a10c00411c05b100, 0x1320350e41c907d1b102a09b1ea1a804d0060c90b80d20981ca08800a0991621b21b90bc05911101d1a61431da0690d11490f40931cd1bf08a1500910c717c10306419a1b60131290f4114051001, 0xab1470ac1c414103419d0280de14414e09b0db1c812717712200203312a0eb0140db0a51281a91790e019e07f10e0eb0ab0c808c0711b315e0b118900c1c218d1971641b400a1c71870d9172, 0x5812e01315006f1ca1d913b16316a1641cb1960f102310e0411bf0761631ca1e01bc1ea16503a0110f014812602a17f03202215409f1e60291c00371651971870520180cc0ee1d70a315615800a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked551 : Irreducible (OMA.S_oeis_a002893.g 551) :=
  irreducible_by_cuts 551 547 cuts551 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts552 : List Cut :=
  [⟨443, 0x1, 0x111b0c80080ab11303316f09d02300a0200f016906503a0110d902e10b16d09c1250811620e016005613718a0c60ec1510d506b18f0da1630c60be0d01400020c918a10a1910b40750c513005016809711d00210e1a70be16819109512f0e10950de1a71aa0de07c06119a1841180130a517a0360da0f50bc01714a1841430f618806f0d91140f618107c0c51501180e21470c30531261510b407616419100f0cb0e20a9, 0x9c02e01b06a0be00b0471881540b008f19218c10c1141581ab0720550250cf1b41170f21550230d502903f0e804f1171b70d20300300411b812801f17b1951b10550e905808302e0b30a60b20a50fc0a903f0850f30d913701c09a0e219e07b10e14500001903b0a71910201620ff00b00415b08e05511e0230dc0940a30960e60bb0250b00b109b1451a40eb16b17b05b0710aa1970fa0830ac1190ac0f90950a0001, 0x2c00f10c0e004e0d906d0551831a513011f00809701a1b90c914b18c08e1001361030c80251170330ba0490b70430a60b10db0ff0c119d0d317f1070100ce06e18a0c006a15d19206614207808c1b018c1a613109b05d06118717b1aa1a11560081400830831280a40850cd15a14e10708d13a15c1140fd05611508702d0301a919e04d00c18d15418404b0b41891a30b709c13f17b0c40b014f0f107905106608d, 0x6112a0d41031b20e708e10318117a02401c0d50a21b616b05a00f10308211b01909d1060f702a08f04a1020c314c1900b719b01113713003216f03e09902a02116b0bf01e0331a20181380050350e60e313a12c0690b20420fb13e04519b1920450ab09a0b70c00870dc16702f0ff16615b1a119c09b05c1a815918516109605f0d406e19608505f0d80d01960310eb0861120ea07816e1140320601580b00480bd0c2⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked552 : Irreducible (OMA.S_oeis_a002893.g 552) :=
  irreducible_by_cuts 552 547 cuts552 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts553 : List Cut :=
  [⟨521, 0x1, 0x11e50670790861540ed1ee1f710d1050371fe0081ff1fb18318315006c0750af18c1c71f90401a70430b001f19111e1eb, 0xe42061341891ec1cf0371530751ac0cc1ee17e16d0e20a11ec08312c17c0b419d06118e0551401b712902c097024001, 0x1b418101308020700d15f2040ed0d006106a0af1c00e918b02d17505217613708a1ed19905e1370561f5079177200, 0x1cf10b0961960ef10a1210da0871290481631901681f20d714e1830591800610121ab0550221360800b81ad0f71671e8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked553 : Irreducible (OMA.S_oeis_a002893.g 553) :=
  irreducible_by_cuts 553 547 cuts553 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts554 : List Cut :=
  [⟨463, 0x1, 0x116505301c0ce1a406814701b0dd18d17716315e0fe0f30c51b115b0281881951641b712c13a13300311f15f1b505610d1ad15311917d0ed1a41561900f119c0e015b1881430220eb14b18808711c14303514513811414e0cc15208f0ff12b0cb17801504e15019117a1a706e17606902706d10e1c70ef1950e91a708803215c1320dd1540011b2028, 0x7606d05b0920e51ab02817c03a0300911c71820a704719814602009f10e0b914c0700321c51221ac05b0c80cd0d41260610410fe04b05505216816b0d30fb0d91b001215e1860f80f21061890dc1300aa1401781ad1210181780ae1381321b914c17d05b10b04b01f17003902f19e0b00af1af04e19d1610c40e716d0e60be1c803f09602906a001, 0xdf18f04f1321511630b81bf1ac18007717816203916f0a113701204618b1790180e40880a107102d13116311e0650c206219204016804b1791cb11a09016b0870ec0250760a51640221c019814813405102615904115700f12612a0a40a31c201f1b50420020e215c0170d90650b413c18804e1120c700316414a10c11718113119c1170fd035, 0x1ab06a18e05a19d03b1bf10f18e0ca1421620ee1bb0a21430b80a01341231ba0120160931951250f805c0f90b30350cb15c0210ff03215918f19714311f1be10f0871b715c0290f409d15715a1a703c04f11118104f04516310d03006c1920de1270f90bf1550b803d0cd1161111a60c50710e010e1c81600b613d16410415a18d18917e07b02c09e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked554 : Irreducible (OMA.S_oeis_a002893.g 554) :=
  irreducible_by_cuts 554 547 cuts554 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts555 : List Cut :=
  [⟨503, 0x105e, 0x111c0c80ab15e18012202f0150071721da13607505c0fe0cd16904c01604605c1650a612915c15712210600b1b206e1b10001d308301307706e0351120a71d50320790891eb1d616b1a119705f, 0x7b16d1a81f41340cc0d91e21421d510b0bd0b803102f0f204816c02509411b08c1520b308d0961f60a305d0d919f0b40f701218d06810f1190550170de1b70d71a11100e511d0431df0db001, 0x12a18606005a06c1310f713b1380d71d60ab0360cc0af07a00213e0fc0ea1710301a80861931a30510321260910a119114918c12d1f50441a10df1661ad1751b401312e1e41ee12c1de046, 0x1011e01561dc1d50970f50c101c1f400106c1290fe17f1161f402116312210c09a1a50da04d0100551c01c41bd1111a10a614b0d80740df11516218903c1210c50fc10d01c1240141330b11dd⟩,
   ⟨499, 0x1, 0x111c07401f19e16414c0380610560ef1a50440410080a80ea00e1a901d16f1ea06a1290fc07c1130580c90270fb0970f012d0090d102f0e91e61311e213a0c00da0010740560cb06919106111d1921b11de13b01d, 0x1bc00c01f07a1850560c410918017703a1000300590920161010e415102e1281341150900ef18213009519c1d41a81891b407b02815702814201c13316002406b1051cb0610a315a0dd1d305316c1180c90d7001, 0x18415800a0870e808502f0370a100306d0660110180190070e31190790df00c1e20020ab15413d0c40660690dc0ed1bb13a16009d13a03315c0ed06f02d0260bb09a1e504500619e1d704603113c1970da136, 0xbc0430350120af0301e706004316916213219800519a0fc0e61d41cb0090d502003a01809716102817f12812d18b01a08006b1741ec0510d901715111116f1d80e40311c21240b70500c21f00090b101a0590d7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked555 : Irreducible (OMA.S_oeis_a002893.g 555) :=
  irreducible_by_cuts 555 547 cuts555 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts556 : List Cut :=
  [⟨541, 0x10e41690aa, 0x10de0190ea16407d0f219e0460010ef0c814a, 0xb10ed17920e0de1621340d10b601c13f001, 0x1e60a60981ae09e0cb19d0191c017f08d, 0x7d1471b20281e81d21601af0891101740d2⟩,
   ⟨457, 0x1, 0x119813a08c10f1890450361be0d20c91141b01131601a302104817412014b05507605219d0a602f0760ce0810b710f11102207f09905501b09009b1b31500760340431ae11014d0dc0a40e512906a0751951150d81600ec0b711a1be1400ae1390290d81c70ac0d90be15e0c00a61980ac1530240f907c1451311660391070360f61ac14c0b508118d19404f1a81500411240ef0d0, 0x1140d017f19e0871c714203d0431391600a911101616d14f0060c10f415906019a14b03e1681610ca0690ee1bf11a15f1370610871ac0a80951810820be17b0a30850a303709606f0c107b1b50dd0161250f20790290410bd04901d18c0281a90970c80b602d18f0ad0160f01a812009003a1060f41891531bd1761c608308815e07309e1b10c41bc05e10b0d616c103031001, 0x11e1c406214718714c0af15d1121ab18e19e07117e1720b208d0930e110906e17f19010b1161471c41131840350280c208a09d1860a119b0fe06f01b0e81090b91b41310410bb17b08902c0c50ee07a12e1270200001050920aa05c0e216b0c30b119814a1410850f00a90a90211b00fd1270ea05810d0d30d202316413703803816c0cb0ca1a312704b01210b0730fb01b0f2, 0x19f09c07912002f0b90061881c10b304208403510911e1a81af16e17419016a10318e0840800f910b02b19616107c1511570600cb1ac0d40e601c07918a0631be0300f417416806618503a03501709406c1b21750060af0a217b14d18b07c0b306f0f11361c50191191c30a40710b517a1790d70a21aa01515307e0a80170ad07004101111509115503311e17304f0140ef064106⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked556 : Irreducible (OMA.S_oeis_a002893.g 556) :=
  irreducible_by_cuts 556 547 cuts556 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts558 : List Cut :=
  [⟨547, 0x1, 0x10f20630eb00811c1381e620c14808515d, 0x1ac0aa0d40de1760470281761e3131001, 0x12711804620d21607703a0330c310d, 0x390360ba05210e0690dd19918610d0d1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked558 : Irreducible (OMA.S_oeis_a002893.g 558) :=
  irreducible_by_cuts 558 557 cuts558 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts559 : List Cut :=
  [⟨521, 0x1, 0x111b0f31c902b00e1a81d11fe0550c80a11b60f61091ac1d304d14c0c31411991670d70ec0eb1f51e00a819405d13520207d0d31291f60540c2, 0x140f41740c90a20931d20111d60110e41ce0900331461a51080661611e312e1040771c61610640a308d06605d0970771381fa1c70850ee001, 0x1bf1dc1b411001706d14515a0c61b31bf1ae0f51b70a314e1cc19409c0312030ca00320201f0d712a20716906111b0690fb1e01de0290ca, 0x681051e905f04f1ca0c41fb1550561f307912f0b81ba1b71ce06b0b70d10ba0d81511081c81281111e90860090f50b90250df11b14d0751a3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked559 : Irreducible (OMA.S_oeis_a002893.g 559) :=
  irreducible_by_cuts 559 557 cuts559 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts560 : List Cut :=
  [⟨503, 0x1, 0x11ce0900260dd1ab02e1520ca01518e0fc01b10204f0f41ac15f0ef1760900d701f04e12908a03913c0ee03308f1df1db11900519101410c17307718509f0971b408f0631b10b30130501b70570ed1220520781ad15d, 0x19707407900d0b100e1ee0fd0800fa1550d407208d16b1401f30b60fd1710df0080c10e614f00f1c10cf1b219705809a15e06f0f00990b70250021110b306415e19012e0bc0c60e51c40771de0fb1580ec01c029001, 0x1ab0071860e80810f119102111218601c0331400430360af1e81a018415100806001a0b40b21db0f10f20271870470af1071231110501620611950f810c0d31c015301a0821d216711b18e0881a60d11750a613f, 0x14e02b08d13b0c00f213b1431be04804d01c18010300615c0f01ea07d05d1271bf15d07d08a0530610ea0881ae01f0e513503b1800361a71c11750fa1eb0940fe17d02105a1d501d18d1b80cd1101441e50a400f08b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked560 : Irreducible (OMA.S_oeis_a002893.g 560) :=
  irreducible_by_cuts 560 557 cuts560 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts561 : List Cut :=
  [⟨547, 0x1, 0x11881c80fc1c006a03600a07f0f71061cb12a0770a7, 0xc700c15210002908e0f31151c70e81fb03009b001, 0x3f1cf03213d03915f0f41dd1a52091c60b11d0, 0x1ef1971820c120712b1f71d01d509c14e1da0071e7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked561 : Irreducible (OMA.S_oeis_a002893.g 561) :=
  irreducible_by_cuts 561 557 cuts561 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts562 : List Cut :=
  [⟨521, 0x10a5, 0x104702c0671b500602205708013716a05602d0cf05705c0241f600411f1f018102d09503f00f0d217f0641682060a80d002c0981ef07717f16711e1de, 0x10a1780f60e91f719a1230310060381230b817c02a1b812c0b00100350c10610c21b10c10421f80251a915c13514f1681930eb14b1321ae1341c2001, 0x520e20e20050e30b20c70051720e717302e0a71421031be0f70671e41e21920130b80c81d81ac0371e513e0b40571e70550f90c605e1d91be169, 0x1690db1d810813f0f808018c0531ad1ee08d05419014d0b412f1c71b70c613009a1ee0a107d1891931631050e31010dc0471cf0e408207d16c04118e⟩,
   ⟨557, 0x1, 0x103202b14904f0fc, 0x2a18d0e51fb001, 0x19b0c3030149, 0x5b0b40e90551ec⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked562 : Irreducible (OMA.S_oeis_a002893.g 562) :=
  irreducible_by_cuts 562 557 cuts562 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts564 : List Cut :=
  [⟨557, 0x1, 0x10621a222521112109f05a, 0x22310b18c0c31121cb001, 0xab2042111030500b4, 0x1c21b01f910e12e0721b9⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked564 : Irreducible (OMA.S_oeis_a002893.g 564) :=
  irreducible_by_cuts 564 563 cuts564 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts565 : List Cut :=
  [⟨547, 0x1, 0x10651a61951f209919015d03e1df01b14721305210a14b0471a7208, 0x1850441790a307720c0f400901b0c21cf0e51f221912d1e01be001, 0x450261742071651221390ed20706d04020e14f15618d1e90ac, 0x6a1840601f41ff1d020c02d1bd1561420fa0c20820cb1c82161bc⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked565 : Irreducible (OMA.S_oeis_a002893.g 565) :=
  irreducible_by_cuts 565 563 cuts565 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts566 : List Cut :=
  [⟨547, 0x1, 0x10af1960a317802706e0770510d61e501811c1e818014316412806300a, 0x17703b0060ac0ad1b101d1d31a52080e903d1ab19215918b086174001, 0xaf16808116a12b0a803b0691ad1170a10cc2040be14f1fc12d1db, 0x2071a908d1461b315f0f81a41f216d0e118713620919e09908e1f312a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked566 : Irreducible (OMA.S_oeis_a002893.g 566) :=
  irreducible_by_cuts 566 563 cuts566 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts567 : List Cut :=
  [⟨457, 0x1, 0x11b408219412509913d14615f0a116913b03610716e16719410d17906b1631230f618711511f18a19c14f0ec1871230231091670851511ac0860db16e13002b0b018811e01914c05e0b218008408a0a003d1600fe0dd04205806617018b10a14b05c00611a1a61aa0ac14614a1bc1b914c05601c05d1171251b90940990210d60a10a80ec1790951950ce0dc1c40381520cc01d14e0dc0b718c0c816712e0301c40631211a5, 0x5201116905d0971040f71b601116903b15413f1400730b01530ac07a15405406306f08b0261a010c0b10a40f903c13211a1710450d313a0581b018505d0ce0910ce0c10ec0100000c113d07316d0af0c106911514e11606816517e0d81af0870c90d901c1161140c51310410301281830230fa02d0710d207d1b406a1351400c301f0a317416804f0b205b18a0cb19405d0cf1b00430650530c51481890c20c6137015001, 0x16d1221280a605c0c513704b1761500710b51a314b14b0d300700311907b14e01e16d08018e0d110001b08416c1141350c516309600617d0a602912517e01d0a21340470070711420580a41a214c07503414a15406c07c12513a15811d11805615e1a01300890fd0a10ef0f30bf1840661a314900918019e1331bb15919417913511208e19d15714517216217c0f30001040a819003a1870d80d71230460d40f719514f, 0xe413b0990460651680771ab0b80350170d718800d15f06700f0690870fc17004308b0d307f0d510a15615a1791b50f518411305809915d0f10ac1611091bf07f0760441a707615e05b0130d405b00b1881690e81041351070d20d00e51be0fe0bd1a005f1320a20f81531050b804b0ab04e0190c717c1b41a61141250130a307711c0461380e709905d0e207e0f204904d0a50be10902219b04c01e09f0c114a0ab06b179⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked567 : Irreducible (OMA.S_oeis_a002893.g 567) :=
  irreducible_by_cuts 567 563 cuts567 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts568 : List Cut :=
  [⟨541, 0x1, 0x11780c809705b1c501e0e61c621203707e1f20f313f0421850031cc03021414b2161011c708900f215, 0xe01fa0b91d11a618101b0f310b1720ee0ba1200c11d51b50ec0d61c21930e109e0640352040a5001, 0x1f913e1d51bc16e1381491bf1120cc14e0471dc0f91d11c31341bd0821b711a1570bc21c0ab149, 0x1650871e61b714b07a19a1e506d0ad16a0f00f317c1ab0250bf13a1502010bf19f1bd0721be05017d⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked568 : Irreducible (OMA.S_oeis_a002893.g 568) :=
  irreducible_by_cuts 568 563 cuts568 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts570 : List Cut :=
  [⟨563, 0x1, 0x106218a1230ae0dd0ec036, 0x5900f0d61fd0ca1d1001, 0x19d0aa0e81a20b1192, 0x20c0700000000671d61a6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked570 : Irreducible (OMA.S_oeis_a002893.g 570) :=
  irreducible_by_cuts 570 569 cuts570 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts572 : List Cut :=
  [⟨569, 0x1, 0x1012036014, 0x10e227001, 0x132229, 0xcf0091f1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked572 : Irreducible (OMA.S_oeis_a002893.g 572) :=
  irreducible_by_cuts 572 571 cuts572 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts573 : List Cut :=
  [⟨547, 0x1, 0x11021440c60f615108c0511e906019b1910030a713b0910c60351911bb1621701db12a0331cf1ac, 0x31520d61d503e02c13006719e1e90950e41411d100700519b0291ad01a11d0570fb035121001, 0x1bd07d09402815e1b80d40370d40d70c417200c14f0a018411e0ac1c31cb1e91dd094021167, 0x8c1941f41840f01661eb0782050960961c80f400920905111d00b0f01e010916021a15a0640d8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked573 : Irreducible (OMA.S_oeis_a002893.g 573) :=
  irreducible_by_cuts 573 571 cuts573 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts574 : List Cut :=
  [⟨509, 0x1, 0x11321a20611bb1c91bd17c0ae0c80d818d1d413513e0eb0281af1000ae05f0d10d60f809a0b204f0be0d31b20ba0651ce12502d0f21000e31111590060981bb13819109a19d0ee0d60740ac1670891831451f90190ab1c001815703f03119804f0df, 0x1f603708d14008310a01a0bd1231eb0c010c0ec0370bd0f919601119f1451cb0bc0550891131481e718403f0d50260ad1950c10b719e0801f600c0211e31f003c10905605807214503e0881520fc0861cc09f08406711e0dc10a02c0d50470cb001, 0x13d06116a0240c818709b1651a40351d90361010520d101305401e0721a01701f91301d91dd12b12b11b16d04f0ae12a0ab1b40451b80180cf1a109e1971ac0370de0030cb1f41f604010b0f709c04c0550f31760a512b1a80a30fc1de0d2031, 0x1d19e1051b91a114d15a08b02506c0a00e71e31bb1560711da1021f313814c1830500af0cf06908a0d80690061031ba05d0241cc1360270ff17a07110c1c80140d519e0ca1451300da06404e1161941c80f41e00ef04f1a80a006a0741141c51f3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked574 : Irreducible (OMA.S_oeis_a002893.g 574) :=
  irreducible_by_cuts 574 571 cuts574 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts575 : List Cut :=
  [⟨557, 0x1, 0x105b05a16c0160061021ee0450ed11d1700771ff03d20503e20f01a, 0x21012e1980ac01819522b1a60750120630e81fa04f1d61891d2001, 0x171181131150b12071c70401071cb04212c00703c1e21e5042, 0x13412a02b1d600b1de1121b61d209e06c0c62030fe1ad12118d0db⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked575 : Irreducible (OMA.S_oeis_a002893.g 575) :=
  irreducible_by_cuts 575 571 cuts575 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts576 : List Cut :=
  [⟨487, 0x1, 0x11021c405f1620e313d1461b215418106a0521131a40b30d10431470961d607a03a1dc18805905a0781850e81731430520231991a50171140a01a017815807505413418103203201310505f03a09f0c20030900b01831360050931d711604817b12f18310807000606d0441011761891291e61030f31d30210f11d51871a80840a01d50ff131, 0x1011b618212e02f0b316b08919615a12b16313e11f1820c11d80ff0730a708e0c018c1490000890c51ca1721b014f15a0cb18016f13314805604b1951571530321410af1980e91e21dd1bd0be02a1ba0d70d501514c0b001d07905a0270bf0bd0331d61931cb1511af18203007b08002008903600315208e19316805d00b0af19716f0e5001, 0x4e18003d0930ec08a0700840590be0680411500650360f605b0ce04e15a1600070391aa1081a20a61ae1bf16e17f00d10a0251a818f0f81640520f419a10118f10d0060670280fc1ac0851e61cf05b12f13407b0540f100506800c09c1441131440d90111120530a80cb11b14e02419a0120b60a211d0eb0be10e1d105605b1ae07f04c, 0x11117719814618701406415405107204a0251df1940ac11a0800c409f18b19702001d0ea18719b1740840360430c01411c00eb0e818b00f0551201b407c1390b910417a11508d00a0131a50bb0d40d41ad1bc0e411e03a03a0da0b61db11c16c0b50130660dd1c31c31e40f014705716700f0e90d513718805610d0ef0da1d518c16210a0a8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked576 : Irreducible (OMA.S_oeis_a002893.g 576) :=
  irreducible_by_cuts 576 571 cuts576 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts580 : List Cut :=
  [⟨547, 0x1, 0x121920d05b1e01f21bb18c0820611b21921c60f911410114c1840bd16f1851d91320fb1481421820a81e81211940bc1c205d, 0x14a0d304104a0b705603a0fb03609016607510012504821f1ef2011da1041e11c41de1be0be1d517c12c00f0ff07a00a001, 0x20e21f13711615c01e0c70aa0f404d14f09f1e716614e0fa09d0ea09c1511f00f91981571120011a62091110dc0b11f8, 0x1409b0f813509910216a2041750630130711972051fe18f0fc15f0810871531f805d03801408009f1d61bf0d706c0fc0cd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked580 : Irreducible (OMA.S_oeis_a002893.g 580) :=
  irreducible_by_cuts 580 577 cuts580 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts581 : List Cut :=
  [⟨541, 0x1, 0x11ef1110eb1b21fb09c1b30600340e021004517319106c09612d0581691be1110e112301117121c1650250b50e40540e219917a07c1091451c41960e5, 0x16705920f0e31b502f1b201221909b18a15b1a104407810210519117a1a60cf1e40f001e0430d417806501f07e20e0c70790d31ad1f20200dc02e001, 0x240d62171291981c720019901d1311ad0470f10441b305c1e41d41cd16413700e0d11ad1fd06507c11e0ce13c2041ea1590220830ba1331ae1c3, 0xa80d60fb0eb0621d32071d00d71b300301f0f607b07508f21402f0ce07400d0750340b209c20b11e1db17615003c1d31d817f1231b61900b006c097⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked581 : Irreducible (OMA.S_oeis_a002893.g 581) :=
  irreducible_by_cuts 581 577 cuts581 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts582 : List Cut :=
  [⟨523, 0x1, 0x10a30ab0e72080350330692091e70f10761080d61b31ee14b0281371c90791aa1901340e611e1ca1341a11b41861031b203c1a807615014a1e91160b71ab1561df16e05f0e71980c71e716d0f10a408b06001d0c91df0a80e1, 0xd706d13b04e12803e14b0c706a0661be06813503416a1460d106c04303117d0b800217317a0ba1981861240e21b31ad15b1570df14f02711c1550a60d70f81591de10f0611cc11a0110431ba0e804f0cb1381250f8168001, 0xeb15314311405d19d1b90a70e50870d01941e105a1a11f418d0d206e13112711f1731370d51851a708114704804712f04e0581441791460c004e00f1a609603018a0330c91cd11009a14c0a80521c318612701802c0a5, 0x3f16b1120ff0a20c00030091221241dc1a70cf03114d1ce19713013f1bb01511e0b608313518c1c81581b10470dc2091d817509517515114c0471600db1551de01b0d704c1ec0ae0b409704610406f0ab05c0be0e4024159⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked582 : Irreducible (OMA.S_oeis_a002893.g 582) :=
  irreducible_by_cuts 582 577 cuts582 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts583 : List Cut :=
  [⟨563, 0x1, 0x10ed19821e17b1fd0aa20314e1b403b1e115f16613121611117c0300d1149, 0x21c10b0d119915710f1e113f18e0e21a210309800417e154182018146001, 0x22018213701b19c03811d1c202707e19421411b15003320f1170c613c, 0x13106c15706c21a22817c1241621622230731ab1a50ac1a110401f0d7016⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked583 : Irreducible (OMA.S_oeis_a002893.g 583) :=
  irreducible_by_cuts 583 577 cuts583 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts584 : List Cut :=
  [⟨509, 0x1, 0x10341250de12e12816904c0681b519c1341a710a0f015808717714607a10900a0970fd0061b21010090310930751830f41190de0f41480aa1281531b90ad02d07c00f1900640ea0e91a00fb07419002611514402c1c21a719815d1520190640da0171b90cc1c00f21cd1970d11df1ae025, 0x1910e901904b03e07606f1080e101209d09b1a71461180ca1781050a41ba09e0b704d0500d711905a19f1db08114e0c51220560d109b1741d81aa0c61351f612d1f61ec09d0c906a01c1c41b11030140a30cc0510c41ca00815f1e107a0981ee1f40c10ba0551a705210705f1771c9001, 0x940571671ce0d803f0861bf0a51030e80f51c51cc0b104108300103a06d0440b808f1fa19009703d1c61f70f516b16a1f304c1c40280b718713309815d13e08513418408f02418c0be1b203d15a0f70c80d813415f1be1dc1d51bc0e819e04f19908c1f101d0721ca0700670a21d3, 0xf50b211a18d11a13e06d0ec19c12f1d21300391470530cf06a1dd0e50a10cb11e09b04403c0f70b20e11830f71ab1b81960f71d113e0d11de0c402e13e18e1e50f61e509a0e30841781a305200902f0cd1b11b11c306b19e1071cb16909a1180e71981ea0490b91740bc0f81a1194144⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked584 : Irreducible (OMA.S_oeis_a002893.g 584) :=
  irreducible_by_cuts 584 577 cuts584 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts585 : List Cut :=
  [⟨563, 0x1, 0x119517e17822d0d30a90801181f00130dc21611a0681b016813d0d223112f027228, 0x10b1d61511f81d811121a0ee19316f1ee22e15107d18f22f08e1cc1c617509e001, 0x11e1a509b1010a316723020112f0d119a20a1e60391f70931a90531d818e160, 0x16f20f0f301e0431a91870dd2112210f31252130d41060d61360a21b81d11bd03b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked585 : Irreducible (OMA.S_oeis_a002893.g 585) :=
  irreducible_by_cuts 585 577 cuts585 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts586 : List Cut :=
  [⟨509, 0x1, 0x109704311f1961ce07d1e11080da07616b0a40ba1bc1220d604a1fc0691370571320a708a0e60f21100741b81370511b30de0b11750e105f0200230710a701019b1ca1aa19d0101b10251ac16d00e0891c30421261551be0051450e912a13f0920bb0be1e70b80e31c90630dd1ad1591f217a13b, 0x1d30c01f71d21cf1711eb1ae0070860e61850d00b91c71690b30a20301e60300cd09f17c1b616e08e12513515010916114211408c17c0460490bf1bf0b31bd0b31df0220d70ad13d18e13717c0180f70df0251a00b409900c16405810517f06c0161101e10ac10c13803004c13d015152166001, 0x1be01a1431961480741b51891da14406e09718b14f18f1861d50ad16910b02903203a15901f14d0821f010315c0221d41c002d10e13512b0ca16d1880f314705a0291e701803719a0b706809011d0a31250a508001706009e0d60d10350e015102510804d1931d11330e61de15e02a05f1ed, 0xd80be13602e19502818514116307d14b0081e40da05a0071f11781af05e15007d01103f0e509e1400fc01d07e1081ef0a304700a19e19113c0e10a906014200114a1241c61c61770e315b02f06d0831850e41dc1a71940cd1511320a91051da1420de17919e08c0c11f20ae03003a05b0bc0ff⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked586 : Irreducible (OMA.S_oeis_a002893.g 586) :=
  irreducible_by_cuts 586 577 cuts586 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts588 : List Cut :=
  [⟨557, 0x1, 0x10fb0611560a81d30740720e312a0c41451261bc0d20b304316302707b1a40d206a0de1b501c17811f08308b0b51e2, 0x1c015b07b13520514c00f1330282282251a305906621b1f217c0730b221d06815e17210a0e216920a1ad208132001, 0x1302000f709c0f91a31de0911341ad16210e12c0f622a0640ba1c02120f50270a212b11b0b00f615922208e1d7, 0x13403c1930100e01b51110f300411d1b922100c0f00d61c01a416f0020580e21d402c0c11791d61d52200681af0fd⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked588 : Irreducible (OMA.S_oeis_a002893.g 588) :=
  irreducible_by_cuts 588 587 cuts588 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts589 : List Cut :=
  [⟨509, 0x1, 0x104b0e40b312415902510304215c0c70f916e16203d1551150e60461a40c212715d16d09f0ab1d418919617a00715f0aa12e0821881191f512d0ce1e806807414315216109f1d201b1210391421e30b01dc0a70bd13c05f17807c0201f908d16e0d804413d0cc1070a417810d1fc0da1ed0970931d7080026, 0x19b0640df0351c904f0660bc0b01da1e81fa0320130cb19c0b208f02513310c0031d002719c04a0630a301c0960990d11c50a01f01510aa16303811d0840b010d1d017e08610d0ef0681e00300ce0bc1db1f806f13e0ce0b409400003a16e00c1431d41101860f212b06008a1530800dc1620041331b2001, 0x15e0051d40e50781531130851760111a617a0eb15503e19105504e04b1c717e03508e1c21be05418803e1531b00d014c1f40110b213513c0fd0f41b60f807a1c91cf07e0a61ce01213a1320920bc1e40521d71be07613105d16b1be15c0b31bd1f719218307009d1c90f604c0801210661ea0aa016138, 0xcd0ed0950130fe11f1dc19912c0ee02402b1181f50781380a61141000aa11d01d0491861dc0c30dd12d0641ea0ee1c814f1db0fd1e219c18201604b0f316d0081020340b515f1911840e51cf00f1860770b605b1f31c90f018010c0c703011e1f31841791550ed0500680d31c51cd08817d1280c702b05e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked589 : Irreducible (OMA.S_oeis_a002893.g 589) :=
  irreducible_by_cuts 589 587 cuts589 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts590 : List Cut :=
  [⟨491, 0x1, 0x11c51080ef09905215b05911e02707a09709f1731350701e51db09200910b1031b815915f0451701331981170321551161c314202e10b14615f06318b06818c1b71640390d90ba03208a19904d03b08609c0210420470dd0f515502813b18e0b61db13b17c0e20fe1d51cf15610f12b0740c005101019f0c710b0121c806e0d50aa0e50170f11770761d90600331c2044075129043, 0x7505408208b05a1c20631920c51d209d1960f30e60de03501d0300a500417915f18c0cb11613f15214308c0ba1221571b718c1cf11e03e01206e01a0321df0b504e0e612f1b10611ca08a0490221120ef1001ad1190161251ac13310b08209703f1bf0cd1a00c206518016000110503b0590ca14b14803d18b17a07f13e16a1e11831580c11491a01151db13d0410c70c6026001, 0x4502c1bd17009f1711a40560071c51b50341c11d90fe04105203111e1d504e0380cf1710ff04817b18c06919b03919f01304f0651251a01c51630cc1d811a15c1661df1160661e40a90c203905c01f0490f114005e1c01c00c81391b50fb1530260fe02b13d0b506c0c200c1e816e1b514911c19c0d71380b808015f02c0a700908f05508710c12b17515014d0341d010f049, 0x1460c70870250c20510481c60bb0461de0251bc0601dc00911309b06f1610211440040a01b31d110b1bf09a13f01100516f0a01571c907612316807912a1610e50b61ad1a012c11412900418a0d91d80b80491130cf1431211640a51d61930dd15a0261211410120f51d412118f0090c617f1950bd1301b21d41060f20be14506c1151b118b1c91bb19a1080df18e07806e1d51ad⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked590 : Irreducible (OMA.S_oeis_a002893.g 590) :=
  irreducible_by_cuts 590 587 cuts590 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts591 : List Cut :=
  [⟨563, 0x1, 0x11ba1a214d1490b31c610b0fb1df14506f1211610570f60be1a30c219414300d0080a716007000c07f015, 0x21d10411a17d2000571be00902b21718a0dd1210d20fe0820ad2011c80ab05b2260dd21b0d6094079001, 0x830d705701102a02e09818d2291cf0461b40aa0d61180be1471341c90410001200ff05616819a072, 0x61250c51ad0bb22217d1050b90281971650c721e1071ee18a15701e0cb01d21f2110ea12e02d0a61f8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked591 : Irreducible (OMA.S_oeis_a002893.g 591) :=
  irreducible_by_cuts 591 587 cuts591 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts592 : List Cut :=
  [⟨563, 0x1, 0x122c18402a1b80be1061f415f0580631e11160cb07310106a11d00d1a91580fa1e214010a1010b70640d01b0, 0x14e1d40ba11511a0241441aa14e09503015b0280d21f11271d50a00ff0ce16b0e205e09e1291f30e0007001, 0x1100f50ba1490611bd21d14c11e1181131541ff0eb1c712d18607820a2312290ed16a1301781091b8072, 0x17a19e1a614c05804419e07f05f0610321251b81db0c90610bf20008e1650a61b11b00af14e1990501130db⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked592 : Irreducible (OMA.S_oeis_a002893.g 592) :=
  irreducible_by_cuts 592 587 cuts592 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts594 : List Cut :=
  [⟨577, 0x1, 0x10010c01a520c09b15e0e71df14f01e0a302409c1f91b0201072, 0x22a22222812201820104221c11806810807410021b182240001, 0x14613b14c20c03903708e0b40922280b518523b0b91a71ff, 0x3906122410001813707f0ca15e1b917722112715502e0530df⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked594 : Irreducible (OMA.S_oeis_a002893.g 594) :=
  irreducible_by_cuts 594 593 cuts594 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts595 : List Cut :=
  [⟨571, 0x1, 0x100a1001bb0d606b09a2130c52300dc0811880911fc02c20719b04f0d212d13e07a2311d4, 0x3b1131210f90e71ef1f701307e17603b0dd1eb0c502518912e2241bb2120fb19f231001, 0xe60990f114805522611b14a1990f20f60f60e42180fc1762251561cd18101d12c11b, 0x1de0f322d1ef10f0a917f13907801c0e82260ec2061bc0c80100cc08c1f21f01391cd06e⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked595 : Irreducible (OMA.S_oeis_a002893.g 595) :=
  irreducible_by_cuts 595 593 cuts595 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts596 : List Cut :=
  [⟨571, 0x1, 0x106c1952280c91a112f17610a1db0a716400722a17511315a1b41a913b06604a0a11b40941e7, 0xe40cb1671630410fe1f61c821c1d50791db1a018e15e10e1591d620e22c1c403219a1cf001, 0x1aa1251f308712a1df02419a2001b62320ee2051521080152071c21dc20417d1030f0220, 0x1cf0fa1a71f00910091351e706f13002d2351570ca0c220814e06102f2021e60dd1c00f706b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked596 : Irreducible (OMA.S_oeis_a002893.g 596) :=
  irreducible_by_cuts 596 593 cuts596 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts597 : List Cut :=
  [⟨571, 0x1, 0x10d21ff14d22115819f18019e22214505a1b01f71f201f0c018c18106800c1a905d08a1cb13c1f9, 0xc71691ae1151351f61101e210504b19117a1550b71342091d40e913805916706f0d30c1169001, 0x14417610308b1f717821b1f215e1da07f0080100d414212617714a0a01590a517b1c1053114, 0x1440fb2070e620b2260a419f03c22c09e1a51db0ea0e113b2390041c80921bf0ef1f81ac13905b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked597 : Irreducible (OMA.S_oeis_a002893.g 597) :=
  irreducible_by_cuts 597 593 cuts597 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts598 : List Cut :=
  [⟨571, 0x1, 0x113c14c16707d1821a206a0811741de0760d418411110818d00902707203e0b810c04e0401eb1a50b9, 0x20c16b1171c61a50d115e17e15d13c1481fb09d1652261660fc0a700a01e1ec0341ee00e0aa0ff001, 0xc20122230921291cc1561081541b105a0340b212c1341170412242251620e31eb0710e10c3234, 0x9122010d1271311092011c20b71591980992330fd1ab1be15c07112419d09913915f02f0f518c1d5⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked598 : Irreducible (OMA.S_oeis_a002893.g 598) :=
  irreducible_by_cuts 598 593 cuts598 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)

private def cuts600 : List Cut :=
  [⟨587, 0x1, 0x115206e21a1d51b914b1331fe22c11508822e086, 0x1680e90b620212f0720072461e80091000f9001, 0x731d516214b06f05605a1420f70b419e0c8, 0x4d1a523d11d07e0090820e30f300720703e008⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked600 : Irreducible (OMA.S_oeis_a002893.g 600) :=
  irreducible_by_cuts 600 599 cuts600 (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel)


theorem range_irreducible (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 600) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  interval_cases n
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 307) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked308
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_103 0
  · exact checked310
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 311) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked312
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 313) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked314
  · exact checked315
  · exact checked316
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 317) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked318
  · exact checked319
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329
  · exact checked330
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 331) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked332
  · exact checked333
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 167) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 167, (10 : ZMod 167) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked335
  · exact checked336
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 337) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked338
  · exact checked339
  · exact checked340
  · exact checked341
  · exact checked342
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 7) (by norm_num) (by decide) (by decide +kernel) 2
  · exact checked344
  · exact checked345
  · exact checked346
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 347) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked348
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 349) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked350
  · exact checked351
  · exact checked352
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 353) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 179) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 179, (10 : ZMod 179) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 359) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked360
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 19) (by norm_num) (by decide) (by decide +kernel) 1
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 181) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 181, (10 : ZMod 181) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_11 1
  · exact checked364
  · exact checked365
  · exact checked366
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 367) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371
  · exact checked372
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 373) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked374
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 379) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked380
  · exact checked381
  · exact checked382
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 383) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked384
  · exact checked385
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 193) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 193, (10 : ZMod 193) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked387
  · exact checked388
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 389) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked390
  · exact checked391
  · exact checked392
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_131 0
  · exact checked394
  · exact checked395
  · exact checked396
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 397) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked398
  · exact checked399
  · exact checked400
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 401) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked402
  · exact checked403
  · exact checked404
  · exact checked405
  · exact checked406
  · exact checked407
  · exact checked408
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 409) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked410
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_137 0
  · exact checked412
  · exact checked413
  · exact checked414
  · exact checked415
  · exact checked416
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_139 0
  · exact checked418
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 419) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked420
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 421) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 211) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 211, (10 : ZMod 211) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked423
  · exact checked424
  · exact checked425
  · exact checked426
  · exact checked427
  · exact checked428
  · exact checked429
  · exact checked430
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 431) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked432
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 433) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked434
  · exact checked435
  · exact checked436
  · exact checked437
  · exact checked438
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 439) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked440
  · exact checked441
  · exact checked442
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 443) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked444
  · exact checked445
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 223) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 223, (10 : ZMod 223) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_149 0
  · exact checked448
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 449) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked450
  · exact checked451
  · exact checked452
  · exact checked453
  · exact checked454
  · exact checked455
  · exact checked456
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 457) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 229) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 229, (10 : ZMod 229) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked459
  · exact checked460
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 461) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked462
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 463) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked464
  · exact checked465
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 233) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 233, (10 : ZMod 233) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 467) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked468
  · exact checked469
  · exact checked470
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_157 0
  · exact checked472
  · exact checked473
  · exact checked474
  · exact checked475
  · exact checked476
  · exact checked477
  · exact checked478
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 479) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked480
  · exact checked481
  · exact checked482
  · exact checked483
  · exact checked484
  · exact checked485
  · exact checked486
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 487) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked488
  · exact checked489
  · exact checked490
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 491) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked492
  · exact checked493
  · exact checked494
  · exact checked495
  · exact checked496
  · exact checked497
  · exact checked498
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 499) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked500
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_167 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 251) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 251, (10 : ZMod 251) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 503) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked504
  · exact checked505
  · exact checked506
  · exact checked507
  · exact checked508
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 509) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked510
  · exact checked511
  · exact OMA.R_oeis_a002893_R1.PrimePower.barrucand_irreducible_two_pow 9
  · exact checked513
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 257) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 257, (10 : ZMod 257) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked515
  · exact checked516
  · exact checked517
  · exact checked518
  · exact checked519
  · exact checked520
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 521) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked522
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 523) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked524
  · exact checked525
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 263) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 263, (10 : ZMod 263) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked527
  · exact checked528
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 23) (by norm_num) (by decide) (by decide +kernel) 1
  · exact checked530
  · exact checked531
  · exact checked532
  · exact checked533
  · exact checked534
  · exact checked535
  · exact checked536
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_179 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 269) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 269, (10 : ZMod 269) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked539
  · exact checked540
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 541) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked542
  · exact checked543
  · exact checked544
  · exact checked545
  · exact checked546
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 547) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked548
  · exact checked549
  · exact checked550
  · exact checked551
  · exact checked552
  · exact checked553
  · exact checked554
  · exact checked555
  · exact checked556
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 557) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked558
  · exact checked559
  · exact checked560
  · exact checked561
  · exact checked562
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 563) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked564
  · exact checked565
  · exact checked566
  · exact checked567
  · exact checked568
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 569) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked570
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 571) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked572
  · exact checked573
  · exact checked574
  · exact checked575
  · exact checked576
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 577) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 17) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 17, (10 : ZMod 17) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 1
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_193 0
  · exact checked580
  · exact checked581
  · exact checked582
  · exact checked583
  · exact checked584
  · exact checked585
  · exact checked586
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 587) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked588
  · exact checked589
  · exact checked590
  · exact checked591
  · exact checked592
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 593) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked594
  · exact checked595
  · exact checked596
  · exact checked597
  · exact checked598
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 599) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked600

end Barrucand600

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi _ _ _
  exact Barrucand600.range_irreducible n hlo hhi
