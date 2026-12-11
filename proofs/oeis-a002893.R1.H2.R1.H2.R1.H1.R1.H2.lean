import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Sun's Barrucand polynomial in degrees 151 through 300

This proves the upper finite interval in the reduction by @1-13rm0d of
Zhi-Wei Sun's irreducibility conjecture (OEIS A002893). For the monic reciprocal
F, a prime p with F = (X+2)^p R modulo p and p² ∤ F(-2) forces each monic
integral factor of degree < p to divide R modulo p. A second prime rules out
all possible small-factor degrees by Bézout identities with Frobenius powers.
The prime-power, twice-prime-power and cubic cases use the host reductions.

The packed polynomial arithmetic and reciprocal transfer are adapted from
@sashaMSU, https://github.com/lefttosolve2/open-math-agents/pull/246631
(Apache-2.0). Earlier families, including shifted primes, are recorded at
https://mathematics.distributed.systems/problems/open-arithmetic-galois-domb.html.
-/

open Polynomial
namespace Barrucand300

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

private def combination : Coeffs → List Coeffs → Coeffs
  | c :: cs, b :: bs => add 0 (scale 0 c b) (combination cs bs)
  | _, _ => []

private def packedCombinationValue (base : ℕ) (a : Coeffs) (basis : List Coeffs) : ℕ :=
  (List.zipWith (fun c b => c * Nat.ofDigits base b) a basis).sum

private theorem ofDigits_combination (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    Nat.ofDigits base (combination a basis) = packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [combination, packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [combination, packedCombinationValue]
    | cons b bs => simp [combination, packedCombinationValue, ih, ofDigits_add, ofDigits_scale]

/-- Certificate coefficients are stored as digits in base 4096, least significant first. -/
private def decode (packed : ℕ) : Coeffs := Nat.digits 4096 packed

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]

private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

/-- Reuse the integer encodings of the basis throughout the Frobenius orbit. -/
private def encodeBasis (basis : List Coeffs) : ℕ × List ℕ :=
  let base := 4096 * (basis.map List.sum).sum + 2
  (base, basis.map (Nat.ofDigits base))

private def applyPackedBasis (p : ℕ) (a : Coeffs) (basis : ℕ × List ℕ) : Coeffs :=
  (Nat.digits basis.1 ((List.zipWith (· * ·) a basis.2).sum)).map (· % p)

private theorem packed_weight_le (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    packedCombinationValue 1 a basis ≤ 4096 * (basis.map List.sum).sum := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [packedCombinationValue]
    | cons b bs =>
      have hc : c ≤ 4096 := (h c List.mem_cons_self).le
      have ht := ih bs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [packedCombinationValue, List.zipWith_cons_cons, List.sum_cons, List.map_cons,
        Nat.ofDigits_one] at ht ⊢
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right b.sum hc) ht

private theorem packed_zip_sum (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    (List.zipWith (· * ·) a (basis.map (Nat.ofDigits base))).sum =
      packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih => cases basis <;> simp [packedCombinationValue, ih]

private theorem applyPackedBasis_sound (p : ℕ) (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    poly p (applyPackedBasis p a (encodeBasis basis)) = poly p (combination a basis) := by
  let base := 4096 * (basis.map List.sum).sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (combination a basis).sum ≤ 4096 * (basis.map List.sum).sum := by
    rw [← Nat.ofDigits_one, ofDigits_combination]
    exact packed_weight_le a basis h
  simp only [applyPackedBasis, encodeBasis, poly_modCoeffs, packed_zip_sum]
  exact poly_eq_of_encoding p hb (fun _ hx => Nat.digits_lt_base hb hx)
    (fun x hx => by
      have hle := List.le_sum_of_mem hx
      dsimp [base]
      omega)
    (by rw [Nat.ofDigits_digits, ofDigits_combination])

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem frobenius_transport {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ p) = AdjoinRoot.mk f b) :
    (AdjoinRoot.mk f a) ^ p = aeval (AdjoinRoot.mk f b) a := by
  rw [← map_pow, ← ZMod.expand_card, Polynomial.expand_eq_comp_X_pow, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_comp, AdjoinRoot.aeval_eq, h]

private theorem poly_negX {p : ℕ} [Fact p.Prime] : poly p [0, p - 1] = -X := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp [poly, Nat.cast_sub hp]

/-- Cancels the high coefficient when `inverse` inverts the leading coefficient of `b`.
Soundness only needs the fact that the step adds a multiple of `b`. -/
private def subtractLead (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  let coefficient := p - a.getLastD 0 * inverse % p
  trim (add p a (List.replicate (a.length - b.length) 0 ++ scale p coefficient b))

private def reduce (p : ℕ) (b : Coeffs) (inverse : ℕ) : ℕ → Coeffs → Coeffs
  | 0, a => a
  | fuel + 1, a =>
    if a.length < b.length then a else
      reduce p b inverse fuel (subtractLead p b inverse a)

private def rem (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  reduce p b inverse a.length (trim a)

private theorem reduce_sound (p : ℕ) (b : Coeffs) (inverse fuel : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (reduce p b inverse fuel a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    unfold reduce
    split
    · rfl
    · rw [ih]
      simp [subtractLead, poly_trim, poly_add, poly_scale, poly_shift,
        AdjoinRoot.mk_self]

private theorem rem_sound (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (rem p b inverse a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  rw [rem, reduce_sound, poly_trim]


private def iterBasis (next : Coeffs → Coeffs) : ℕ → Coeffs → List Coeffs
  | 0, _ => []
  | n + 1, a => a :: iterBasis next n (next a)

@[simp] private theorem iterBasis_length (next : Coeffs → Coeffs) (n : ℕ) (a : Coeffs) :
    (iterBasis next n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [iterBasis, ih]

private theorem iterBasis_sound (p : ℕ) (f a c x : Coeffs) (next : Coeffs → Coeffs) (n : ℕ)
    (hnext : ∀ v, AdjoinRoot.mk (poly p f) (poly p (next v)) =
      AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p x))
    (hn : a.length ≤ n) :
    AdjoinRoot.mk (poly p f) (poly p (combination a (iterBasis next n c))) =
      AdjoinRoot.mk (poly p f) (poly p c) *
      aeval (AdjoinRoot.mk (poly p f) (poly p x)) (poly p a) := by
  induction a generalizing c n with
  | nil => simp [poly, combination]
  | cons d ds ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [iterBasis, combination, poly_add_raw, poly_scale_raw, poly, map_add, map_mul,
        aeval_C, aeval_X]
      rw [ih _ _ (by simpa using hn), hnext]
      simp only [map_natCast]
      ring

private def reductionBasis (p n : ℕ) (f : Coeffs) : List Coeffs :=
  iterBasis (fun a => rem p f 1 (0 :: a)) (2 * n + 1) [1]

private def multiplyMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a b : Coeffs) : Coeffs :=
  let product := packedMul p a b
  if product.length ≤ 2 * n + 1 then trim (applyPackedBasis p product basis)
  else rem p f 1 product

private theorem map_modCoeffs_small {p : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (a : Coeffs) :
    ∀ c ∈ a.map (· % p), c < 4096 := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  exact (Nat.mod_lt d hp).trans_le hpbound

private theorem multiplyMod_sound {p n : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (f a b : Coeffs) :
    AdjoinRoot.mk (poly p f)
        (poly p (multiplyMod p n f (encodeBasis (reductionBasis p n f)) a b)) =
      AdjoinRoot.mk (poly p f) (poly p a) * AdjoinRoot.mk (poly p f) (poly p b) := by
  unfold multiplyMod
  dsimp only
  split
  · rename_i hlen
    have hstep (v : Coeffs) : AdjoinRoot.mk (poly p f) (poly p (rem p f 1 (0 :: v))) =
        AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p [0, 1]) := by
      rw [rem_sound, poly, Nat.cast_zero, map_zero, zero_add, poly_X, map_mul, mul_comm]
    have hsmall : ∀ c ∈ packedMul p a b, c < 4096 := by
      intro c hc
      unfold packedMul at hc
      exact map_modCoeffs_small hp hpbound _ c hc
    rw [poly_trim, applyPackedBasis_sound _ _ _ hsmall,
      reductionBasis, iterBasis_sound p f _ [1] [0, 1] _ _ hstep hlen,
      poly_one, map_one, one_mul, poly_X]
    change aeval (AdjoinRoot.root (poly p f)) (poly p (packedMul p a b)) = _
    rw [AdjoinRoot.aeval_eq, packedMul_sound, map_mul]
  · rw [rem_sound, packedMul_sound, map_mul]

private def powMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a : Coeffs) : ℕ → Coeffs :=
  Nat.binaryRec [1] fun b _ r =>
    let square := multiplyMod p n f basis r r
    if b then multiplyMod p n f basis square a else square

private theorem powMod_sound (p n : ℕ) (hp : 0 < p) (hpbound : p ≤ 4096) (f a : Coeffs) (e : ℕ) :
    AdjoinRoot.mk (poly p f)
        (poly p (powMod p n f (encodeBasis (reductionBasis p n f)) a e)) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod, poly_one]
  | bit b e hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b e (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [multiplyMod_sound hp hpbound, ih, mul_comm 2 e, pow_mul, pow_two]
    · simp only [Nat.bit_true, if_true]
      rw [multiplyMod_sound hp hpbound, multiplyMod_sound hp hpbound, ih,
        mul_comm 2 e, pow_succ, pow_mul, pow_two]

private def sunCoefficients (n p : ℕ) : Coeffs :=
  (List.range (n + 1)).map fun i =>
    (Nat.fast_choose n (n - i) ^ 2 * Nat.fast_choose (2 * (n - i)) (n - i)) % p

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
    (reversePolynomial n).map (Int.castRingHom (ZMod p)) = poly p (sunCoefficients n p) := by
  ext i
  rw [coeff_map, reverse_coeff, poly_coeff]
  by_cases hi : i ≤ n
  · simp [sunCoefficients, List.getD_eq_getElem?_getD, hi,
      ZMod.natCast_mod, coefficient, Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [sunCoefficients, List.getD_eq_getElem?_getD, hlt, hi]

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


private theorem digits_coeff (a : Coeffs) (i : ℕ) :
    (Nat.ofDigits (X : ℤ[X]) a).coeff i = (a.getD i 0 : ℤ) := by
  induction a generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih => cases i <;> simp [Nat.ofDigits, coeff_X_mul, ih]

private theorem reverse_digits (n : ℕ) :
    reversePolynomial n = Nat.ofDigits (X : ℤ[X]) (sunCoefficients n 0) := by
  ext i
  rw [reverse_coeff, digits_coeff]
  by_cases hi : i ≤ n
  · simp [sunCoefficients, List.getD_eq_getElem?_getD, hi, coefficient,
      Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [sunCoefficients, List.getD_eq_getElem?_getD, hlt, hi]

private theorem eval_digits (x : ℤ) (a : Coeffs) :
    (Nat.ofDigits (X : ℤ[X]) a).eval x = Nat.ofDigits x a := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih => simp [Nat.ofDigits, ih]

private def shiftGood (n p : ℕ) : Bool :=
  let r := sunCoefficients (n - p) p
  (sunCoefficients n p == add p (scale p 2 r) (List.replicate p 0 ++ r)) &&
    decide (¬ (p : ℤ) ^ 2 ∣ Nat.ofDigits (-2 : ℤ) (sunCoefficients n 0))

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

private def sieve (p m : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) :
    List (ℕ × ℕ) → Coeffs → Bool
  | [], _ => true
  | w :: ws, a =>
    let b := powMod p m f basis a p
    checkBezout p f (add p b [0, p-1]) w && sieve p m f basis ws b

private theorem sieve_sound {p m k : ℕ} [Fact p.Prime] {a f : Coeffs} {ws : List (ℕ × ℕ)}
    (hp : p ≤ 4096)
    (ha : AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) = AdjoinRoot.mk (poly p f) (poly p a))
    (h : sieve p m f (encodeBasis (reductionBasis p m f)) ws a = true) :
    ∀ d : ℕ, k < d → d ≤ k + ws.length → IsCoprime (poly p f) (X^(p^d)-X) := by
  induction ws generalizing k a with
  | nil =>
    intro d hlt hle
    simp only [List.length_nil, Nat.add_zero] at hle
    omega
  | cons w ws ih =>
    simp only [sieve, Bool.and_eq_true] at h
    obtain ⟨hw, hs⟩ := h
    let b := powMod p m f (encodeBasis (reductionBasis p m f)) a p
    have hb : AdjoinRoot.mk (poly p f) (X ^ (p ^ (k+1))) =
        AdjoinRoot.mk (poly p f) (poly p b) := by
      rw [pow_succ, pow_mul, map_pow, ha, powMod_sound p m (Fact.out : p.Prime).pos hp]
    intro d hlt hle
    simp only [List.length_cons] at hle
    by_cases hd : d = k + 1
    · subst d
      apply coprime_of_remainder (r := poly p b - X)
      · rw [map_sub, map_sub, hb]
      · simpa [poly_add, poly_negX, sub_eq_add_neg, b] using bezout_sound hw
    · exact ih hb hs d (by omega) (by omega)

private def noSmall (m p : ℕ) (ws : List (ℕ × ℕ)) :=
  let f := sunCoefficients m p
  sieve p m f (encodeBasis (reductionBasis p m f)) ws [0, 1]

private theorem exclude_small {m p : ℕ} [Fact p.Prime] {a : ℤ[X]} {ws : List (ℕ × ℕ)}
    (hp : p ≤ 4096) (ha : a.Monic) (hpos : 0 < a.natDegree) (hbound : a.natDegree ≤ ws.length)
    (hdvd : reduceAt p a ∣ reduceAt p (reversePolynomial m))
    (h : noSmall m p ws = true) : False := by
  let ma := reduceAt p a
  have hmon : ma.Monic := ha.map _
  have hdegree : ma.natDegree = a.natDegree := ha.natDegree_map _
  have hpos' : 0 < ma.degree := natDegree_pos_iff_degree_pos.mp (hdegree ▸ hpos)
  obtain ⟨g, hig, hgd⟩ := exists_irreducible_of_degree_pos hpos'
  have hle := (natDegree_le_of_dvd hgd hmon.ne_zero).trans (hdegree ▸ hbound)
  have hcop := sieve_sound (k := 0) hp (by simp [poly_X]) h g.natDegree hig.natDegree_pos (by simpa using hle)
  have hfer := hig.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)
  rw [show reduceAt p (reversePolynomial m) = _ from map_reverse _ _] at hdvd
  exact hig.not_isUnit (hcop.isUnit_of_dvd' (hgd.trans hdvd) (by simpa only [Nat.card_zmod] using hfer))

private def secondGood (n q m : ℕ) : Bool :=
  (m == n) || ((m == n-q) && decide (n/2 < q) && shiftGood n q)

private theorem irreducible_by_sieve (n p q m : ℕ) (ws : List (ℕ × ℕ))
    (hn : 0 < n) (hpp : p.Prime) (hqp : q.Prime) (hp : n/2 < p) (hq : q ≤ 4096)
    (hr : n-p ≤ ws.length) (hfirst : shiftGood n p = true)
    (hsecond : secondGood n q m = true) (hsmall : noSmall m q ws = true) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  let : Fact p.Prime := ⟨hpp⟩
  let : Fact q.Prime := ⟨hqp⟩
  apply irreducible_of_reverse
  apply (reverse_monic n).irreducible_iff_natDegree'.mpr
  refine ⟨fun e => ?_, ?_⟩
  · have e' := congrArg natDegree e
    rw [reverse_degree, natDegree_one] at e'
    omega
  · intro B A _ ha hab hbad
    rw [Finset.mem_Ioc, reverse_degree] at hbad
    have hab' : A * B = reversePolynomial n := (mul_comm _ _).trans hab
    have hf := shift_factor ha hab' (lt_of_le_of_lt hbad.2 hp) hfirst
    have hr' := natDegree_le_of_dvd hf ((reverse_monic (n-p)).map _).ne_zero
    change (A.map _).natDegree ≤ ((reversePolynomial (n-p)).map _).natDegree at hr'
    rw [ha.natDegree_map, (reverse_monic _).natDegree_map, reverse_degree] at hr'
    apply exclude_small (p := q) (m := m) hq ha hbad.1 (hr'.trans hr) _ hsmall
    simp only [secondGood, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hsecond
    rcases hsecond with h | ⟨⟨h, hl⟩, hv⟩
    · subst m
      exact map_dvd (Int.castRingHom (ZMod q)) ⟨B, hab'.symm⟩
    · subst m
      exact shift_factor ha hab' (lt_of_le_of_lt hbad.2 hl) hv


private def row152 : List (ℕ × ℕ) :=
  [(0x62023, 0x1f082094)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked152 : Irreducible (OMA.S_oeis_a002893.g 152) :=
  irreducible_by_sieve 152 151 149 3 row152 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row153 : List (ℕ × ℕ) :=
  [(0x2001707d04c0ed1481380970100360630441350110e211708c0c50ab0e50b505702013f11107a0840c308113c00b0230e312706c0d312e0ce0e214f0ec03c09213406c0810af11f01012809c0811350d20ba08c0440711241090f20d20ae11303703509713a1050e00b50c410909a00802705c0eb0d810c09402004a01511e0d91060d60410910d300b0dc10a03302d10c02c0c613f0dd0d705307210013502109e0ad1260680fd06108611e03f05f0ea0fe0e91170760150050f80f305e0a50810b30111150d70fc0f10c80f20451360ea09f07611b0cb0e50840930db10c0860350f0, 0x10401f14a14b03402102507913908e0360e50ab0111440dd0d203705e05e0200450cd0cc08a0b50241040cc02202712010a0340b305101006d10f0da0841130cf0b81341000c108c1190d213b0520fa0a30b202009b09c0561090a70760b907308301e1330dd0ed1351120950421150180500c513314d04905b0710600840d10b70b71330aa0501211440200710d001e10313e07508613810f0c80260c903f0c90950a70210451200b60fc13c14906a14113a09b0ac07013401804c0960f40060a611b06500502601b03605f06207d03e1050ef10606409300e0290b60f60ee02d13a02b115),
   (0x5c10f0d712d01811414e05b0b20cf0d70be10a06c07500a04105904b10711907002404203b0450401061280f40f30240d301c06d11501f1420130e207911f0e91120dc09503303e06200e11106b0ef04b07103404f0670b007d07302313b0890a41270b104a03d11104902408410f0a50d314c08a0f50260580730b10940330a612413408f1030e003e0970cb0d61310a606b0d50e50290be00d06f03b04913703400d0e905f0910bb00200404a02413a0fb03d0f00b210409a02801f0300500eb0920b506207004e13f0db0b70670bd10803e12f1281190fd12408302e07a0750420dc, 0xdf1060de0f00fa1000050f108c0ef0a80050dc04813b0360e20db12711b0521380160e00a90e90f80e709e0ef0b910a0e203903300309d0110880240130b002a0d806711706f0671321391300b30a20030ae0da0c714b0c00790410ef0a802204105a11603e0b01360171050c80e20fe13e0f40db02a0a213411d0940b60ca0380e01250e414706906812002d07114913d1310dc0260ad0cb0430440210fb0fc09309410814308810b10003a1460f513d1360f00e211f04f0431330f60600fd1020f912102213410e13f03708e09d13313107004907b0540090250220441120650d80d308f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked153 : Irreducible (OMA.S_oeis_a002893.g 153) :=
  irreducible_by_sieve 153 151 337 153 row153 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row154 : List (ℕ × ℕ) :=
  [(0x2105f02f04d01a03a03202703d05805905805205705303905900f00205d02305b05505601c04a01100504a01d00a06a00105d04602901a01e000, 0x2c03304903403001706703d05905d03d02d01b04800501902602205b02201e01703a02803e00203602006f01600b05a03904a06c01d04201c03705b),
   (0x5d04600a05e01405f04f03706d00902f04f05800a00100806d04c02005600202804704902704404e02f01c02801f05104a02006001f01b00d003019, 0x2300d01102303002201903d02a03801c04c03a04503705c02e03805403302104600102b00f04100f06205d01400b03305602c00902700a03a05704a031),
   (0x3802a01404e00504003603f06805905005801e01500a06902907003405d02502000703701206c06206606d06001603703605c05b01506204700d044, 0x5400a04400b02d05702205201500703203106101e06304904600000000506705705701c03401a04c06f06c05805c03a06506906c03503405e042017051)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked154 : Irreducible (OMA.S_oeis_a002893.g 154) :=
  irreducible_by_sieve 154 151 113 41 row154 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row155 : List (ℕ × ℕ) :=
  [(0x8203808302900108508700c08508302502b080084036, 0x3a02c02504008803d06703c06200f01c00a01c00000507c),
   (0x1104d06b07f02400505f040024068029086086013019, 0x1201405900302901003906101b02407c03507901a01e049),
   (0x2702404906d03d06b05201407f02604404b07707301d, 0x1805e00808500d06601d06d07d02601305c05807606904d),
   (0x6802d03f07507202206507205b08a08800308406004a, 0x5200b07702904505700a00005d07e03b06b08404c020071)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked155 : Irreducible (OMA.S_oeis_a002893.g 155) :=
  irreducible_by_sieve 155 151 139 16 row155 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row156 : List (ℕ × ℕ) :=
  [(0x6c15e09604503809616212b17a14004203a08c05718b1450a508508a0f50fa16b14201b01a0a813015006c1650881680bc04d1300a001c1640370860cc13b0720950180a310e0f409314f1750c90bf0600b41250b90bf17116d08d15203016617d10a00212b08804c16c0de05a1710ce1880dc0e80270ad1020690eb0cf12909203d0fb0b500e0c516f0f809a03918208c05e0af0600f20ec0ae0c903818905f01b15711115a12e0210880060570c61540430f70a40ee15913f15a0eb15501614e0460a403103118714913a06a10314c0a809209508c1201650870140a71150290371210cb024137, 0x2612606a0aa0a815906300009905814505807201518309904201806b04204810f0a50190ff15a00e0d702002603b0a51370ff07214917517516705d0520a604908d02509b02d0e406704513714f0250190ec10c0ca17f01211c08e1560c10ea01d0431841690de16715108d05407103b04808b01c1050c90f906909e0400860e01000f002b0060600380f70bc00515617104c0f40821081220480010ed08a17113c09a0a718c0871480ef0c51850d10d314805110801d03a12c0080c410102f0a60d108c1131090a610d0810e70570ce0cc11607b10b18402517b07109c0f00bc06e0c10ad03b0b10c0),
   (0x1010a816f15101c1570e812916513906d01d15606b11e12f04015a0cd1080e70210210e117617311d0ec1090981380e101216c1260501500f61441890fd1261510250b50670b30f504814b0800a71211660ec15a1780a118d1440070f618801411915a10105d0690de11200b0891200981851041710e311213d0751000f412304b06a04418b15e01c12909c00a18210200108e17a0eb11c06310601f04a0f40361530f311d0ce16a0401041360b70cf0b80d70590850980020260c00720a60fa11102c03408105c10d14418310f15816f0ef00401112211408f18702a05716108517112f03514b132, 0x1150cf0a612b10e02d0360fb14f0f510008100804215317f0530e117314a12704b18a05a0321370ce0890be04f0bc01917214b0d40d80721861090790180db0d403501801209e14b05f1320691901150f70250df0e901c03b1130bb0041310e907504b0e70ea09a00615d06c17809a0b117b16b02718102210617f03012e16905016a04715e0a018b03002f0190c709311a07d16200911a0ce10e07e06717503b03f0980a01820a50df0b617316b1760800d310315716b05e0d218204d15a07206c13810314e1290e10610d10540260b910618d0f004b0b30b216f00e04b0371050780c80431791660aa),
   (0x10106118c0bc05102d0840400860a601b0b10c008e1721130db14204503015e17509509e00001c11503f15407a0f401e13f0e308d05507903202c11b06c06710206f0740080550340bb15218c0d70eb05607b05419002c0100120220230091300b218101f17905518d06d0310a503710b0ec0bc04417e0031500e60801220cb17c0680a80d20cc04d08504915608c0240e205c1420100b709e1400f715816212802105b0a21360c305d06801908115007217f02113d13a0ea1100cd09311000b11602307308a07711f0d70cb0d109c1240a61810050ae13808a14a09e17903001417e10d0e50f510f, 0x1681500760a71450e40d00b411806b1030310a21140621051640ac06704000c02c1760300eb0920ad04d14717d05807f1470a20aa02b05d16e11a0600390ca0c408404a0c717608518b08d06614602b18f0bb09b01506210b0b11850c203b0560a112b11d11915c0430f50d914514a06b0c603914f18b06118612f0ff0e20120a81730a408708916f05c0250a201813b06400811604913208e06116b0200d609f0bc1750940e61750de06e0f208608312508e0df14605c0600650231600d514b17e05702808b0a302409901902900f12906e04707e01615102c16100d0860ba15f1750781080d3107010),
   (0x1570fb19001b06411b13d1031400740a818e07605312e0fd0f008f07a1860c105616a0000030a012208c0b400901908d07e00a10904608411f08d18208f0290f60dd0eb0db13415114b0f30d700d1480910da17010208419008012e13a00f10917300517b03d1161180490f51700ba07d0460820f60ca0de17815814712807617f1850a11051101901111610fc11010a04712f11801a01206808711212e0a60100c90971881190ab0f017202309f03a03314a16d0010f813c02713500c08f0c40ef0481780aa10b0bc00f0d009b0830a20e10d611815600810801b16510f1090f916d17109007f0fa, 0x1840290950060b90071250a909201606202009914b12305613904d1010e60de00d0d802b08c0cd06003c0860810300330b31021260b90b818e0c010b05806f05c1600330620c109e19013216b17616818c09a0b80900df11813a10500414c0cf0430b710400207b0ae05413001301008900e1751380bf08706603307900807001008b0f705d06216b02a03811005614c05603303410e13b0c800215304305c0c20200530f20441540380630ff0d203c1120c10af01e09805e15506c13509e01d05d18e0361900d116003115c14816402c06600003b10e18200511d0eb01114118f16814c16100602f06f),
   (0x1020951100bd05601613a03106b18a1670fb0940710c303008b18815508501d0e90860810520b50fd0cf12310718017b07d1890920570d610f0680f917e09405706804c0db0e600f0221860a103b15e0ca0c412500e07804d1370c406608712812413f16504602815c0d012e13910c0fc00c15301e08e09b18e14e09516810e10814911a06c16e0f201c0be0cd09d18c15816318b07105a11200516108b0ea06b0f301b02f09603217b15e18f0f809406501c0c20ed1230b804e0a90d90fd0c105c04f0e705e10504e09309a07a12312610915313506807016f02f0930d117f0050981720d70fe10c, 0x10204d0d312c1530b807f05705d07e0ea12e08404c00516c03711410b06400d00c1500080bd0a012c1250070b403c00413506700001c1880cc07815f0f20e30e11000bd12b09311406705b06205711816911a05307203812715701a1881140cf0bd14c0130cc11f0fc05716c14d12602610c09606e0ec03600410c02307f07403609602911f09b18106c0e801d0a207911212711c08304a11a17e10d0ab07211101207a09b0fc0f615405907615f0ea1780da18e0d106712f0f900d12913b17c05c12913d12403f16b0c10a406e18104b0450660b803b0cd0d113911a12b05907c13317212e0b40bb06c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked156 : Irreducible (OMA.S_oeis_a002893.g 156) :=
  irreducible_by_sieve 156 151 401 156 row156 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row158 : List (ℕ × ℕ) :=
  [(0x5700d000013043039, 0x62008040078016019066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked158 : Irreducible (OMA.S_oeis_a002893.g 158) :=
  irreducible_by_sieve 158 157 151 7 row158 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row159 : List (ℕ × ℕ) :=
  [(0x2000901206f02c00402d04608507f03a01704203708105003507e03e, 0x3f07b07704b05704c07f08208804004a01801202d01d05c02100b02101a),
   (0x7804c05a04906404305c08a08007006806200908301c05a021018026, 0x900e06901d07d02403907b02607b06001e02200002503501408102f00f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked159 : Irreducible (OMA.S_oeis_a002893.g 159) :=
  irreducible_by_sieve 159 157 139 20 row159 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row160 : List (ℕ × ℕ) :=
  [(0x4116d0fd0b30830850021180400b303f0b70c20450870380e50cc12d10d0df10801f0fd14d0ac1190a10e70f212401200105306f00e0891720ad0890730950770da14003d04b0360e10861660961620790080c40d80a514001e15c11314c0b90b213501b1540110b31280570f61200891011071710d103802004416b06e15509d05f07016f0a80e80bd12c13e1730260ee0ad0bd07513716f13804506f00f0500c909f0b312e13314c05104a02914004d14210b0d802216d0371040580f113a0dc03f08c16415409309617508d14502a17107900d0b604413611206307d0de0491460150db0ae0390d402c0ce0d4, 0x3c0c60a90741090f90d607003d0a40300321650ce16d13703708604306015906b16600e13f1591040d10521110320530270ff0cf05117707f0b31651700ab1550f901f0070c613f0510b517107216401b04106313e06e08610d11210f0920230fc10107d09509506311b1090e20830ad02b1500a617910308a0aa13e0b104f0a615d0ee02d0201611780cb1020510410120f411c0ac05200601a08c1060500390db0e81160aa08b12f14215511205b14004106700715c08102507514b0e306f08d0a710802b00907811104f0c50f50670b308912109b0780a51400cf0c21160bb0d605403501b11705112716306210f),
   (0x40be11d0b713a11c12203404113a0ca12607817317d1790c612404701202000313709616810e10101611016901b0ea12d05d0450af08702b05c11414509b0d311205515601e17b0270f80541091170c400407e0c90f912512d13f06511711815a0b711a02511202d0a307e11d08612d0370bd03312607711d0ea0b50bb1121721501560670d800202216713415f1420b10a508801d1510e01100c510d17815c14f0d71191480d412f03815b07801b1630670aa1330cb07800d01501d0880800010f30aa1340c60a102b0920430bf0ae11b0af1640b600c04c06601a11504512209b04014b01f17c0ba0540f1114, 0x3013207f08b1590950f00690640a40160340c910010404806a14c0901610ba13817b0b90a50c004508c0210d11510eb1280dc15c1420f813613303b1630b212e09702608d0f011216001710503f0221140230f014905b0ce0af17906b0de1620871330a202302b17913603e0250f60491210cb05309b0e617101802806d08406e05c0d70d805d0df0b20790791670210d70881420840a202e0b70721671310341020370430c106203513d11303c08209d0b50e106b0c50d305d10a09a08b1360c20b417a0d71390b00770000f50640f50e513a0090021781090eb1600950720a60bb0a40f41770b204315a0681490f1),
   (0xf10d207106605c11004214f14a1310aa14f0c71220ec0f01370960d103f0361010b417d11301a04b0e401600f0511611671410ea0310a504d0c107c08b11015300d0ad0ad10d1490c510617b0e006413e0951141320ab14617b0b70701650d211b10e09e0e51550c700b12713f01308e15c12307c12f0b305a00e0390ab17a15e09800914a1750b505e16111708503004007b0ee1140e30a10be0e505d16315401609f1080d309d0fc14c0e30040300cd00817111b07a13612906d0970df09b15601a01e1020cd0d00fd16f0010100080891390d50240cb03c14b11516d16608c04301d17d01700a08402f1300bb, 0x5e1600e004a0900591681170550e00db03e10704a0021190a10500dd0db02314b09001411b0860b11291390500ae1350ea1600a214d1370e80e203e12d14d02d14a13a0b51730791220700c50bc0281600f606a01811504d07f0b00880230ac16109714e0211760d40341660ff0d00320df0f605d01708316200601e14c0f10d215d10c0e615c15004514c14a0101640141100c013b11710610d0140230870ad00e11f0e20aa0051040cd01516802f12a13f0f607f10b0821180fe1150fc0420b512103b11802305011107612a01305214410112702d0ba08501a0e30a517510513b02a09c07e0c313d08609a0f4137)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked160 : Irreducible (OMA.S_oeis_a002893.g 160) :=
  irreducible_by_sieve 160 157 383 160 row160 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row161 : List (ℕ × ℕ) :=
  [(0x2c05900405402d05804d06a01501702d05002c06303c06001501d01501d04800d06d02b05606a00c05702702604303d01705706c05705605206b05c05901703802d06500b02a, 0x7005b01006505f05a00906006c04202204304205904d06702104f04304202805901201f00505f06103e06606003300f03705d06305a03203807001300204501804100002a06000d),
   (0x5205a00c05701f01c04702e00b05401b01901300205e04904604e02500c01204405505a04204d05000906e04c00906805d06a05601802b02a04506203d03704d06001e06903d, 0x5a05302900205500204502001601001804306f00201902d02206105906a00c06d06901805304806905c01d01903101805f03201f04c00601e05006c01c02900b01404100006b00b),
   (0x2604400e06f01e05704506a03006105606002b06d00f03903d00b06404b06501603804505b06f05702206204a05903e04c00101405105d04b06900602d05905505e038059031, 0x5a04e04f01600502801a06503f04703a02901104405006c01400a01c04a01800304e02700f04605401301402a03d04d03404704304404c03904103a02601702b00d03505d00a00f),
   (0x2c05000e04d03905106100a06e05f05702b01a02300804f06101102200e06200306e01a02a00e04101f01d01002402004404904c06102601301c02b00100503500203504f043, 0x3f01b01906503804e06300d02c00500a06005206504c05101b01004c05a00100c06602305303a01d02205103e06000e03b01a03105401303d01401303901002500504100e06f01c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked161 : Irreducible (OMA.S_oeis_a002893.g 161) :=
  irreducible_by_sieve 161 157 113 48 row161 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row162 : List (ℕ × ℕ) :=
  [(0x4a12f0181200340cd04a0a601b0f00160bd0b104b0c20a50cd0f009d06210c14413107213401a13508b13202714d0410e80250a906200d0590cf0b401f10109f01f1070b80e807812c0800ec0be1550150e311f14702315c0f813301713e13803f08b06804911008003e0df0db0f000e0e90650b10900fc12b0800d714808a0f11341130f906005f1240ee0ef0020c810b08014413305d0f603f0f00380b815e1440870f90b40430d006e03700d1130610610f903608a0b70aa06404f03d0e50b90370bc04c0361550fc0b904f0e90b81600290d303710c0f00a60b60321450cb15307e0b104106910c14a1090a3152119, 0x15108513b1150b502c0270180070a00451390ec10306715612b08b14a0db13514e0a406306015e09a07f0110a800712c0d31481270851190380740760170ff0290310dd06b0f40c011b0cc14f01b0a10480b211115e0d603b0ff10910f0de05e12412d05215d06915613902813613c0f80a207607407714b0f503e0e40740630be02908f05d06d0d810c0090960b002a00511b00d0e304c1060a509010b1140ed0220350ce1600460aa05214b0f30c11160430b50d01130180e906b0001450df0570bd14d06e10a0b713d05710d1200a10c60431080460d804300614506a00e0b901701007f0c015607910a13a11b1570480e5),
   (0x240e515d13d0d00d80f00ed03902e01d05208210c06b0300b00610d808d0db06a1080f503c1400930b81160cc00009b02812b1410f10d50e61310b00d70f70fb03508305f0a10760b810b10c0db0e311e1390f200c1440d602a00712e0e31230a01220e20450560bb0c606d09415a0240f60a00cd0170d312305102b05e1191150270a80d50e90a80130cb1600b611503b09c04e08d12d0810d81390b00bd02a0ac0650930da06801a0c809300b04515413b12315708d0021530fe0470f415a0621410d10810cc0f000d0ed0b80370c40130ff0470b603f12a0010180040300c903609005713202c0b504111411e0e3024, 0xb710b01f0060d20ad09109c0c915a13f0a41400070e208007b0c10c90170bc08f02e0310690eb10415f02913a1450000590d30b815807f01300514f0001350251010300eb11305a14210504b1130550d10c009300a04e05b0c514d06e16007010b03610311405e14215e14701913911b0951150220880e404b06506f08b0250c10680030aa0b209000e0de0660b700c02511f13201912a1300b412f1530580e70150e107308a0fb11e0a40ae00915210a08408c0dc0f100a05e05509006608a08e0c712301c10c05600d01a0ec0741170e80ab0b81220660cd0ce00c13d00f1030ec0580de0fa07f0da12d08409810c100117),
   (0xa202c0f40630a00270011550c704a0a406b1040c205b09b1270460f102509c0fc0b50060ca11105803c0310db04c0fa0ac15a01e01404e1231170d803c06312813b15905111112614d10e07d08e0b312604c02104600600905605815d12102a0510ce0e914b10a06a00105c0f112103302904210e06a08d00c10f0230d01210dd1550d70400b60cb1051520e90f911d1120d60ee0f10c60280c00b11381410b40820890be11b1540e01131471300a810a0590260120780640170d901412714b12700303512310a0f506206e16006908c12004211600413710b0630ea0690f501813415a0f81301300041130140cb10d05f, 0xb00811330e609902b09e0330330f80830bc0af13d0190f101c0f70720e11291590e50300fb15308e0d41490af0540b302d0b30501050e505714708c11b14e04904b1520f40d507303b09014410a05908e0eb01d02c01802203115d08e02d0080520080a70d413a0741420b303604802c0f51380f708411d0620a713e02b0440b10cb1140db0100fd09b0750d50901290a30eb00107b13107f1510580ea0ae1370b21570e711014a0d111505403105e10501e03e03d1470830c212e0570fb01d14a10408a00215b13812207011d05f0370f701610007508207711b13707410b0d30820380740fe0340db0ea0301170c4154072),
   (0xbc11205a05f00e0bc01003d1441140720770c515d08007604701006b0b91570f202913b04a13a00411201511d0a303900902011012704111511a1580c711b0c203103d0f502c15113a1401240141491600b004215802a08b07e0b409b11b03a13609712211712b0030bc0900a505605b10d00603b0a40ad1270ed06d11d0d10150d60ff0c01460430110171200b802b1210ae05203311b07908c0510f91100a105a04a1470340790710340db0c800b00f0bc0361070c40ca0f80ab0081560c007d0d30dd0950fc15306f10014003901014b0b80c613905507a0f711706004e08812115c0d70900170af05e02702e0dd0d1, 0xc808102613a1170c70d20da0d50a91310e40c10e405603e05913808e0bb0dd09b0780dd1600a80ff1210470ef0b702c0dc0530b810500f0db0b40ab0c609812c0aa03211b04901e0440a413c0160fc0fa0220210700cc0bf13004e0d91560050b413e0d108915c0ae03b0690a108d1350750f90b813e02e0a70010e01510310ed10d16000f0d914f0830ab0a70160c611b0df04b13c06a12714412415e0cc11711612201a0640cd03301a10d0270af0b90d40460e603600d03a0c10cd0a904a1351401460f900b14101d0f405f14a06e01610f1100670e20a40530640b205913200112005802c0930c10860fb0e900914a045),
   (0x11d01d10812c01103e13909d13405301c12100e0570c100f10e14d10710e0690ed01111c0d401112407f0090ad0d30ac0030a703e0190b91560620130480a40800c004815d0c207014a0c600e1070560e103208402c0db13305314b0ab0e00aa06503d08212301b0730e201c08c08212b12202f06e00a07a0b703a13612b00908c0f408a0a81140e903207713904a0dc0041311140340c00c707115306a0a903113007f0590db15b0ab0340270050900710bc0d102a15703615306f1090081590e014d10103d02c0e80060160b30670e50831311101590f10ed01305110a0b515911b0d208d05a15b0250a206803e0f008b, 0x9d0c90af0ca15f0c109415115300008a13114310313b0560860b007f08c0380041380eb0b30dc0680f70181190b614d07b05d0e910f1030950b50d912603300e0aa06b03910407f0920a307a09410904013c13106b15e1171490e803b0330a411a02308905b0b11371190860120611410c904e06a02a0b80771550fa08a04d14403012614f0e500a0401280d10870f80c70231310530ec01804706f0040511461250ed13805d14b14a03a03904b1350c415f1130f80f60740c00710a60d614b09f0870810720ee0900e401709b0f50340e61040b912e00604a03e00a04802c0bc02f1341360b10e910609800c13f0ac087077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked162 : Irreducible (OMA.S_oeis_a002893.g 162) :=
  irreducible_by_sieve 162 157 353 162 row162 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row164 : List (ℕ × ℕ) :=
  [(0x2e05609606a008049, 0x5a01c01a03506709c061)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked164 : Irreducible (OMA.S_oeis_a002893.g 164) :=
  irreducible_by_sieve 164 163 157 7 row164 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row165 : List (ℕ × ℕ) :=
  [(0x7708600102206d00304a04107902d07a04f07800601703306303c02201c02305f02c05e08402407e, 0x2603b07904807c03f05c03001102908303101506d00607402604001706f07301307102601102301b03b),
   (0x6e05301007808002308003f06205303500e03e03e00800d03b07d05c04507c07206403e04e081053, 0x8201400503a03103902703502c03505205901708605703504507803201f06e07c077074082066016050)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked165 : Irreducible (OMA.S_oeis_a002893.g 165) :=
  irreducible_by_sieve 165 163 137 28 row165 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row166 : List (ℕ × ℕ) :=
  [(0xc209601504c0ef0fd12402011f15907d0f307b1030b80fe08d0ca0ae0120aa13200815b03b0f70950fc1030ab0a40d606b1110a80b004e10f0ab0210831210a908c10615403401a1060940be09703a06f0940750840cd03f03f15e11514b0210f20d908d0ec1230d20f315808b08a0e90b10e401a0d50860690d712715e04812e09302f0a810006204212a07d0c011409007d0bb08504706409803310d0cc06d04909f0e714002211e08e12e09b04c1100e20a51570f810d0b212e0450e301408a0090150d40f00a208a1630ea03704803601300301902814210b0240f610306a00d0b51380980490f51080a30420fa0410ef0690e3081, 0x1610ff0ee0a608510208f1531480b102505306d0840121040160f807c0b20221060c70990630dc03314212707f01f0c60f61301340490210150660d81150760ad0dd1200dc0c613d0970fb0ca0041430810c107314807f0ca13c1440f50d702500c08d15c0940521530b111a0b910612a1450c203200710714f0fd12513407c0c513208b0620ac0a202b0d704e08003812012b12e12011f0d513808b07d0280480c603203f1530bb14604e0ff05c01a0730b205508d08c0310e312e14813903713a0a70ab02408e08e10615c06104b0f40c40960fa0c60d809d14412912d1420460f103c11c09207a0a510b0110dc0580f50c50b510802902b),
   (0xd604b15b03d05a1580d70391420da02212310f00211604400c0a91220e910809616402d0bd0c90ee06a0fe0ea0f10e008a10209f02403807902702711809c15f1260d20ba1481190890690380c40e10f204d0910dd0410990300590f90a80fe07402d09102f0db05313816200f0c009a1200050c01481211380b20371120420bb0ae0ae0cb15a08b1150da06b0890b301e06a0d70f305208306403d08c1360f70f10d513910811c15e01f03f0fc03f06914008210912c10513113d1530980e401911c0ed02811408a03614e03b0be09b00f0d608c0b601506e04500f04a09d0ef0a20e103806200b08813400a1620971451660190ab02c, 0x930f41311620561210190911370900e915a1300c606f0ab11c07901b0de00506407708b0c105e0ac0040ec0b50f60fb09c0ab09a08f0270f802003907a12e05d0c11431620411321180a80130a500003b08e04313e0811430590850740510de10601808904b04415904000713c12907d0f70fd13813b13410d15611a0bc1371370330e801e0d01180c203009100515d0780101440e11050010770090f90851270980730de06e04a14315714701208409c0491240030931640a611905909c07005701100612d10a0de06201411f0b315500f0e303d14203f02f0cc03f0540e11290de13c0e00e30910550b01340fe03213000212e03b10b01e),
   (0x8f0bf1070d70a510401e0400af0ae0e907b13107f04107f0f70be16103d0a209615e06f0cb12d08e11a0a70e40850dc12315c0ee08c13308909008b0f311f0e900e0d30da11513b10314c15a0851240df15c0760860b909304f0c113001403507c0600d810b08508811e1330190fe0b806912706701115f05801103307e04c15b0210131481510300990c71100ae00705409805812410f0161660d10d210c00905c0db03810c00401305000211a0a008f08d12d0f60f807b0b415804b0d205208006801800908e0560da01404d1060670690e90df0d205915015701312e08200d11505b0fe12b05310d10c03809e0f31160aa053001036, 0x2510d08206b1360c41500760940f511702b1130880701480ca00a13e08c06e05d14c0120ff0100d412f0271070430b70dd07f03012c0f91090530b50f70d413d14000d13413f03c0960fd0b203d07001e05c08f11d14e0570eb06f10d02013f1120830ca0440610c20e006905d0910a714f0c009a00010e0fe1410a601307515510812801601813a15b16005f13a0c406d04a02c0820610af0df0f012705806d01b0c811d01a01205b0cc0ee05102415d12111c10c04a01710c05a01c11c05e1190990a903108501c04a1380a50360a20b215501f05c15502a1020f20f111c0fa0e515103f0890a50ca03f0620480b210810c12711b08a046)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked166 : Irreducible (OMA.S_oeis_a002893.g 166) :=
  irreducible_by_sieve 166 163 359 166 row166 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row168 : List (ℕ × ℕ) :=
  [(0x7309104002c08002607f04502404804e08303607b02f052, 0x2804305302702c04d03b08704205101003c08f08702b07e07e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked168 : Irreducible (OMA.S_oeis_a002893.g 168) :=
  irreducible_by_sieve 168 167 151 17 row168 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row170 : List (ℕ × ℕ) :=
  [(0x1510fd09315310b0b90490eb06d13b0c200909c06c1370411400d212901702111614013700304402405a0dc00f09e07207b0210c41110d50b106706712515c0670d40840e309814906502d04515a15603c0380700c005b0f910b0c706b0a113907512d0e90681120a111f03a00311307d04c13d03903107e0fd11c12504808104d06d11810f08401715a1291140a514b0810e10c913701c05c10d05e04202704f0c109e0a900a0391270d01480570730cd0b914108d15d15108a0230e90b61241070780dd01a0e602a0ef0ee14a00c0b50260e005015600b01a0be13506508313a1400440bd0890b40930b814013511d12303603201109605f05a0ca0b4, 0x5c0ae0720d203907d14300103100403401b00a13b0c705c1500e303108010602014f0ab15a0cd0470a206b08200501c08403e1220bc08310207b02d0b914c07e01f0fe0fe0770da0de08311f0d504b0cd14b0c50570dc11007912a0b801d06414b15f15c0620ae0f107506b07911d07c0ef09011801610b0880350ad14f0b015a06802f13807801808008c01508f0400ea0d612c1440e80e71580e809214b0c903715c02604011500601d1420280b403f13c03f0d009c0730fd0eb0ca0ca0c109509b14011b0a514e0e41220790bc03707d00208102a01c01b0d306d02a0051140e515713008a10710b0f102c14b0980bb09d0fc0440ab08704f079122121),
   (0x951140c006015009315108113810003601b05205b0f609b02b0450ca14914003e0bb02c1371190cd0a51490060e90c90d609a05015911804712804d03a01504700c06202600509e1600fd07504815710915b03111711806f0050860830330b00c803509c0de1420b01560a40b20c508015d0281080f704314413b0340330c804d12510b01105d08510c14b14b0ba07d11e07c13d09412012f05604d05e08a0b20b805f1420e10330bf0a60cf05103105307811610b0ab0820d50a40a812c15d12910312b04d14709e03c0e309012e0870900ac14005d0580b913010803400c12d13c05711807d0820b611d13103a0a70c207c1310e405d06c02b0a701a, 0x7c0640c004b0c40090c00f60370ef14309f0b20cb0770de0fe06c00c07d0b10c01520ce0d302c0711550671430250660cc0a709802104808107906f0ed0bd0000cd0671320650ae0401121290e90810d31280be05207213d09109806e1050ea10b0c20ca0ff0740d90681320ca10704408d0d70be02405d1370330a101310007c1531200630a60a313e1011250a714804701210a00b0950e90de1600ed0a90700320dc12b0be11612f0b213b0810fa08513906803e0bd1360b604900b0950dd0c11160d409108d0030031581080ff1010d705413e01c10615609f0f305807f0cb0d11020a401503908a15c0ff0bc00e14704402508b0211420a20241570e3),
   (0x9301104e0810380610ad04f12013103413a0e60fa0bb0f901f03312e0a705414213407503312814a07e00d01305c01b08d0850de15715014808b08b0690650c50800490bd04515b1500810170030c90e20be11e0a503a0ab15b00001f0b910613a0d70cb10b0ec0410a209c1011441600a80cd1530ec1391170d50b50d003905d00e08f14708811c12c03713305d0cc0ff00c0f01310c002f03710500a12c02a0e308f0b908b00110c0d20620b403309007900003805705a0450b800d0d90441560290d80890651190ea0dc08706b11e02d10b06d07401910600d0b611712811b13c0f20f802802305a05d1100d40fe13606d04511500408209a14a02f, 0x2112a1240ac0120de03911e02807807315909801012810e07608d0d402205a1340d115712d03a01001b08d1060820fc01e0471550561130cd0670260260f00bb0881530c70a513008b0be06705505b0e309003515815f0110310e30d30321180d203f0070070110570fa1560270770c80c81520e30b506915413a0911480c307603101705a0fc0250f50b20c203503c04c04d0a80c40fd10304214113a0f50fb08f0831200d607110508b07c00a0210c513605904f04e04c11404b0a80440130e10a109c0a80f30bf01d14612502806601c0250080601090561430170d414c07b16011003406509e07a08b08504e1190b414f00510407414a0d90410fe025)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked170 : Irreducible (OMA.S_oeis_a002893.g 170) :=
  irreducible_by_sieve 170 167 353 170 row170 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row171 : List (ℕ × ℕ) :=
  [(0x10a13c03007203c0bb08512503e09005114708d06a0530a502513f12308501104607c10e16a09703609d05a1471030cd12d1660400ed14b15f14f1341571310dc05d10600c0070340c709801801c17106812212811e08d11016506c14b04d02811d0090450d100f00d0161280d11120600870f600605b0cd0510c211812f1630f90650cc13101314707006c15f0b30610cd1100ff16110d1200a203406114503b0d60f708315e17305112e06215616410306a0351160d002205910109306c04f07d1250da08810a0ea1370f216109502509e0ba02516f03a00f0d30bd07e1240b403015d05615a0330d31701140390c010111a0f11030110ed08f0d513c116, 0x560590fe04c04e1680de0b817311c03716f0690851431621501160ef01001f0730771280610440d50281210a302008200212a12f1490df0450760880f008b17415c0091550650100fd07912f16003c1210210da12d10811506115815615716f1480b61150b30ff0d80cb09810b0510f70d71340f213f05d03704f05a0ca13307013104b13813f15d0301290ab0920200f715b0ed0ec0a201707c11311705109c0ed0ca0d616f17411b0861550330410db0e905714d0e70cd11101a0f80c901700e08513300502005604507f0930c509d1680651691160c40511651680651350b305c0f10990f70d70960350c207715b0c40c50180b715110c0c71590d90e915e),
   (0x690290651560211190d111f0030f31420c100707a05b0de01804e12109310a0560dc14415e0c20dc02d0f903a06e12713c0930ea04a14307907615d0841070560840c912c15106101b09e0da13307e16508b1220f716f1110f816c07408509f0ca16d0050a910b0510300fc1730111650600010ee14112a0d606c0e709b0dd0810240c31340750cc04802d16a1431480d20d60d70770421441530fc0680620d906d1350e50f81360ba01d0480c116a07412d16d0fc0fc11108f01d0240c806803604e0fb0c20120db0cf01208302016103e0bc0fc0da0030a815d04b0f206404b0f50440e500716709605f00707010209b06d03901d0c205108a10412e00a, 0xd60230b10d20e109c06217000101204405916715f07e12a10012504e09f1580411190a715f0d41650e402d0341230141190080a80a703305d1190ab06400302015d00203609c0d50ab17404a02915504401e00d0bc09d0511120980ef0a616e0310990200af16c14c0870590ca03607200e02c0b00ff0170041590d705011b0090a70eb0ae04712c04a11d0c70d41680c00ac17415010a03100d03e0ed13d05615108716800107d06015b0f414401110608f15410809e0180dd06901316404d0b704807f0f10db00900c08c1610e710701817310511c09c06c09a06a06b15e04a0100df0130da1741290ed16d09e1330e61361471650ea08e08b0450f716c148),
   (0x1680251430dc06304a0fa0c70c40571330890550640e610d0f90e50f40c00420131180000100a605610a06106c0ac1440e109210b07d1000a501c09e0dc17310914e0e207c0851150ee09b00e0ad01e02013305d0741660fd0c416409b0570c00f70e416208716c0870ee0620b906412812908109e0a00e50b81590040a10a504415105207509b07f16606c00403411401c13900b0e10800bd0790ff0cf13412f0a403512f0e911315716c0920750a902611715b0ab0e31730bf0dc10a08d05912115202f14300714f0121440520c60db0b10b50a00d503804f17407c10c0ae11e0b60920ce0ad0500ff10311805e08d0b114a0851200690de0251240b5104, 0x16804e08303b01c09414e09012e01800601a0d70ea12106912e0671071350180e013513e0da0170f00280801610670e00bb11a0750d605c15c09908a09702905f15d0040ae0af13312a07101813e10909c0fd0c808e0fb0ba0c80681140a10630be12f14501b0ff17012a08902e07503300206807116d1141320ed13f1360f00f808604206f01d13e0960880730c80bc00c12c08f04b0bb16b16813801b0a20b60d510005407f1360d40061461100680b40b207a0a410814011317302607000d13314303a0570d108e12d15b0e213e0ee1460e015909210000b1701570e80431081500500cd04500c04510b0570fe06402210514106913d13100f06106a1140cd),
   (0x14f12a14a14b15811507c0ac0d212201c0080100650f801a0120e512c09a0c407b0640181590eb02c15404700909800702c13c12409811003612d0790e30ea07d0f20df0d70390cc00616d0d40d00f606e02d0ed1120850851051240240860340b31520f510502616e14508d0f01090f203f10c00d0580480b605a0b216e08403408a06c11312e15408204e08c08d0a205f0570e80c209a12c07216c0a909c10813d13e11903003814b04d03514f13603311c0b80fc0c30df0c403f16d0950b60861290c21210cd02013e07110212502e0660210cd0ee0670a302b0021270020dd09b0ac0090cd1170dc02800703a1290e60e316201305610f0421410a1017, 0x1480741060d011a14203912206313309c15604108b05c02f10112709211f0370320f60050201190da10a03d1220a700706d11c15b00d0b40bf06b0ec0d716b11104d01a0650da10e0a60bb1350ff0f50c11620630381500b110c0a207e0eb1120270e514012a1301340d20500e305808b0041520b20c813b0a103205b0630c00af11201115e05417401b12001d1540e515405308e05b0b80810aa01715f12204b04b07a14c0781701630210350ef13e0610b310009a08d0060bc0ab0c50401470c00ad12c0b200211902c07908e13312b0a712305c16f0c206503500512717215b05c12703f04006807601b0c700d0bb08308a0500f007004500308b05f1450c2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked171 : Irreducible (OMA.S_oeis_a002893.g 171) :=
  irreducible_by_sieve 171 167 373 171 row171 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row172 : List (ℕ × ℕ) :=
  [(0x9005804f00f03802b06708300d08203408b02704402708d05a07f02805b03f036, 0x8a05a04404803000506808604f04400a08203c07e05706609007107904a043021012),
   (0xd09008506e08701102208d02605505308500603306602906803d021034041079, 0x8b00101507802e06800006406002c05308b06806401e07306b07705d05508c090088),
   (0x7a06003303f03406507307b09100009206f04a05d06a01501e03b092029046086, 0x7e05706604f08608801f07708b00407402404c07602207d07a07404d00d08b080064),
   (0x1a06101800f08f07301b09404501000001c03301c04d07907b08304e07a07d051, 0xf05804206d04601c00f02e07207301b02b03c02609308702e00600e02a062089000),
   (0x5f03202807305108601c01306100801d00507f01906806b06708701c02902e00b, 0x3304507a07d01e04701108302900806207d01801a01308000900000801603c02d033)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked172 : Irreducible (OMA.S_oeis_a002893.g 172) :=
  irreducible_by_sieve 172 167 149 23 row172 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row174 : List (ℕ × ℕ) :=
  [(0x6104605c05303d08305a07403506005f01302504605407503006908705301508903302604204802d01f05403e02002d03e018, 0x5503205401506900003901e08508103706f02d00d07c07708505f03504607a07b05004c00c01c05b04904501200a02705a00a04f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked174 : Irreducible (OMA.S_oeis_a002893.g 174) :=
  irreducible_by_sieve 174 173 139 35 row174 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row175 : List (ℕ × ℕ) :=
  [(0x1c00f04a09001009e091, 0x8502402904d05009c058002),
   (0x6e09508507f050072019, 0x9c07602901008608a05e075)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked175 : Irreducible (OMA.S_oeis_a002893.g 175) :=
  irreducible_by_sieve 175 173 167 8 row175 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row176 : List (ℕ × ℕ) :=
  [(0x7b00c09302009302809109502904b01208901907704700000108d056007089056030087, 0x1005302e00f07c03e01803401907704d00806f04f03509607004201e00705b085020095023),
   (0xd04204908f02500001b01101201b07903700c03702604d03409504c03502f03b094079, 0x3e00807401502507103903d00909602900208a00108a05103d05f08c08501804a01405c009),
   (0x8a04303c02f08c02e06a04e06208408003307d06f06807505906500b00207502f016066, 0x6e03907504703807a02d00a06a08706905102f00e01d03306b07c00805b06a01a085011023)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked176 : Irreducible (OMA.S_oeis_a002893.g 176) :=
  irreducible_by_sieve 176 173 151 25 row176 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row177 : List (ℕ × ℕ) :=
  [(0x14809a15d01b0f906615e0fa0fd0690c713c09316904d0b307c07113401b0e30941150670ae0eb0db08d00010d11b13709c16514316c0d816705e0ae1630001480d60730ec1350fa02b07c0ed0d915e0a20661550d00651160260240001720df0c301f15516a0f70fe16612e0f20d50530cf11d0750680bf03116c08f07010a01c17608303915806005f08c0540c61550660c10371000131081630290b010102400c14b0050b012808b0cf0ed1530c50220fa10615c14103000c0ff1400250870c709b14e0ee06d1710d504d0fb02801616c06712803a1660c50920b401911c0f916e16413706b0d717114716c00f06712910305f0f30c80d60a10e20040d114b01015e0c90fb07e, 0x330c804b01a08414109503610815e13404f0e10e107605112205d0410890b205a0ad10010d0a511d08b0d20ac15d09d0cf0340b00a10d80111660d41530820800f312700608b0eb07809e17210814a0780381271501040541660b304713b10113f12c01a1060030a804e0ac0ee14a00510a0080a80a707a1690e311a0c201f08f0530e60e00c004e1141170e30761211520471200c00cc0e304204601616c0ad07807312f0db00e07414305205415a0890f505c0bb14c0a60280c30551661130a90b601003e0c509417615c0ae1520731160130180730c70fb0ca14211c09504d02d16f1710db01009700104502410110602e0ed00d0ad0201230fc0090810260d410311d0810a507b),
   (0xac1440e300e02114e05e14f12f0770c115d01a05916e1760c01040410791250400440c20da12c0f010300d0ea0ef0f70f309f1340f50c50b91150fe0f512b0391240060f80b50d106813313514011915d0cd0521480750460e70900a30d507904e15808308d1120e01220d01481651211180a714e0fa0c207f0850ef0330e906010513c0b70570bc0301480370b21170be1581250120ce0cc0b21350e314f1650941010950770240ab0bb0270980a916600c1060c10550d00b810216206a04402205006a0000bc0bf0e21640511701700bc06116e0c308f08b1580730a91321570e20710d014510208413514800d13301a1660ae0ab0f905a0b013f0db1700b207f157085026112, 0xb304d1320ce01703c0e509805d09b0e41661020a50830770cc15815a17216b1350b90d708c0f30c30a405313904e0611320f611110b02d03802f0d50ce04d0290460df06b0110e711a08b06f0fa0b80770fa06211a03200210d02a0dd0a214b1430ab07211c0a906a0e81750f71550740820430de06d0c207013516407f0e91790e70f402e03d14307e10515f0f207611f16707300909b0340980bf0890e301a0d711411b0241130d802916515316f07a03f16d15312603610007f0b208701e07204c09107106003b10214815814b0f80f910000615b11901d13508006d0700a806912704706517a02d0fa0e815708914c0c408711808507514c0e41261650f80220dc03c0580c60eb),
   (0xce0f40dc09a0770f900110c0ac00304412507501502603c16e0f213900b09210c17511308f12601210d0c50b712b0840790d016d0691250ee10a16c10200408f0b51630960ca0670200a00ee1600dc0130d203110c0810e91160331020cd0c50fa1530ee03800c0f415b0950680670bc0350f21450d30a40720170e10a50120871660b50b711106a04d07a09902008b0471120fe03d0be0370dd12714617011504b02202f08607e0111790070a90a50f415215c0b514b14013009b16c03d08016714804408c02e15601b16b0e612905d16e0be01414b1420cb0c407e0b90940c301612710605d13202413d12e0930140c805b0ff0c10f11541790b316b15b02011c0010c8114028, 0x1090db0040980b412409817609517905509e0e21590f113e0fb0f20a917608508601502705604616a1590f60080ca16414c01f14610c1390990c10bc16313505602103708c0430380ee1780700ef1111050c61290be0c404501613a1200ee0c304914d04c08d1070a708c0120360c00ed13216611509804307c1550eb12b0780260001721540290531251740d815b0ee07409f0b60c80b712e0cd0310c51120600420400000b011213611301412408902902706d0e405c0d913c06301314b05011a0a31141241060130c208a10911a0dd1060b103503710411a08c0d60a70fd11f14b16c00204c08814f0ab0cf09b0ac04c13914d12f1630a006410302308a0a405011415103f08d0cd),
   (0x1740f503a0c613f13203413512f0350850e00ca04102414404013a16902415f11c0930a917017201815c0470e007a01b0ef14210a0c405807912411b01b0ef07403905d17916f0370cf0b91181331740e804906203703615e00414908107c1350a908f10402a0940ea16003e11e0ea0cc02407015906f0960200b60470be04f11908b16c0630d00da10d0840b31060c506106f01704914c15d0540e105307e0820fd0c108409d13310206412c12a11f03c00d03d0b013b0e717210811016201b0a308a12a09612817505e0681490c10dc15003e14701907b06205617705514e05805f1710e203911d1781360a10980c10a207905a0010a70f91630771770181741580470491270ae, 0x350df08217612d10604c1400b613a0c60cf02f10d0bd1050621120be11a0ff0990700c807d0fb1381010f113911815104008f03410305a0fe04d0a30e715a04808d01b0150bc0390cc01d11f14301810915c0bb17011d0221520a008c06517711106502d12a15c1790f10d81430ba06102a1141790c502b02210606105e07c10a1390bc15815c0890f208815d14213c0520321480c201b0e908b07d0af0210da04f03104c01f07616815a08502e1141721631530630f206f0a006913802414000a0b60e10c31391650e50940f504d1040d600704b06f01f17a0080b21540831450790430ed09d10113501204011209d02c1300d512613b1490b11320d80f216609104b0210251470a7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked177 : Irreducible (OMA.S_oeis_a002893.g 177) :=
  irreducible_by_sieve 177 173 379 177 row177 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row178 : List (ℕ × ℕ) :=
  [(0x3c04102802b05305a03d08408504500406707b03e07d05d02b05804e03801d04e04703904900001f04d05004003002108407006603805c044, 0x2801800703c04402707407705d04606807407c01c00d03c00206805107a02c03203e03a03202902c05a00d01704e03a07704704a05906201e004),
   (0x2a01c07404900905b00206707108400301c04404301d04d05202002c00e07001901505b04f00708704205d02402e03902403005e014027033, 0x4000b05c01301204b06c01608505706706f01404802a04702f03906c01300b08907504305b02907905d01e03900106c07a00504d03408105b02b),
   (0x5c02806502a00e04b04f06307907800808808107308707200d07107600f06301804100900b07d02000705808708606e06201803d068058017, 0x800006207d08805306308405201705705100b04607502c01402004601a04304d07506306b06a07a06307a06d01d07504800001407503107104a),
   (0x8a01807f04e01206904b01706905b07400807404407207403801504e06904008a07d08205503c00001605f08506404806601504f06e008033, 0x401303702407b07100a01506602b01c07f08900900a05400805b03d00305d06508808505e07e03f00706a01c05507506004003b08408706f06b),
   (0x7102d07707206101803102101208807904908502d02d01800206302d00201806700902806404700500502600b06901f063009040035044009, 0x7607b05208003b07203a02605808404304d02e00c01107808208505e06103404604401b03f08607202a02204902305e07502305408901d01c02c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked178 : Irreducible (OMA.S_oeis_a002893.g 178) :=
  irreducible_by_sieve 178 173 139 39 row178 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row180 : List (ℕ × ℕ) :=
  [(0x5c04907e002029000098055043010054091, 0x100e03500307202b08702607f075084018010)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked180 : Irreducible (OMA.S_oeis_a002893.g 180) :=
  irreducible_by_sieve 180 179 167 13 row180 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row182 : List (ℕ × ℕ) :=
  [(0x48072, 0x61002030)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked182 : Irreducible (OMA.S_oeis_a002893.g 182) :=
  irreducible_by_sieve 182 181 179 3 row182 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row183 : List (ℕ × ℕ) :=
  [(0x2e085010, 0x1e02901c0a9),
   (0x5800c05c, 0x2807d07d008)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked183 : Irreducible (OMA.S_oeis_a002893.g 183) :=
  irreducible_by_sieve 183 181 179 4 row183 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row184 : List (ℕ × ℕ) :=
  [(0x1a01201101507b05000c00a04e05f00e01e00606501403a00306004b04901807a01f04a02505900202107d03500d05b07403e03604a05404202d02b05104707e07503f06e00403b00f01002900f05707500b058, 0x3503403e00305c02a03805b01002e02105a06705203c03902401f04f03c01f00f02204d04205604600307c04807d06901b00000401604b07903a02201302803507404b02b01307805804400702b06000803f01e01e),
   (0x7b07407d01c04907101c05300a02b00507702105903d02d03703205b05f01a06502c00302605c01603206e00902302b02003f07900500506201403506606c01b01901307405f06700f05003707404901003406d, 0x2805a06c05900b04203703501900905407702001703b00903402001107900902406204c01407402204a04104e06307505902601004e06e01306004303c02c01603b00102305707401505a06804b03b05306804e048),
   (0x6704801900800002002c07806b05603e02e01102d04301a01200d00202206c02b03f04107c05102000902c03404d04106101403807405500b06e00d06b07406602903806a04804600f05e05705a06305604b032, 0x2106c06700006606900804406403404b05601b01507c06006c02100d07303905f06107003c03903702406107b06701a07303a04100803105705001904602203705200b00a00d05606904b02001504a00205b048039)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked184 : Irreducible (OMA.S_oeis_a002893.g 184) :=
  irreducible_by_sieve 184 181 127 57 row184 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row185 : List (ℕ × ℕ) :=
  [(0x8c04505208602802700a02600802002d, 0x730a209408304e06306c04a043067052030),
   (0xa404c09900401b02a08606c01500408b, 0xaa00a00a0a504105109400f05f0a8008097),
   (0x1306b0710330ac01206d06306b0ac09c, 0x1d06305f09d05202b04009100009f01801d),
   (0x7d01d03207003709c025014064014046, 0x460a502307007b08805a060056073082081)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked185 : Irreducible (OMA.S_oeis_a002893.g 185) :=
  irreducible_by_sieve 185 181 173 12 row185 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row186 : List (ℕ × ℕ) :=
  [(0x5c07906902a06e03c00a07106c04401805a07503401905e05704500600f05400e03007102906601d07d04d04803200102000501602203207607607307904500f06b07906003604d06603501f02201805605005e01e005, 0x600e01c03503d03300e04605005401a05e05506b04d00105307600603801501e06b01f01104203c01f00907003003807905d03b00f02804b05e05305b00b03303f00907706a02b03106f07c00905606301e03204b05a07c),
   (0xd04606d05001104600706d04703805004e05500b07c04405301106107104901d02700d06d00d00106c07606406805c07d03b04803f00407d00e05203007001d07200502207b02f02406a00a03506406703607a02d063, 0x6e03a02a03700800301903a07e00d04606102603504b02802106e06d07402207906003804b07a00d04f03a01301307100203e06602105d02901a02505505707407007905105a03505704a06e01d06000002a03307807b048),
   (0x1c06302907400f00505002d04703d02102f07a07e02407b06002606303205307e07205801500305704601706d03d00e04703b01307e03107007607c03a02003206a07701401b05300207806501206807600f02c02b05b, 0x6a07107501606e05c05307b07100e05400600407401305f07501e01002c01400604b07307701e04301004b01707502402304004b00a02902602a05a07507a06807e04906602106607c02105902b02f03c04905901f058073),
   (0x6307702804e04500701103606c00704e04304f00606004006806203304401906301305001c07a03403f04904c01900700b01a04707d04803906503f06002106200705e07e01b06502a06b03b04705a06706b06e02500f, 0x7206d06d04500f07102b06300006202e05206e00e02103005e06c06d00603d01c07405402304707102007d07302b07d02c03d02705504507506e03a02700f06106503404906805b01e02301304004f01207c03c01e06f019),
   (0x701e01702003902d01303700b04f02c07604a07502907105405905801305105603700606904901d00903600007807701a03604f05302607306301a00307506803104500206d00c03607100c07401d01c00a06600a075, 0xb00701802e05802c07e00405504a06a07803f07d05406206d07605800306c06d05a03b01b02007000105204306e02501504f07402d06903a07804505005603905407603304e00500b01507302902f01d07407400c06100c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked186 : Irreducible (OMA.S_oeis_a002893.g 186) :=
  irreducible_by_sieve 186 181 127 59 row186 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row187 : List (ℕ × ℕ) :=
  [(0x6201c07203804502a03d00007d05403304806703a03e01a07c02100703303e00504406e08608707602200800502905b07902807503c00f01d06702400503705a01904903c05a084051, 0x8203d06503b06406b05404105201a00b03608806f05d06107a03402906006d02307c05b05d07701500b03200006503103901e04b01a03c02804d05807600b06e02103505606507007d06a),
   (0x6a03704404c06402303607d05e06302c00406706407007d00106c05a03b02804606301a07001305200906f05206802b04b03806c05002802607005900501f04b01f02007701106400a, 0x3f07e05908602d02006408808606c07507303e01307b04108706f06e01202508401005107d07e05102307007e01401905705703c02d00301101b01606406802c02200903b01300c034024),
   (0x3200501007b01c08005e02003105303404f00a01105c02d07e01e01c08301100b07201206807e06a08306004c03307804605e05004e07d08000f08702c06700b08201803106104b056, 0x1908001701108007e06502502b07d00507905804707d06b00207f01707d04d01002000807d01c00d03d08306702108304307904a00e03802c03606905c06408508005204907c07d027072),
   (0x5c07b02807502f00d05706304b02603200f04f06400704702b03204402c07100c01906200206b06702905805106f08804e02b06b06f05c06802004e02c06f07406005003105205400a, 0x8202b05506f07701107f07702005b07d07706606903e00306705f06702604605107707906a01b03808605401203102900b04404a04701c04100106b08400207e06f03204e06003e074059),
   (0x3b06e04105d04c00307804603107706803e00d08507603c01001d01b04807d08504405e06505700b01e01b03e02c01b03a01702100004f04607605604e03701407b07a06a01a05105b, 0x6c02c02c05803a06b05e03201d05700706207e01902f04404603406500c00105405608000502e05c06004804305508007c06f08400404f02b00703304c00e02206a05b01905f00503f008),
   (0x7c04104b07200206007808005c03501900901603604e02201802201303a03a00507403700602006f07806b07403a03c02908301000101e05a04d07407105403702908107e05408603e, 0x1d08603203703d01102b07500005b05707405300707607c07705f01605f01008505804306d04106002e02808108801a07b06004104e03105700a05104e00706e02d07306201e05e083083)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked187 : Irreducible (OMA.S_oeis_a002893.g 187) :=
  irreducible_by_sieve 187 181 137 50 row187 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row188 : List (ℕ × ℕ) :=
  [(0x7201e02800401c05f01600701903d03f07d07103c06c00705d07e03e02702b06702404700808005b06f00505f07b00501600101802a03d00601a05001e06b02801508102a05c00d06005100100301a003004040, 0x2a05f01204f03c05806304706506406700b05601a07c03b05503702f01c01a00600402000704205503c07f01606808200107802105703e04506107105507d01e06804a01d06805d01a03e04502c07605004a019020),
   (0x3f01501304302202701600107e05004f08206e06905204503f06905c06804706a02a01b03504c00601c00600c01401703703f03a06f07801604501101506b03302b06907f02801b06f00007902901204d037057, 0x907806a00f04100d03d02f03d01104a03a07701f00804906b01302305a01d06b02003507f03603003901805e00d04d05d07504a04c07505d05805e00d05300201803706000803101705604903501e00c02000f001),
   (0x7202100606a06304603e03002705605605207502007d06f06801505a07504003300205506301803900400602207408106606000606101300000901502608204701f01d07806b07008005703701f028008057035, 0x1806d05e06802e04105600907b06e07b00b01901206c07302002602d06d02600803e05c06a03d02e00901e02802701c03207c02c01d04003803e02407001905e05806403107203c02604d05b00308203304c048066),
   (0x1f07706905b00803f01f05104802c05207f01b02604607d04100e03007500001803900103d06304805103007605f05a07306904405a08208204a07101f03b04405a03705204e03a07902f04901a02902404a05f, 0x6905907f07202204004004102c02508105107101b01003e02301b02b04d03f05702b04e03405a07c04207b02904107601001c04403502403d00304507402003304306401f00a00801506207006001d04c059059011),
   (0x706204706607c05501d05f04705603b04807802e07401507306c04605c05d02f01b05d00c02401402604400c06b06300008101c00c06200f07907903d02501805206d01402c00204000c04307b06305d070057, 0x2806902600f00900803c03603f02b08101903c05e02f05603902605804007501606105b02902f07b01a04300306005203207c00302c06504604102506804a02005d00e03307e00b04c01e04a06002e021048049001),
   (0x1f06f00907d01504e00d06c03308103004905107b01c04607d04002807f03a08200505005905f04305f05c04507f00900700606707306c00505803406500802f05301305300501805904e07c06805606805303b, 0x3500303107801105807406d06e07f05f00e04e05000400703602702c07402a07607504603202c02a06306807005c01603f01e08203602c00d01f01507606d00002207f07505b06b06f06b052015020080006054013),
   (0x6901f03504e07301401b00603606f03b06707305903600408100e06005c07607b04804c05407601606b03203906503705e07506e07404a07507805203001804c05f00102501905303602207c00e013059000015, 0x7101d00c03801204b07a01300302504501406b02a01003805701702e06702a07502201307a02d05504602d05202a02a00e03107206902603203001000e05903a05203f04100407807a04d00702b07d00403f03f05f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked188 : Irreducible (OMA.S_oeis_a002893.g 188) :=
  irreducible_by_sieve 188 181 131 57 row188 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row189 : List (ℕ × ℕ) :=
  [(0x4800103303d00101101406101601407103b01004903905403b03908606c05c05105f00805005607802e02f04c07b01a01d05d01402107305402e00700400e01200d01201306105603503e010, 0x1003302b04506803d07602b02404e00600c00307606e01e05902b04406706606d05b03001902300703e06c05705900d05f00305200a02204006c01704507203503b04901d00c02500807c07b042),
   (0x1805100e05d00d00e06804700a02608105f05e00502f07006907801105b05b05b02f00608103907507803c00707c07807e02702202905e03405708205105508000c08105b07304001e04b06f, 0x4802e04f02d02e06008407a02707c04c03708501102205e01906b08006105300a00d00503206d01706807207e00500800800e05303508702a02a06b00003b07402b03d08503d08500b01700a069),
   (0x3e02a02707204102807005e00a05204404200903108306c02805004804e07c00201300706504302c07006306904007b02506b05503602205505001404b05607205306307d08603408002007a, 0x1107c04800b05f08500307000707307107004a05a04d00c04904302708008305c04c01f00500200c06600601c03600607b01e00606503907c04907f04400808302300200a06d03607e08708706b),
   (0x4406a05e02f05603307105f00804501104805204608300f01a03c07403602b01700703608804703b07b06a06e04000004900a00901602905b07104b07903505d00404d03001c07904507c02a, 0x2006d08003002405b04c02808303402907304c05b05905607606a02002f03e03f02805c00a04a00c04202003b06504e07b02104505d08600103705406e00508504805b02102b08703701c03b074),
   (0x4401b01105805c01204c05906306901505a05d05903e00400606d08801806506d00e04e05b02a06c01605d02a05a00301d06206f01a05200c07400206c07b01e064038000001043033084041, 0x1e06a02205c06c05800400605501602104407106602c01205508207103b05303006f00b03a01b00003c04b02506a04600903b00b02500200400d01f02f04303402806401d03700c030064035084),
   (0x5906c05503102906f01003906b05d05f04f01a03601100905400906303303000300602a06d05707307604502c07606501705a04504808502c03f05b04502c07803800f04e07b03a03906f03f, 0x6f07a07a04f04004501701800901803f03305904902305e07102b06601c07508505806004a04e00404403400607400106d05c02606201708805802c03903900e08706001b03d01c00d06502a000),
   (0x6100b04d03a02d03c07c07a07a08505b04c04a03d07e01a05c04601906e05a02801c04604307f07f03105402007d02200d06e02306204c01805e06007a04e03104904d07c06707503f00b077, 0x3107e01405e08000c04100a02603900303203d02606f06808507903d00a00806405002301400908005507906904f04a05103c02300001008404c03603405b06f02606a06803d01107207002404a),
   (0x1e01e03e07505404a02305000906906e01b07007404407306903807101c03508203607007403807e01600b03a00600205603106804508505305406a04206406904603a079004082016007019, 0x8707400700404000e02008803806800603c03205007e04105504c04806d06b00c03d05500c05006007300907b00d07207e06f00704800300c07d05305901801c05b01b07401a03404006402f00b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked189 : Irreducible (OMA.S_oeis_a002893.g 189) :=
  irreducible_by_sieve 189 181 137 52 row189 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row190 : List (ℕ × ℕ) :=
  [(0x5204c02a03506a05107508f07c03e01a03d00e01c01600a05106b01307d01807401203606c03c03f02106506d07107909401100a08100c092, 0x4107209408f09500607f07600505904f08e03d03202706b07605103e03b00307201905106400d00802506e01704308902706e05b016085005005),
   (0x101503001606d07504005106108802f06605c07008402702e01d03206805002502f02f04701f02105607700a03208107c09002f057025045, 0x5300a03d07e07805303b04b08506d06806905804e08c08d06907704908004d07402302503b05c06206f04501805101604307808607e01101903a),
   (0x8100c05d05301900a03407501f06a05703208205001c03608701b03f04309402701c07208105708501d07206c01b06107007906001008a05e, 0x6209308806a08c00d09607302301200109403f03104401601606b06f04207406b00802304200b02b00802701206704a05c08600400607308b04d),
   (0x8b09405308203b04601605208206c02806606e08305707905e08202803402d06b06405405d01103000304a02103e04e07804506708404701b, 0x1802f01506703a02701508207f07402205f04704607207307604702103208107b04f01c06f02602905806706f08606307605605a096004041000),
   (0x2e07b06a07b09607502404f08902403704403b08a00105a09308703604c02900500708604205800d03007404602b08007a05d01507a001083, 0x2104802d03b07a02905701f08901609006704000404a04c00c03603008101804e05c01800908f03508604c03702307a061071068083028090046),
   (0x1003007201401302e01804e09404308f03a02003c02e03a01900606701c07200a02503b08106003306c06e06400605506705807302408a, 0x9608c07e08703509302300d06605602802506907a07b07a04002900d02402f01907103307706a00408b07f07107306004b06806d045058048),
   (0x8601b06800306605d07d02a04d03502303501a00806000201408701004008c09305e03401001a01c08706108700a06004506409506c04900f, 0x6201402107906309208d05903400d04002a03005907704a01e01901003a02a06d00102a07602301b05004b06b07706701f06d03a04e04c03d035),
   (0x5100802002201507600202103900100a03f07f01506a06d03a00602005208402f03705c07808d02a00c01d04402306808002005206a010063, 0x9501708800b01e09506200305f02e04708206202e08b04c02200b00e00b00908d01b02b02f08401309205001505704404302401204201605c00d),
   (0x4604701506109503c03f04b00e02d00606106507e02200006900e07205204901b09502b06707103803306603306d01a04007502300708c075, 0x4106405a02503508700200e04d04b05702404a00906200403406701104607501a05e00d04703600e09408907505901f09600c04603c03d066072)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked190 : Irreducible (OMA.S_oeis_a002893.g 190) :=
  irreducible_by_sieve 190 181 151 39 row190 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row192 : List (ℕ × ℕ) :=
  [(0xd04f07c0a405e02d05d0230b1091, 0x2701d0090510a408a02a01f0240ac0ae)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked192 : Irreducible (OMA.S_oeis_a002893.g 192) :=
  irreducible_by_sieve 192 191 181 11 row192 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row195 : List (ℕ × ℕ) :=
  [(0x250a506e00601f01d0230380330ab04e0a309500506a07407c04a083053013, 0x7105604b07e00000808f05b04f05f05801200802502608c06502508007802f02d),
   (0x6205107306a07700608b08109501a02405106500f02a0aa0060a204a087005, 0x6409c01d0390a502a0aa08908c06b02803501e09f05209c08605007c090048075)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked195 : Irreducible (OMA.S_oeis_a002893.g 195) :=
  irreducible_by_sieve 195 193 173 22 row195 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row196 : List (ℕ × ℕ) :=
  [(0x6b02604009d, 0x740800a700a010),
   (0x25012081093, 0x110a50400a9090),
   (0x9802207b0a7, 0x35051054009072)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked196 : Irreducible (OMA.S_oeis_a002893.g 196) :=
  irreducible_by_sieve 196 193 191 5 row196 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row198 : List (ℕ × ℕ) :=
  [(0x1208d00a0ba, 0x62002003081050)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked198 : Irreducible (OMA.S_oeis_a002893.g 198) :=
  irreducible_by_sieve 198 197 193 5 row198 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row200 : List (ℕ × ℕ) :=
  [(0x3f0530b304907f03009101a0300450390ab07a09f08c05a07308c, 0x8905904901807405809908d09e06206003705801a0490060930330b2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked200 : Irreducible (OMA.S_oeis_a002893.g 200) :=
  irreducible_by_sieve 200 199 181 19 row200 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row203 : List (ℕ × ℕ) :=
  [(0x6e09209707a0aa06800d03a02408804f01009906003207905e07e03b03205e057073098030016067006061, 0x5b0240850090ab0310a907009307f0680330070ab09801004f06300601607807609b08c044015034067043046),
   (0x2507902e08204d0430890a503b06f0380120aa04c06603506d0320a30780740a501104e02f00300f01e057, 0xa50240a906d05d01b09204105701507a08801b05802a08509500704209809601a0550740a004009206004205f),
   (0x8504c07500c00306e08f0a200308b07100a03302a09607b01d01402c06700f04702606d09506d01e06c07c, 0x3b09506f07009309a08c00308a00007709501402b06806707d0120780a600b01a0a709204805401209e01b061),
   (0x4005a01e0ab01001c0340650720260080010a606b04003f01c02b08d0a00660990500ab09907c05e05f08d, 0x7302806308b03803401504608701300f07603308802203008509609601a04b03105e02b01104909a07902602b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked203 : Irreducible (OMA.S_oeis_a002893.g 203) :=
  irreducible_by_sieve 203 199 173 30 row203 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row204 : List (ℕ × ℕ) :=
  [(0xb206a0a107104d05606205407d00504c02503a01f0a400e01801c08f08906b03600809b, 0x5b09e03d07c03d0a90210b200308f0aa02b01b04f02706e01500804c01705601e06c03f084),
   (0x4907709c02f09201a0320570a10aa0860ab0ab0710a30ac08204f08107308b0a9024, 0x3c0380a407302f00c07504300b01907703907405902c07609807505901006a0180380a8044),
   (0x6609a0aa00905108203b09906c09d03b05c07209600c00f03105109f0a30550460a3058, 0x5f05904e02206805807809808404a05602607a0860430690360af06a09a09203b04d07c057),
   (0x7a02400a03401a0450630130990410930a304109f03a01809209008b07c0a504b084065, 0x3e00103b0b208f0480970770870a90890ac08207c04a06d05308a07304c00602a06106c06d),
   (0x2d09907a09907f00208b03804e00707e00600004805300803804903f061096059074056, 0x3d0480b208a06f08a01b01f05c04506007508c00902b00004d07904802b07103204d0b0016)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked204 : Irreducible (OMA.S_oeis_a002893.g 204) :=
  irreducible_by_sieve 204 199 179 25 row204 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row205 : List (ℕ × ℕ) :=
  [(0x400a604305304f07b038, 0x250a708b08e08b02706e061),
   (0x3109f05c01909604e0b8, 0xbd01c0830550be0a90a40af),
   (0x9504a05d0a408609e098, 0xb10b409408404902307504c),
   (0x380440bd09506a09a002, 0x1f06d0b0097045025088083),
   (0xb40740b40470c1068078, 0x970a502509f08d0ba0c20c4),
   (0x1f04f08907a0070b60a6, 0xbe08005505b09d08504a07b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked205 : Irreducible (OMA.S_oeis_a002893.g 205) :=
  irreducible_by_sieve 205 199 197 8 row205 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row207 : List (ℕ × ℕ) :=
  [(0x1f02203402602400b0980a706307f08203a07601204a04607707704506404e0670a202f05f07c07d01704e05803104e019, 0x2c08000e00d04a02800403b06006e00f07a09603f0ac02400d07004506301b00108d06102103a08909e0420590a908e06c01c),
   (0xa104802402305b0240a800000c08107904d0a004f02102208d06607a03507e01701605a05d03608401a0520060a20ac066, 0x660a402908700c09109a08109e09603205706c0750aa01607004306107d01904a00301c0980520990ac0a704b0790070a201e),
   (0x3001601d04b0360820400950440a901501e0700630290a302d07508101707203b01c08f05d00107d07006908b09d08d07c, 0x1602c03e0a504307d0a801a04006203908b09003407e03006300f08601503e07b04400209701103109406209900e0a007f086),
   (0x1801a00c03f04d0660a405c0a60a809f02c05f04208c06e07c08c0a503f08607a04c03004c07a09101d09f00100e0aa048, 0x1909d02808101b01b04609000108802905908103008408405a01602705208406905103f08b09509a09e09405206000407f06c),
   (0x603101b08303f02a0820650140aa06a0310450340a100005204101c01904204800300b08908f07503f08e05a06500305f, 0x5e0a405501706006009c06809702900f01a0970a708c04b01d0600780530750640aa01705203b07d05f03001a07502c0a4020),
   (0x4501602800e02007304800c08d0980910ac00c03103809e02609f07503a01f00f04501b09e05f03d02c02009c00e01104b, 0x9a0570a709606b03902306d01d08b09000807107c03503f05f0a808b0aa01908a08e01803d0a406804f07900e0140850a600c),
   (0x1a08e07107e00f06f06d08e04500309f05906d02e06409c04708f02708504708406204905b0a005b09707307706502c033, 0x4d0400a201809a07304901105701d02400a09b00b07803608b08508305205408007609a07006504102d0430520a003a01200c),
   (0x6a06405504501f00f00a00902e07d09609d04603e04509c0140090270a304305600202505208a09003d09108200508d012, 0x350a608b03d03304304906c01908408e09706303201a07e01407505b02107302303905405c02e01508601402901408b02e036)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked207 : Irreducible (OMA.S_oeis_a002893.g 207) :=
  irreducible_by_sieve 207 199 173 34 row207 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row208 : List (ℕ × ℕ) :=
  [(0x1308b12c00302f10715713b0470df06a04c0bc03a1a00b111b0a704311c0350e40b101401a10502014a17e13516214007909e1120591810f50080ba10e1a409e12a12802016a0001730df08d19d00210c1330e00360330fc17d0bb0661000a508f19414e03e0ad15113a09605b0ec1650880b103e0dc07504c06f09d06918a14b0b70ee08504f0e105304714713c1580a016b11311d18f19804913704d12a0970800161a80e21520221ac0490220b71a01550060a31741390b10c11761040a60010d807204d05206d0dc14100b0aa0ab05503d0901160490271af0b813d1570951171a509f04c19712f03a19307010606215a11a00110b19e07613016d16303212a0d019e1161920380361440010b111a02213314e05717509607106019e1850ba16c08a0fa07d0a00130da0741431900440000ef0a8, 0xe305c0760090d10bc14302713906e07d14506800c0260710fa01516909200f05e14a0a716e05207a10308b13c18306d0cb1110e513514a03c17909402709519a11e13e14f17014708619d0f61a203d19b1ac01719f0280430a80030fe12e1a10360231720670b70630901a40340761880421a91450441a512f05004b1230c611f0530fe08d13200307419216e03e13d0351760ce1101920c906f07302911b07710d06b1291ad0610a402212313515812706e1a50b71611a51a612c1ac15317602905e19d1500c10fe05a13604819603e13904e0d604317000102106713c0b90cc0d514916607f14106f0c118d13018d0520a611f1490ae0540d316716a1630440f014c13007509700e00d1391210ce0d302f0281710e50a404f0ba14f07900914b02a0a00740700bb1511500f30211a908a1431440600a2),
   (0x15917b00f0c208c0f01020d605703a1480b80c10551a609318716905218611205e0010350321a00c21781a510001714100516201a07d0281910b300d0cb13002b13a02205e0661a70091860d10ab08317a0f906b0f814414e17c08916b09808316e17506f09107c13a10b0fd0070ca1530aa10800b19b03c13808909306f08b1360a716b0691100eb00811610a0221741770ac12507f14e19219505c0c71991020340c719917010301519c0a20cb01e1670c815b17807a14b17c0340771460c70830820331a612f03e19c1af18e1030af10d19a1570950100361a404e1a111b1931151381291581951170ec09703806513b08207d0bd16905900501200603c1941860790fb18c0a919705e05b1a514d04e1360520c012709d08916513f04c02f0d310b1051351390b10270c01600c21660b80710d9044, 0x1061a01a908418909e15a0cb1750ae0c50690b917611402715214b0401a214c13b14a0001260c109f01713206f15d0db1930c715006b06312811512c09a0df0250a21ab00407a0851a812a02e1a908919213919515918d12605c0180c11a90f91740780df0c810a0a700c0bc1030641081381130ad18808e03f04210104a0ec12215e0b01ab0a51230e501719101a0a314e0441791930510150de02704b0531a109310c0c103a1800390e90c10990490a60c80990e000b1010151370fb0bd05816308412a17f04801219e05911b0230f108d10b02606d02a1031371800da0801a40080270d90e50da18002900c0fc03415d14a0931380f314916418313b0a00a91600b90b10bb05109f0f705907313304719612a04e06217915100218501105f1410110730f90f90191320601750970b412006d1350c704d),
   (0x1717a12a0a50ec1770b41831040b702e0691ac0b106112201e08d17d18304c1a502706807d0b51560980cb0db06804609b0781900350690c601a09b1781af16e0de00c0af18b19d1491af13a07f00e07013a0ed1a90ae17316d07618219010b07a0b304903a01a0571150f11010ec15711b0d902604c17d01701609d08b06310209c01017900d09f07a09e0870510000b30070450f90b810f0b705210208907c0f70770e800c02a12407800c0c31b00210ac09810302202502a1130331891331a80cc03615301518b14c09f12500219809717f09e0330e117315c0840dc06802e1511220990250fe0ff0911981811811a600d0500a30a00a006a0ea1020890ea06c0ad00f12900a04103f0f713801c0621a208b16b18b09410119314f1550340261830bc14c0fd14519d0e21550f313b0d602615b00f, 0xb81a40e906f12416f02d07b0dd05c1470c902a06318d01f15610613003e11e16102102202002e14103300704408014c0d015e16000808c05817717c0650a209610d1261aa07b03b0ac1a91560a80c113111c12f0ec00316f01e0ec07b0330010fa13013f08f1531660301a917a11315c0b316000515316c1771b007d08c1120e00d40480f00af0300b313a00500408f12508902c13d1760b215901012903c1ad1a21460ff16619d13105b0ab1360ef09810e1591a00d81ad03c08a1411320f51a20ad05413619511910b0b516d0610aa0600d705a0d30b610a13c0551220eb0df0950850610df1a010e0f40be12a0250560ef13a0880fe0f30ac0501040b50ba08914807b10515218300009b01d02b0d705802a0de1860fc09c12a1710251a209f0df1791380b912b0c10930e804b0210680000bf0ec16a),
   (0x271860b90cf09614f0d901a0f10f008401009211e0910810201a817416e0db09c1a308705e0560d201e0ab14511a1800591810d803e08c10615507810a0d319a18012f14d0b70851360860a40ca16e0d00971461111980a502a12307111700613e15715b01706e00803811d17d07611a0f002616901906011e15204e15218206e1530d719901004309016a0831001a11130f312312900500e08200c0f50070860ee10a0160eb01b0b414814919505a18906007d0ed09d00904a1ac0f80e10831280b00590461621661450f30d415a14801202c03c15405509c0aa1800c91ae13604308c13919c08706811c0fb04a0710ab04e0b31570750d417a14907a15704f00a00a08a0cc03107c10d1010ed0db0d503f0a51220e218e17303a0d30a20c20a50fe0571a510e1080bb1400bd0970261731030d00c5, 0x6916703d07600f0a00a11a505d08501f1a311e0ee1120ab13015206e0860c50c70190a614301e0350fd10609a1850d00870f41131a00160300db0ef11501c03d0e518e01113912508e1a00cd14518214717513b03b0f70e10210a703504c08910718704202e1811ab0470fc1a10921a500e1071ac01c06009f02700b1b01421311200370600a312f1960000db0ff0350481920940e212f1490891340020030c71550f01051541090230b117e0e805309807703719b03300e02616b06a16411f1830fd1900720fd14d07c17e02a14303518f08b1320e90f116110812919711907d0e015e02010608b09711c0cc0821491970591ab04d1340dc0401660210151a113618b10b1540c314a18f17c0210ad0360a20680dd1330750f70e80c112f1670a216311015d07f09608a06a07f09310908608716506d11d),
   (0x7807b02312a03a06507f0350f00e109c0900fd06b1410970961761750b412a10f0cc0521770f609f12213100305903a13d1760430b80d11680420f61ad0f304506c06518a0a70e218516913c0c80b309c19e0821861541390e91570d902e03b12513107503b05605507716104901505300b0730380150bb0c316a03d0ca0810480a51a81670c30fb0da05203204a03b11c0f212704e0cb17717b00606916e19d1ab1ac14a11d10c08414709a0140c500a13012d1620d918b17215119f09917b0f716c0e008403f0f30bf0b606310111807104a13408004015c14b1291720f91af17c08f17c16e1630201a512d00614113915603f10417704811511f0d113e07f1240740ac0c40190c20ab05511e02e1460a519304802e17b0830f203e09b00705502807f0670b403d0131180d20e50240fe0ad17512d, 0x1880831340590990c413b12e0460cd00b15a00c14206b12b0e40650680090be1220e50e304507101c0c600408916e0730a20600a00de1290f50061a102d12e16201a12f0a11170e10bd0be0640d717e1160a90c313705a1171420f10c50cf00a07f19e0501971090df0a512c14c0bc01109b05003809d18601f08116706709910b00913e11f08a1170bc0a40710b102e0b616003904c0120530d40411110491900dc0040080250731a01ad0d206d07219f1470a014b1990bd02200a17d0940e904e1a31610520240fd17314f0e509d08304206b02b0f901a14c0180c207e0770ba0b510e18f1ae0691730c407f06b00108519e0250b109c00406e17d03219511a0100741a81801620df0c90df17a15a0e415618216e14504a1a40610130971690f718811511a1290fb0351220cd04801809d00b1440330f4),
   (0xe20d91260b610d1961640630101ab0f00bc07b1420e304711f16e16412d1af10d1460ba10702e0de05417b05103901a19913f0950530560300fc1ae1140220490a30011981a41050be12710c12413c0e11141a313006e07c0b00fe09f0960d40171411460a90ea1090930ed01218c09104c1820cc1501a911508e1370b60c81711011aa13a00f0350f50f60b416012101d13919c1790930931170f908418416f0fc1810b006611a04807808405504805e0ab1340eb0f01340fe04403407a02104308e00e0be0690c508203c1691180b118117b14c18617e11c0bb04d0391490fc05d17811e0c30c21a716e00101808b08808e1210561141590391ad17b1620090680891760141060480750fa0e700612d18103a0d314513502803019903b09e16f0f619108108007102006e0700100650fb049103124, 0x1f1a303d19f17d0fe06d1640de0a70c710a11c0230e40060260761770ea07214b1aa0130fa0c00c612e1050cf0ad04415e0f509a0551940a60ea02a1990cd0221740d316d01c11f18a1580f112202a0a502e04d01e01e1890700ed0b50de11008b0da13b1a71a108a1911950c513507e0fc12615d0c900f08e07010615f0a504f05e13a04c02505512f00407516a09b0c50f915406904d05b12515210009000f1010e81721110601980a508404c09a08808a0931a303807a12f11710403305b01e0281a714e1810ab0f81430d61ab1581570311a105f0f30d215819e0a71381a51991441331921491420d40840250b51340760a412308401210308701611f08213f0fc15611512004b0b40c909503802d1ad13607312b19015908d13218c0dd09714314b0031a206101218b12514508a06313612c0be084),
   (0x16a10213200818c07f15811e0551a507216512609b1af00507809101d0111960970a21270681270b805d0771820fb00000803105a1a810b1a30d914c04b0801150d41321820330060c20fb08d1a30e312a16f0a30d919003a0d60200b30b812200513d17a18200319f04a12e07811512119805911910012d16700d06b17115016e0731660a408807014309f1a70410b001b17218819a00c16115c02809b01906111f01b0181af18812d0f90ac10302c13a01f0cd1550921400981410401a001f06c0630081281111ae05614104d08208f0ff0330ae1a302113309f16716d0701570460521930750111081b000c1220af03a0061640a00c816508008e10c0e212610c05011c0ea05a0fb0f00ee03e0f41290f006914218b13509910a1a304d14d1340d009c13011f07b08804e07f1390060581860b4109, 0x18d0180da0040c60cf0f212101e0970620d20d81af06b1a513910113e1ab05e16312214e0ad0a31aa14902b11507602909a0cb0e319d18a18a0551741a60cd14d07614e0510d514a09102000f0d706203a12e13d13e00f0e90f211b04600a1430a00e402c10a1aa17f0cc0b201e17d0fe13616f0e216c06501b14a0e30911060d513900d05911d03900c1470960d40e418915b00902001602108119e10511b0090c910c12d0af1500d00930290011440c203301f0ee0720b40360d90b115a04308c0f10430ff1110d013017d16d09111f1680a105d07f12a13500d0a900610211607f0e218f1470d70f401e10b17e0460400fe05215f06f0fe1390ce05f17d1490681121791800a408600103500e10b0880dc16611216818503513e1920910921ab1050db05417b01308b0b218715610415f0c303604a0bc),
   (0x801320b41260e019e13310212e17703111e16704900f00418c1330be0d014006b15206a19617217f0780ae11310e09118c08a0b907702f06103111714410208c14f04801d0970e608015c02901e00c1a408b11b0f812c18c13413b0840300940bd07c10a03001810709e0ea0730cf0470e213604a06d08d08202410f08112317d10415e0170f10040b512f09d0d00b503008710108c00312b0ad18506a13a0f204f07f18500712507d0c805009b1421450130a41351700f40380b102418b0580a90890fc02303c06f0150d60ae0e904010114903b1a70820e00781ae12e19f04806609e0080c20b419d0bb11c17b19c0300291080450590520a704807c03210e04c0c119712c0771000df01b0e601a02705d19317d1a600e0870401680e415816608d0d70f404d06a0d61330fd12a16a0b11150cc110, 0xfc0db18b07504b00e1a51941a204a19702a01707d10902e18c0c40b619903807b02519c0d90e306d10e0000500080a210e02f18916d01217a1211910e80dd0840310e61220e80341910ab0aa0bb05210b0ba0f90911ae14d08b1ad0ec0530fb0de0ec1180530510450b20ae0d206c07d04d05b0b416a01d03708a1040530c107e0d402a0441220fe07e06b1af0850260f119702f0fe09407e0de14909919211317606c03d1180081af0c10f10520780ca0be08307307909f05e0dd06a16d15a0ea07012d1a817202f1051a90b20d01801a50df08c0b716c0f506b0700731401430e818d0c81551881180f000a0400b010819d05f1490d915c0020d119b0fc09f0741661030c90e809602106b18305611a1990590c30b202c0b30ec11008f12c1ad0e516b13a19717e09d00700c004069115077112153108),
   (0x603519818018203611d19a01417f13313002610c0210070af12119e1890c71aa14d14c02a14807804803c06907413a1331420d104a0091060e41190181230e903f17a11204911d0ec14809c0950430250870270921761a20f407512e0d303e0b004415108c09404f0400890f90370070fc1a705a02015e0241a30e502c06a0ba19512e1510f910515515718a15510819d19113c14b0d212e0201180810640380091a502c08a1a717a19116309911016c02e09b14214212504016607f0ec0ff1260d80f413719f1ab0e504400d0b008e11209c05c0b811f00e08409208b03613400d10b1881a113412417805d12e0cb11216c06000a18f12c19a1340270c415216f16b00f0c006e0ed09a11d0ab10c0aa1a316b06001a1720c902107513d0d80cb1831a719f12d0451940b300a1a505f04b199015146, 0x9c04f14a0ad10706e0d519104a0f418215107b1921301740cd03b13c0e71520390011a01a016d0a204219a1aa18c0d818117108919d14a0e70f514814119f0771371ad06019706a06d08917a0681a20430fe19015c10506f14b16500817c0d706e10118109d0a51951451460c510a13516803806412518117f0130ee05911b01904d0831960fa0f40db05309400405a01311116707f1640801aa0261a30e615e19e17717e1650ea0da05609c0c11340cb07e09b06618000213217b18d19b18a0e81470e813718606e0de0770b30e401304b0790fc1ae0390731950a91270e819909b13405d10517b0a706305b1080d50a904111709d1450a718016b1661750b410719b1460af0db0a112915a02505e05c1ab1831860df0d60b414710902018a05a0e71440770000a417e01505a0d901712900506a16200f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked208 : Irreducible (OMA.S_oeis_a002893.g 208) :=
  irreducible_by_sieve 208 199 433 208 row208 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row209 : List (ℕ × ℕ) :=
  [(0x1861c11931cf03f1ef03c0b100a1670cc09c05709114402d05900e11d1ab00b1350fb1230781561ad1c00b50dd0261611521d80630f91451f41d71630c00b005a1310bf1630ed1cb19100b1df0de0630450d918714306a13c0e90bb1be04903c0da1211051c808700d1a91231db03616e1a600e0e71f30940da14d1d016c1d508a13807d16b1f302015e1761450371521f81a914f1c904a06013307f12c1340251b714c07009508317b1fa01f17c19101613310a0a00bd09703e0b20f41410840b510d1041d71ef1ec0ab1cd14f0120061300700fc0371dd0160660350e10c91c418f13001d1f518f0b51420470530de0251400130b11e21750d30650271ad1661ea1500d60591550de1a10b909200201917510317e05519309b00407304700b0931dc14f16c06c19e0ce08e04e0d01ec1961e31b81371b4, 0x16802002012d15a06116716717716a0d31481fb03e1be03019c0c110912313b11619817c1e411216613b1cc1020790ef1d11080ca1d90ff0db03f16400717913800d1d218d0c61b50cf04f18d19711a1da0fd0530c50881231520d20491871a80c31c11591930911420271d50ad07302f02e1c61a80700250720050dc12e10c1ed18201e1ef0391c71b20d419206b13f1e10fb1e803615e02915110503c1ad0da1161501890611b404e1780471fc07d1600c51811210bf0750f31410c41610bc0ab01600b0111480ff01707f11a15f10a1711b904f10d0960d313c1891ad05b1011a403a1731d10710521ce0e50500341ac0e202b1180a116e1d30a709610f0761ab03e0fa1bb1cc17b0451eb0e61190331551d31af13f0df1dc0e204615113802e11d15f10c06f0e80001181260881740e11b20f109a1d8188),
   (0x260a517b1a31fa1a40fa1491b01f516f1ae12311509f0020f509e02d0d803210007510c0c403308d0da04506c14612015312c16710e07f02610500a1a81680e20580630be0fe06310014c11a0140e109207717d18816416d07215d19102112118416007912b03a1b80771f61570940e81eb0e500503810912b0e90cb00f0370a413c0d411b03a15602c13c0f20d01201c91780ca15f18b0aa00502908a0671a216b00f1591751bf14d07c05a15a0ae03611616b1da0591f208f12e0930cb0d517817e0ba0201f61900551850fb18d1c71ee12d1911be1b50d915705a13206909b0f50f01cf0f305a0f805e1cd1610df15511b07c14f05e0bc13b04e0bd1ea03c0341a70da1c30d915c0630d90f10d913e0e61a414d1941df00d0f402f05e02419f14c1bd1ca0b50921c818218704302400316a0861fc03d, 0x11e1eb14e05a03b11108c0761ce03a14109115a06e1ba07001c19d0bc1170810211a61bc1ee1c11b20ce17310600716c03c03508a1c211402e0eb0f61270b60f00c30131561a712d1a216a17616515012f0301c60f10a303b17e0991770c61f407b09d1150c91a304a1b80d61d01f81b814719d08c0f20c91f311812700b11816913012d11e0160510b20751740561311dc1ce1230fc14c1b81e70ae1360471500d50ef1cb00f1331e514e10f09c1fa13807f0c616a0ff1dd19e1a008c1190960021d41170c600e12f1001c007c0ce1e21160641331a51161ef12401709b0a000a0340191be0a513616f0a613a1e110806608d00809319905308b06c06a18306a10c1e90291c515c11215105117f1891cc1640d10c100a0771080e70031a61df16e0630ca1c10ed0a500e10409f14e01101b0030af12e0e217f),
   (0x1504c1700250a91ef0d30011b50f01660671c603f09a05708f14816602606409e0da1a80ab15503009711d1cc0831ca16600d11a1e21dd07c0df1761f205a16c0d71301c615f18308914e17411215606e0b001c0780ae05b1a91a41710b91800421b81e40661af1901ca0e217f0b004b1851f11bb00701c0240cd17e0830281431cf0220a01580f20f81050121690ed0da16a00316b0290121c013b09a11a1730bb1e10c805006509a0101380211ee16205f1c009a0e900c11f0a71350c417701701918e17415311301806b12700c19302612a14a03f1f60141691731ed03805412403302b12f01f1e50b70bc0e11b81aa0b40840941c412c0f508a0ea1a719b04a04e0b41a017e0ca0571cd1b91171800751301b41ef00014717206a1190771c40b819106d1e11b619a0c30b30201721450921900cd147, 0x3306717d18701707c11517600210203803f1ca0741c30410b912812503316e13d1a213a11e1fa1a71b80be1481660111050a90dd1bc07e02e02016f0dc0170880821da14919d0e002813203218519d0220fb1871070d719f1431e803813401008c13305312313308209c0510ae0e01ec03d02e0ce0f013a11917b03419a0e80201ae1091d70f21ce0af1120c500d0b411218e0c30f715716d11c1040711231951a91611f204505703e06d1d011306b04103400107119c03c19403008d11a1c01cd0cc0891d51311f70c702c0251fc0830750621c509607a0b511f1fb17907d1c80b90b30f11590830001800cb1ed09811702a08b17a0a415c1a201a0181211b10591281e114115a0910e509a0a40800f209513b06811009318d15609908203804a14712d1f500e1ea13f1aa0141f208a00309b18314c19c16a),
   (0x5302d0c70290270fa1f40940900560cc1e50ae13c00b06f1b813f12e14b0470f11230da17c04d0e40a00dd0a216e07f0d11760431521d31a10011b30e81c405e1d20251e21431b40dd18e0461e110c1230991bd1141d50381091360e31e914b12d04b0211da1a80721620f00330d51110fb1c31e207f08613e09515b00100108e0ad18009c05c0180681eb08209519b0341b30350a91d50541ec16a1820ef0570bb1890180310861d80ed1b80d113c0c91530db04918d1801801a019213d1b51b21301ed1240eb19c1f71990a418210f0570bf00000e17301f17905806c07f0940901db14412a1d10951691a70f90091030160f20600fe03f13d0871a51b719a12217c0d51801ab1ac15b07b13314c02b17f1e10151090ba11f02f13214b1d70360d710f08e0411c20ee04c1d01a80341fa0e20bf1ca080, 0x1291230021920e503c1ac1330d71050cd0be0a905f0b30c71e316517200a1701f90e80750831480390d006417d09000a1ce0820d30be0271e106701018806c17c1a608a1881850bf1490ea09901c06006e1430b40eb1a51591370b61d81000951b00501320d51fb1041e21451ba1050fe0491c904600d09d16b05810119b0fb0e91a41dd19001a0811101e21570761140431420b00320b000b0bb0bc14e0b11f10c21d315c00515d0520ec0190d70920bf06e0ff17e05f19a1921821ac1951d50010b61251f70890be1f21cc1ec06f1461e200509504e0a60420731001f61390221891f51520fe0e90db1971bc10111719101514c0781620ec07c06e1390f30491b61111591471d61dc1591d507619c12c0ba1f90a50590051141bd1e316c13a1721c40de1ec0701b819603104819102f1d817f1941731e70d0),
   (0x1b016e17a0d00b90480401781901ce1000b50b612a05709e05f0950551750af0e513812f1d50c600b0d214506100808603516c0bc1451a208e06a17218b0750800ac1960c31331911f40bf17514919e0b512e0bc17a10d14d1c10dd0411aa11c06f03a07e02b05919902f1ee18503f13015f0d902a15c0fd0ee01d1660e71840d705a1260e31df1cf1dc09705209e1d809517f04c05501a1e61360c01c40520f30830240bb1280840661970d002a0ae0021be0600d91ca0ce0dc1ac1821f31781890711340560e017f1a91eb1f706818a06f1681ce0521ad1b51441ad0af14207414006a05c0570e602811710a0ea1c60821bb1dc18f0490aa03a1f904e13a0661741131e806411e0400161e312207811d02c1e00d31e204608e0060790ea0d71e016718a0cd0cc17e1eb1a10250c710b12e1ba1e804b04d, 0x1db00f1ae1de0151dc0e10381f00d113316c1840351540cf1710ac14b1440df0c81000d71cf0bc1ad0bd18d0b90e50ae1f60e30c61f00be06e07a0f700313812b1df1a515a17d0af0ab1070d70df0fa1230451c31ce1f903418e09f1cc0fe14711a04609f1e00161700250c606808a16a15e0080fe17d0641bf1dc09109a18d18a1e518b0b40081c41cb13e0c204615b03b0f41550e702115400912d0fe1aa0a10ab0e301d07d1c41f90090221a01b10c20030970b017a1c814615e15908314c05909b17017d04d07f0861200420b019b08307a0b604f0870d41e21030461f700d0be0b30ba0fb0c60411931dd05f0fb1a51f01be04710206c16c0680b605a15f08b0ca0970bf0f202b0f80f10db1f20821fc10604c13d00c0d006402e0f70430660f11f51801151a912e00c1851d20de03516208f187084022),
   (0x1aa1b21921751a51e10d51ec1551620641490211b40db1ca0fe05000701d0030b208f0861d51290431b103b1eb1eb0671630551b703d18107813611009819a0ad07614d1e10d701d0a50430c00210dd1941e81701e618300b0a30590760ff1d305718d1d008f1f70bb17b01a1c81990150d00680cf0f914b07f0e513206d0e113905a1360e705f1a40501660aa12210d1c019807f08306d00108110610b1ea18d0c71551051440241271420d107b12e0a108204c03916002809105a0fe0161510120821981591d60ae08d1071a31041830610ea08c04b1b50421f303d0861f30cf1c31611a51b301b1dd03d0651710281601f80b91ba0f90bd0351e71cc14b0f713106f0c913c04108a1ec1d91fb1340af00c13218604806e1711bf04f18709a10c1b61d71d40c616512805204315e1161a30b51cf004181, 0xb20e11c316f0660970780d813e17e1a001f08b0400b115f1b30861ce1120f209402b0911cf17d0a200d1821411ea11b0d10361060bd02f0df0320ef09e0fb1360491aa0a70db03901911a0a611b00311219e05a19e12f0ce0f70701ec0440981d805f0370490000fa0d90551ba1b903918d19f00b16f19611805306d1030071b804d0210291030620d31b51bc15316b1a401f17804415c1230b71800630ac1970580661c21c90c016d0dd1360970820871a70651551bc10e19b1700061240bd0260cb0a80790010bb0801ee0391180ae0a419c1860e10480451581ca0a312a07c1be10b0f20ca0a60fd0ff1df1d01d300e1d60fd16a07d10d0da0bc1511ea1e91ad15b1d90ca13f18311110500802a1c01211dd1ab06a1e304b1ea04b0961e117c01404313502605419c0871ce15519512702d1041690b1173),
   (0x8404a1a01d010f09b0cb0d91450f110f12d1591f312800f05c09814b1c30401dd09a1ea06f02614c12406505e1f609216f11f1410ab04815d0d20a804505b1660e71310f814e1821c318b1aa17807d18f02718c12609e06c19f04b12415b0391e208c1b617616a1c81700df0f309f1960ea13200a02b0ba10419806308c1981300161830560820300071350d309f02f15d06d05e0cd0890ab1621841f60d10931e20981660d40b30130b002914209a1f019307014700a0990e41f10291d60eb0d00f306b1b009808a04a1da14803e1720e21ca08a0cc1c608f01903c0911e401b1080f913202b10310f13a1e506719311d0161b810f06514a0790e40e118014e06603203c00104a0bf17919e0b70a71f10060c11f110207303214a0a704012504712b1c30181e01840c213e0b70500d412502c0b81590e5, 0x621a610a1e019207600d1e000c08105312e0530a511c1540a310015701c0671c80d714d0561471ca1e909a14006a0ba0e416f1211e917b02b17f0e90ed0260821a40f20211711981511cd0c216a09816b0ea09507306912d1381e60f81cb00e07019b0270e807b19c0aa01013908908d10d1381311a81681af0a80f61bb1d51d30de00d08702f1600651a009c0e20c111913f09204d0f60830511c208406d1cb15f15a15b1321ba0750010e714707a0160b21c91161291531770ce0c31721e915e1d500a06604a0841620891d60320f60d71c90750e11420630c01660811740dd1a015914514f0561621081c212901d10212d0a209517b0161ea06a18b07908508d1331d306d0ef1061391a11961730870ef03b0e21580ed0b408e0d11c71ad02300e04b0781d617816207808702f1d50cc01406219f11b16b),
   (0x1e809311a0481c91a313716d1880c81e013918e03c0d11591051321ed17e07119617d00718a0e80000390471ef00f1220f01cf14f0bf0c10af05f0aa0e306105f0930950fa09a1de1c205c0c516d1371970c60ba0360d60f80cd1d01161fa0ff0b21321700ad01b05808d1751300600e01790b106614e1f117012d00b18f19007408312e1cd09c0070471c705605312e1430b814306b14c0aa03a06b0fe1bc0d511a17a1bf0f017f05211519e0cc04e03e1a713403f0f00da05015802307409b17d17511619c0541de1e21e00f819c01c14a1e008504804b0300751730591e20e91bf1411850bb1e31f20fb07a02b0231091d20c70fd1b31241c11970770411fa1361880b411c19f12414316d01e1fb0f009c13c15c00c19a1040230040e402d03a1e11a011a12c0f50de0500d10100f412c1380a70e4130, 0x1e70d115f18b0801c511d1c801600706e0ff00509819b0a516513603b0d41a70fa1961a502d0ed1c307219d04c15e03405f05f1230e81aa05c1650a01781831c01c007b1681a70ab0341281371d20f61f51e811816b15401409510e05f07918c09815f00303f00a04803304e02a00f08c0a304f0bd0840730ff03402615f0b60f215f1ed0c714a0e10b019a0340fc18807e0210e20910fa1750220200a31cc0451781b60510a413916c03c11e1c503a0ac1c21d81a714017918b02f17803704111b1e205c0950cb09b16716f0410651430440c811a1171ca08a1f012704c1681cd0f209b06c1c81eb1bb1101c502515c1060190ec0171b60860d101e0e91ed1080671c91cd0b216d01d1160461bc09d0bd04412119b0811871491100d80d31f412513206d0d91130c91361f61d20a201602219317809c10d11e),
   (0x3f01e10b1cb0f20831f31ba1ee0950f809e17614a1420671641c41ce1fb19c1f71141391f613613a10219f11b1981021e51da05e04f0a81290a70ef01209707107d0e81b71d50ae1f50b91241dc1051d91e91ea0bc1301f109018012901c0391fa1f71ab0920da1b50ed0f70aa03b0e01db0ab0f31a51f108618c1f60081b41840130d515d0de1720ea0951ed16903815d0dc09a02a0570360221551620a317e03b10f0c10b008c0ca0ea1af05b0580f515305416409419213600e0d51460d91e41510620eb15f0040100d906006c0171e50691110731b60d20270950cf1940da1421331761361a20661431d417208a0ad18009c0a90621a81040d50840f81411c814713605707904a0210cc14210302d02906d13a0f018101f06b06f15a11c0f11400fc0c01d31c40341c60a61970bb0331be0cd16612e, 0x1ab07a0ba07904010403e1a41a019902718d09e18b0281591791e619104518104917104e1ec0e31a51841181f10f016d1471d713c1cf0010940600d71a910406b1d30b41cc1c90210381fc0fd04901907606c1da1f41f40311c404800212d1561560c10fe0221b70950261950f61e81ed08417115203c0d41cb1e911711915205a1aa15e1ef0c618202a1b31030101a719412107c0801aa16207e18a0260ec10a1100fa1f619b0a80620d21f516911d12f03f14915915d1f211c1660540360be00708c07a1bf15704a10f01711d1f61a001a0bd15519d0650b315610619519c1a60351d216c05f0531150d20ba16d1b40d51b00451dc19e0180b31111041530e51251e51e41a81000520911d91861bd1cd03f0530c117f01502e0a61ce0400ab0e21ae0290a90af0521be12c1920171040d51a10c61640f0010),
   (0x31e20b409507114a1831a510d19b1a21d407c04109c08a0330480921e60181f20451280090ab06e1a81d30f904e1e419c0d30001a90340141cf1a81ed19d1b11b61b416d0dd1b019600c1c302600617200419e0aa0bd02b0250071331f81be1a41d113a1921631201661a40dc0a01511f30be1e909502d1e30c60a20ea0471310c016917c05a0010c614011111605415c00a13c13e1c80780ae07c1451161e31620fc1210851680a61620721cb12d11307f08019e1000fb08507317902c13111903706513916916619d1440bb19115510d1be1b91d81050a708c0e200a1e504218304d14513a1a91560401780381a602505f0591331b909505301807d09e04f13815316b0b50fe16a0d61d919d18d0de06005417b1181fb0250551cd1810601c61a503f08a05019204f0231660a806b0ef0c017c0df1d3, 0xf012b0f50e918e18d15303502a0b80ab14c18f1dc1f71070bc1ed1d90b800b07b1b91810610fd03d12e0350880fd0ba1820691a811c02f0130141c80f818d0b406905712218f15500c13710407d1c31031940b403e1e70521d30390c40460161550ea04b0a11ce11302b09618a0981490d714001a15f0301e21251ae13a19211816f1c70b318d01504e07318009b0b510a0861241730561440601e60e21d31230850a316504816c0570dc11d13f15a10a0571720830d105b0b119e16d0440271800cb18609a01c02d09f00a0a611611604c06605e05e0f11770d01750bf0de06f1e613a1f411610d11306b1c70590521ad15211f1ec19119711307f03f0361180a20eb0871230d60e900f0361471ba0451ba0210d01710031df0ba0e91971811931700831af1fb19704e0f01dd0f30e00971a51ed0c61a61fc)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked209 : Irreducible (OMA.S_oeis_a002893.g 209) :=
  irreducible_by_sieve 209 199 509 209 row209 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row210 : List (ℕ × ℕ) :=
  [(0x2508105801506705909308e02d0a702000108302602601307802b04e07007207a05c03606d05302100f, 0x7103400707908803101e0a60a207309a05d08b09b02a06600005f0a508e0980a20550a305905c0350ae09c),
   (0x601502908008907303f02d09300a00a02f0b009302f01802001a0b007501d09f05b00904c05e065056, 0x390ab0200a10580a208301204e05d01201909009a0b000c03a0330810a70180340590140a50a00690af036),
   (0x6109c0a407005c08105504501203509d00f06501002200f01501601804e03a05800905606602c08a0a6, 0x9d02504308f06809404b01e0a90a801f06202907d09602807005d04506204f08209406d00508509a091052),
   (0x8609201d00f02406c02800d01305805f09f05e00204002603006901e0a60850440110ad0050150a2009, 0x4701a02803607306601b03e0ae02109b06f07009005903e02904f01d04807a0470290b007506709604002e),
   (0x2704b01c0a706409b00605406a0af09100300b0750000050460750990aa09b08203c02309805306504a, 0x4c01f09c05207800308b08100009603f09b01d0a907001804a05e02500e09101902000901806a01c09c046),
   (0x3603107805b0080810a302602d09801301003305b0330a805e08001801e0760a702502308602507c074, 0xa705806e05b02705e08f01a04e0ac0910a205504d08d0230b402007304a08508f00a0480aa07b0b3080085),
   (0x106504702505c03d04803408b01c0a403c04f04403e0ab02e0620530770a902901304204a06009e021, 0x250b00a207203e0a901901407307304109904f0a503301907902409808d05909b07a03209e00c059060099),
   (0x1107502b0a906202c0af00904408709908705a08a00f0aa06d03601403101809002705907b0970a9061, 0x260120b20b209206806f0830ad08b02f09307a0aa0a70a806102f02b04e0a601b09504507d07c0770080ac),
   (0xe0ad06202306f0b40a009c00500702c00f03404a0b102e0a209f0a806d03605409507e04600502c08d, 0x250410a903b07002203502605100505d03302c06807004a09305007c04c05003306009609d0a5083040005),
   (0x4006401d04309907b08f00c00a0920950b301f0a209801f06502503c0510aa00600b00c02a00404c06a, 0x9607603309906a09c04e09c05406e01a01304003204106700d03c07606508b0750460050220680a20a5025),
   (0x607709c0500af0320a405f09609305302005d07302001006401003c01407b06402b07601705f03e08a, 0x3508508d01609e03a09709601a02d0240130720af05309405406b02007605702305f09f03f01f03902509d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked210 : Irreducible (OMA.S_oeis_a002893.g 210) :=
  irreducible_by_sieve 210 199 181 29 row210 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row212 : List (ℕ × ℕ) :=
  [(0x6b0710040030930620a603508901f0a80a507906005b06f032048, 0x9808702709f03d0890910630930550ad0bc0b205502f07a04b081063)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked212 : Irreducible (OMA.S_oeis_a002893.g 212) :=
  irreducible_by_sieve 212 211 193 19 row212 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row214 : List (ℕ × ℕ) :=
  [(0x1e09306e03e08507205a05b06c06206a06701005307c02301e03b02908601905604506e03a01401b08800707104f00c01802a04607d00007707904205a00a06105100e06408006706f00504401604506109204508a03005e026009072063078, 0x8f04100203f06500200d07e03903e03809105400508603104d02305c03003f03001f01a06f02303400901409007901607207400403906a05402e01700b04107707e06608502d07702b01300c03608206003b03307007500006b08205c01e077062),
   (0x5305b03508b07a04907505c00e08905b05c07e01b07202208707600803b03807d04508d03901601400f06c01307c07e02006e03103708602105505301200302307b05508201405d01d04706707a05601d06f08e00306303908c06b07100a057, 0x4601400908e03205d07a00004f00e05806205b06503800000f02807e07300101506a01403f04104c05708e01e05a08b04103503209001808501103b04607303a08006703a06005c00007804a03903d02604008a02607d04608c03302007b00c033),
   (0x5003508b06404505808a01207505802604402a02e03c01c04f02205304706e08f01906a02703403807d00401006105b00902804906009300a03a05605201c01602404e01f01108808007601d01b08f08b07900103f08004103a06c02f040006, 0x2c02605e01502204d08900005904d03d07704a07400b06607400f00e02d05903f05104401102806107503e05c04e06a01903803d00d07305806200303209003005607606504b08401800d00601308a08107101e01406206707002105707f057060)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked214 : Irreducible (OMA.S_oeis_a002893.g 214) :=
  irreducible_by_sieve 214 211 149 65 row214 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row215 : List (ℕ × ℕ) :=
  [(0x7207006308e06c06401200c05c01303500709202106608c03d08906204807800d01203108507e04708602707006703707407900001301508f05206402306f01805b00106e03d03105604f01001107701f08303502b, 0x7c01803809a07602704508405e03e08808702600308602105902205807d02705103602b07c05607f07a02606403d03d02301108902c00907401f09701d08403005405409002806401c00508107409c06004d05a08200b),
   (0x2f09b02406904503400306a02005006b01808f07f09104302507007006407d08908b06400108b00209b00704105606106e06107600001303700804f05c08a08e03606d03c07104b06300a09503706a09904d02d023, 0x1207305e03505b09600309a05104a06804904604407702608001104402606207400008003c05e00b01b00208a08000700201c03205306509909b06305005a02408308b00501909c03803906702702807007a08f08709b),
   (0x407c04903503306907304b08e06205f06604d02f08a05704306807102308709503b08e01709a04d07702c03c08703d00a02400d08609702b01106b07003805e01205a06c09a06408005803808707400609509805e, 0x7006f04806701b00c08507200300a05303e07e07b08107108400500301d05b03305106c03e04a04c08803303408900609303709301900206d04707908606e01505701204202402106603b07209507701600809b07602a),
   (0x5000303e05602408701409901c07205b03303608405403102700b09700207704802200108e01f04b06500a00602f07d06205c06708800302601503300c06600302601208b004036056028079081078087086069018, 0x6509005505c03407905a04f09003c08f00a08b08700803009802006901504e07207506b05402c00207904209900700905607004f07e02e04d04503e08502c02a07201908304805501308807005e01302301506d04b044)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked215 : Irreducible (OMA.S_oeis_a002893.g 215) :=
  irreducible_by_sieve 215 211 157 58 row215 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row216 : List (ℕ × ℕ) :=
  [(0x12c1100d006c07c1190e21030090d41771551bd1141c91c501a13d06607418b17c01910f19f0de0a516705b13506c16d1c202114019a0ad04c17e17d14802f19104a03003d01606d1200850761c505b0801c619008f16e14018b0cc09c04716217006f1580a51ad0ab0dc1a511a00015b0691a615f0ba11119219f0ec1b315c0350270a91a51c613f0bc08d1af07211f1351aa0e00cf1441bb17b06a1b30c80c518d15e1980bf03a19b06f19604414b1c60300d612810219a13711a0d90c81670610e80170e409f0141b91381550bf12c0f70af19b1a60021560c501d0cf0ef17c0750050d21561850e400304210d0a30b40eb0931521a517a16d18219f1a51930d200b09514204e0431560ca19412319d1401a21900610080660801820c00fe15e1110590060cd09a1690430711981740f00bd0250db1050200e4004108132014101, 0x991400261690c219911206c0571980fb1cc1a506517e1800ec1441331a419e1860540670cb07914415916a0541290520d00ef1510ca0e10300f91511cd0eb0381cd0700850b11cb05914704a1090e808401d16c00e1c30d915d18711512d1bc03a0ff1671690e60a51680e004911514600e0941a404b0790580d90e406c19e0230be0000cd0a411907c0760791190750780631c703b01a0fe08215104600312e0720730270c117e0501440480c10c510319007e0010ac0f00b917c14a0c30841c81311a417709f0f504314613500e0af1a61450a31730a50bb1c013a1961200ab0ff0230630ca0f707719a00b0fa0bb16a19712119f12f0791c217108102710f04f0791660b213b02409808d04612607a04d1bc0b50291b00650e817e1800bf07f14d0b40fc0d40d102d1190c31560ad0241450d71880440d111b11c1a700c19102b1b4),
   (0x291c50731a00b006e0d71b713210510e0f80bf00208b00216a13500e10913e1c116b01b0921290af0b40650bc0e60870160631220b41631ab11d0d21160830901990d704813f15e1a61560af0b609917315e0ae0e10600cb0d30cd18c0c50400fa0211431810d60fc04a0320800eb10219d09b1571510181020d018c15207a09707304b0ff0c60ff1c907a12010a0ec1a610f0e600519005804d17001207112a0330cf0a803a00a01b16b1c209c1780850580740ce1a002218908011b03c05a02f1121870131190860610741b50ed0a417219702b1af01e1711980000820550ac01904d1160e01a51450181091170c010802d0ba09201d03a1c90f407d00b1920ac12713217812b0e61281bc02a0bf02714803d06d0770e718e18416d1b91400b00ce0a90ed0d60e91160c005b0ee12a1a11680481c805f15e1481b914a07e079067, 0xe70fa0dc00512b01b0c90b30da18609301105f13508f11316318b0c11410330d21c81b201a17105e0c107902914700e0850470181771cb0830201ba0aa17511917716a0df0c116e1ba1090070ff19010018e04402815012a0c017607118f1481520b116204f07302f0730060631391b918b0040bb09c0a410001b12b1ae0670651a614c08614e05a0690de16414d00e12d1211070b40891a910100a08c18d07a1be05d0870c20c616d0d717c0ac17a0fb08b1740d401907611d16010016c17d17a09a1a804507114109f1b30190ea05c10909e11216f0ae13905e17e0e71610881380fd16411405e1c210414007509f12d04c1b01ca06b1821b90851461c61b612d1020991c40ab1591a80860b414518919116f08c1331cc16f1c913d02616c1250811240de0fb1371071320601200281ce06904013e1651cd16c18307f1c618006b09e),
   (0x14517217e19107808a07a11e07b1880c11420760dc10b0c915d03611c00d15a0fd0191b715a02117b06f08f0a614303c10617a09017d0c508004e03f07d01d10214d1c511019d05615516c04a0c818308408610c00d13f1a300d0ec0ad17417a18a11619c1c00fa1a30741b41b90f910115d1b91030970e71410a31c601b19b01607a1181860cc0f40c40060cd1a70cc0b00d110400a1711cb1ce0b403206314803b0f51ad06e0570c70bc03e0bb0880b619410815714e1980361200e20d809a1390f119215010f00d01a1690d513c03a05f05502e1001760fc0021921780700631b31cd1ac0711080d205f1741c10410c60800e313c09a0bd1620cc0ef01301d03016b19a0b51381170aa0ff1740e20d01c90a51a51ca15b0bc1c90d90281ce03f1781a71cc0f618401d0de0551b515f0be0da1c402911111412711b05510407a04f, 0x7c0f808c1120220ac1c717c0c109909b17d02a13f0ed04600308109a0af0fa08e19a03810d0a01231460cb0ee1310030c51ba05e04e0a504e0d90bb1281871291471c20c41230531030710700bb1a81971930ed04811f0061111390620fc1460f30bc03e17108b06317a15e0500bf0d20ae0d818e0500e610005417715800614c1bb14919d01e07d12102a04c0580dd1971370461630990491690a31830b21810971940e81a902209b0601cc1bc02f12718506b0a707c1c505e1330190140d00641b009d17c1130ec01a0250b40080e80b00360151ce04a1c71c60011810eb1b516f12315c03c15d09c13803e02a1520011691810bc0411a11cd03b18d15c06812807c0f70c91850420ba1560900d416118005b0ff19e1571050130820ca0d017718b12a06204c12b0bd0e51bb1aa18b12715218a14513e0181880fc01f117046082113),
   (0x17c0891b70c417b0b70b309e1b50e61b20ec01512806f15e1b01190420941091750a907a03b17907611b00108c1bf0aa09312908d00213b15c11b12d0260631820551321801010c418500316d07a00914d00402f09115301f0b30af09e10400c10613019e03d1600c81471b90290ca1c81a513a0fb00608f1be13f0f906604c0350750e40771ca0a70ba01e1bb0130f30f91c802812f03916716715d09210302d0bc1501660a11041240930c412119900c0781951450d40f306318903c11717f0e317711004e0520cf15608804b0711150cf10914f12417401b0f402a1761c612d0da13208607b16509a03101e0e00fd03d0930910cc02c1a607711909017a18c0070630240ed0be0f204100506519200d12d04015c03f03c00a0fa05913501a0580970c41541251080771120f204310500c18a11115d0600cc0df1701ae109186114, 0x810f0a811c1081350160621310290141b51330fe1ad1af0ec1c80880e51491850d410512613804518d01e12018216a12d1260a70681910ec11f14f1b801f0d60d504418501809f13f15f02313b07810a00306f02313f04b0fa0091b503c06e0c80c10990aa0741981061740f203603e0e610916118a1720d71c709e1360380ac0af15308a0fc14709c1c010401605c1060471101001c316d01607b0bb12505d1381c60201260d40aa0b502f18407403614d17d17006c12f19917c02204710b07310114501b12804509c1b51300080971c30f218217c1501420340c11550010d21ab10a0431010af0510771950f70d816d02f07002a07205003e18608d0710580980460821411aa08d08714314f10815a03f1871bd01d0c61060df1750fc1871a809d0b00451c704c09a18d0b11b20b513902d18102d0bd1400301a609e1bc16103119a),
   (0x1430ae12f0270d20511480de1cc0c010c18c19b0e01b90500971460d115e0f114a1bb0af04310417c19417010013a0b607102204b1770ea0380d509601017909a06b0c30be0520bc17f06b1830311621b915e1bd1bb0b90d20be0151490430a20630eb1c01be0e20f316504501401e10017002d0a416b1091ca11e0a20e613f17f0100f403212a17b04c1c60ca1921bd0c00f902b13315c0d010e1210971060a10ad1b910d19b1831cb0990520ed1390bc13e0251391b50e10310ed1710f91321c706102108e19a0680f207a12601a02810012104a0631761a901809b01b0110200710bb13400905316e0e613706901200407d1b91c11560fb05e00002204d14e0150a70ac0750870cd0160b709018716e14805612508419108807c0a11820590b40101a812001f0b30f10850bf03f1870a40ec0f51ad11c13b0011010ef0bd1b2163, 0xa91291be0840761c60391a50ae0f51b709218018f0471351891b909f0191be0310290ff1510c418903514812c08b0040cd06810f14a04a0dd14b0d10e716710a01e02e05d1611a806814d1970151440531731a61a610e1120401731701941301831401b60a113519a0691410f10ce19801618214a0020820270fd00c06f0a31990860340f106103c03711d0400c50de03b1af1970cf15e0910a617c0b40411930c615116d04018f0b40c616f0cb0e610d10504a04e0621ce1290ce1790f510e17409203217d0e30e61a81a806a13e13f0dd0df0f41820a30d807201d05c1bf0d31c60b30f70ea0cf0a50d301e0470fa1c20de19c15a18a0e81090720551250511361380890b50e51b718303912b0d202d11511e0030c50ad1790e70d211407b0b217508e1520ff06b1720791460de0db0b117f13e17908009008b17a0a31210bf189026)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked216 : Irreducible (OMA.S_oeis_a002893.g 216) :=
  irreducible_by_sieve 216 211 463 216 row216 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row217 : List (ℕ × ℕ) :=
  [(0xd30e10ef04b08a1150990b608b0171a00a50cc02d0770bc19f18805c02610812a15207a0d11281901090d112a0c211407601508204914e1510450ee0c708f12e14e0fe01f1400b60fd1391110f817f0c102d0c604717a01a11806b03411b0bf0aa03a0890f502a16217f0e609611c1320d60820331c00021880890a502a0020ee0b60d81360000170e708900315b0b711003c0e20530771b61451790a90e91251281bb1990a70f20030ec0671a81a716b09417b1bd0b51791ab0cc05a16010d06a03502a18c00d0a11571370b10840b50ea0490cb17a03507f1300ee04306e01b16d1911bc19b05605b04005103a18d0fb13e0a40dc1311ac1250ca1690a718d00c1ad02718809501b12f1961b108d11205914715c10c0e11821040ac1a008f0da11f12f0ca1340210721a01821b30280c70621b803a17c0581b612c12b1600d81560e5, 0x16f0d60fe19b0fa12b17c10b1710610820610960e60c419c16b0b70ef0391bc15a08414e06e1ab17206218a13f08714c1560300e910e19402204f0e712d08f1811660550351bc0ec18804402d02e0950a403217012518f04814918f0140e105f05605c1b517400918600300412d1970ae1981650ca1200580ad11b09f0140bc13311a19309805f0781b71640de1a417806e1571960690ae0dc0eb1bb1a702c15b0fe0411991511521321920720c60bd1b91aa1341451731251811a204417d0a406c1991a41a713907504a0c216806413416d0fe11e1b605a1a91bc12914f16013913f03b10f00810215106f16401f15917309a1b406912e19710c08f08b09d11503612f0310660401350a01360991190811090f60030291bd0760440590eb1291581a806512501f17a1700c314e0be11909102507a0851901b70720170800480850121bc03d),
   (0x13513204b05408d05b1120c70dd1651c010a1111a114502d01d0bf1370490690071910751a809d06c0831291350420fd13f17c03616f0811a008704b1900b30741750c217715019e1360821a70db0df0fe06104713001c0fb12315b12314f1730fe1b10720380d60650cd18f02217c07d0210c808400501d13d10108a1650710fd08a00f09419309c12d16506706e1a717801915610317014706e11208107a1410650811a811819a1970701620d61901280d715c0291af01d0b314906d10014502e01d03109a1640bf03e15c1b218812110704d1b41871221251730161910b80b506b0b719d0d41420af0bb0ca07a13d0b218a0cc0890d80391780131600e915a1490bf0951360bf19e0890ac09810800c1860140e104115a13c0310b406917415f0821410050ae17a06314918508d13d04710b08906617508514e1291bc04b12e06f161, 0x18e1bf0150a10ab05818301312216902e12107e1521840ec0a81bc1370191b10be1570d009b0bf1860961b40c602e05813f04e0da03d06e0e702f0920c609619b1b702800016c1ba00412b04409f1810f305216510005c10200915b0830890bf0240820b118905f0f511511017417215b0b41130070a50b41950ce0670a20210360f804907f1070df06408400702b09614e11e08a13d10b0ec1371a30fa0f411c16e01604a0a307e1051af0c21110481961b401d19f1270710590201ba16d00216a0cc1371700ed0190f802a0a70d904b0e50c609f06e04a1930ca14c1871270ad08a0b411d01a00b0791900d80e10dd13017409d1980e90440690aa16c1511710670661881320c20db17406717f09902a04511404b19507410b06d0fb0fd16c01d10801207319c04e0fb0b918e13b02008e0f10251a50ea12613e02c19d18d0e718d1b817b),
   (0x1050780910eb10b02c06311119c1831900490dc0d20531af13305e12d04f01504a0361550270ca15c15a1070c013a0a713e16d1a413a0e100109e14b0a81940020720b30290940a80150691a70171910420e10d60ae1970ec0da0fc01e18d06008100001d0cd0d214f08f06d04f1190d905201c1870f40200a30d004f16310e0621ac09200c08d0d012b0000d50820aa03708a04f10416612501417805013e1910560db07808812a0ae0831400a617e13f00d10b0f10070f812516e0950df00a09219000108a13918b18b1920581510bf01d0721a513b09413516c16a16d03104805c03207a15f0e31440fc1ab0521680d111114401d0f510a0db13e05510219a1651210a617f08512911215a1301a508e0eb0f41790ac0831471ac18a01c1170c90520dc14106e0411031001840db0b11b31540af0591180550e200d0750a002903a162, 0x9a14e0cf16906418902d04d00d1be0d71191a71221131390c40251b40870f31780330540990af0f815b1060fe13819d1b30e20610c710212d02e12411718116e15300717517902904918119a0d01430de1420280b70ae06203d15c08a1461750311841b311c0d301d14f05e12918b1911410a110e0ee09f0250f807b05704b17803005108c03909814e0f61200061931a30c00220f30630c20d80e302e0311be17a00c1430dc16a05c0f71a218402d16108907e09013c14a0ba05f0bf17106016f06b08008610b0a20b819a0f816d0c605400d11d0950a70ee11916607b00017717e09a1250a21a41b418818a1280040e90630a214705c1541000250880f21b81b017018d0f10a314c1b10870b40e200f1af05716702a11b03f14e14700418c0400531a516d1621730151250720bb0c402002a11e0d00790910891201771100bd1180d319f),
   (0x14302c1ab1931761110011510f70591a314606410907417706f0531150020c70060680f611a00e04801718100f0b216f1b700b1aa1681691070b215e0390a01a607100f0950ac1560bd0960290900f41a01c009b10218309011f01b13f07708e10509a17608317e01b1b11a518604f1460b111404b03502a02f1711a00630c30f813b0981620fa0a40aa06104e17512011a0a70b71491180d702d01117d1191420781160871c01861730540f50e707d10811017a0fa0e30a400e0d114d17114f0071450951bc0d51b800001b15214207b1a809b0040b414e15111d0670ed03219809b02610d03a0fe08f09a0c31bf18503914602b0890fa03e07a1900d00cf0850161311b007707800608014b1b500e0d70fc13c0be16d18b08b1880dd16a18902204a0d006b0601000ac0f115d02715a1b20081120fc1950b00320cf0bc1570d70101b2, 0x12e13f1a81830ac0da0b815c1ab18500c04615701d01e19015104b1b616908506a0771460a806717819618d11b10c09607b0ee15f1190420d41820af08d0400210c000409802c0f207d05e0c80c80bb19e14013204003d19517d0781000d808d1731ac0d61a81ba1031660b40641221501b00fb18b00c1520b912a1a708e16b0531ab05703c0f71320ee0040920fb1ad05703d12d09d09706600216311e1bc1470571781a81a30e419319a05815215815e0f116e1810f317f00d1330f416d14707e15c18916412f15419100f0ae1b50380f119a12711c01f0c517d0b710f0a90d919c02a1641580a300108007502f0e213f0d00f609f04a1411310b51111191a715d16013c0ed07c0bb0521530350ab06e0a110200404a0631191921a51000641111900a50ab1231511800750eb19d0e915416502516f0980c81550db16203006e0d7008167),
   (0x1bd14308801302e0390c00420a70040fb0ff0c908a17e0900fc10507605d16018a18d07e04615111602e12b0e20280701800300a00e81ba00010c02f05d06f1850b71a000218a0ff0e605b0f40981290db00707c10d18102516209603505707012718510913501307012617b0491960340760e315107f0ed1391920180d91081740b81350500680321450851450b71010960ab0e61640ba1490b30e719c04b1b00d50e20810fe1781b10cd1b40e50141b504b1570a216916f0941af09210e0421851021a41a50130ec0980b90250471381620920810a714a01513117a03212916b0a80de0000d30aa17a0f902006f0da09d1590d31470430b810100a0fc0251a50e406a19513e13f1b917e05d08d08b19f0f40df05113919b18806618e1ae0b304e08f1700701990cf1ab1090cc0f11071451b20b413809f03b0230bb1370b21ab08f045, 0x1615709303f1760c31b30a21190af1730501231631321850d605a15b1150e512016813c0650930d71bc0e00ba0d906407411d19113516c0251bf1bb1600c01070880c40f11a60641201b915f04014519d06009e00306a1210d808d0e91a504e1770801bc1900e800b03f1ac1bb0f21201640b51030a61ac12f0c40dc02412b06c0b21770b802810401803311f1a81490520d01bc1421a70910ec04c0be1a20d818e0a912003d0c11050401bd03c12c00719507f0bd01b1110e700b0d81320280a60440b112d08f15a0860a015f0e61460c806a0580cf0d807b17e00b1950e81200fb0b812d12c11705914207a0ae08808408513504c15606d1a51231440ee17b0cd03c16310e1160f616b01317d15808912b06907112b1b20af12f0e00f30540db1b00ba0811680d81750db15d11d15b13312910007e1460010090071730b517b17608805a),
   (0x13e1880620ea0471b01ad1041a30f804d19718d06f1481691211ad0110c602e0350e80a31811620791b503e14210a16e14904412b09d09602719704e06a1660ef1b412203506914c11705e0bd10a17d09103a0ba1311031930ac0160bd1920ac1770a218705d0ef07b15e12000d1680b401d17b1561890881be02b1060a900f16400d16b1770951aa12c0530ca0da0440a41621bf19d13814005b0bc05917c16717d0e90bc1b51280ee1a80221260060dc15e1520c610103d13f1470d80191871860fb1320401740db19519d17c10e16a06c0c201f14c01c0d30050f21110060a009402c06e0fc1671161740b912718612417700f02d1bc1020f00b708419318707612109108716212f12612101316118e1af11306d02a02e07912006501c1030a01370fd1630e302208d0571b712e00e05b18e01111d1690951041880420840a00c119a, 0x5e1b30ab00300719811312415717f0fb06317d07815f18919812f08203517c0b90ec0e502d09d06c09701f1180631ad1ac02816f1a90ad0b106617d1a90631aa0de14700e0ad01b1551a20e719d06e1b90da15a0e017f1670830430ac1310a212a04803413e12304e08a00f0b70480420a804b15a0a50f90750e00740731b716a1bc12b0ad0030fe0061330e70d30e01750fb14817208c0a80260870230f90dc0e80470c21b10400eb1af03103e0b713b08003002715119e13c0091230fd0ae1541201bf0af0e60e905e1bf1aa17e04513d13414e13805b04d14a00d1ba16e0e211604f0fe03f0490ff0320481780920330110a119115b0cb0fb0c815c0930cc17e0290b60b804f13c07f1690d01060c804e04313f0a118c02112517e09510211807817311018305e1690240f70c815a0730e40f31bd18317f0c70c60d702d04719b02d0e5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked217 : Irreducible (OMA.S_oeis_a002893.g 217) :=
  irreducible_by_sieve 217 211 449 217 row217 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row220 : List (ℕ × ℕ) :=
  [(0x8700503d03801806406f02b00005b0980b706a05004d00505b0a004c00c04204304707c092007009035, 0x540ba09303009a0a409202a0110b50140b60bc0420870b50230860b80a603b01102008d02200d0820330a8),
   (0x9402409f0910290840200890b40ac01305900502101304503504f03503c0260750260a40740770240a7, 0x680ae08b04509205a04205602905f03a0110be0090ae08101d08f03608f02004605f06104502608101400c),
   (0x9709305501f0190bc0840770b40760540ba07400c02102802106c03c0420a50370860a40b80480a602b, 0x8d0720940b600001204d03c0060700b108f08a07809f05f04902005803f0390330220580980b101e09409c),
   (0x5103a09e0390a506c0b201e0a80a408e03304200c05407103003805a05f04009107e00401408e07501f, 0x4c02e0b70aa05b0a10370a902209809006203f0ab09e06a09809803004e08f09d0b003809b0350380890ba),
   (0x9606d0940a80a20be02005306200603d0a30b908e02f0ba0ac04e0830810a406a0b104f01d07605801c, 0x4906c06800109308b09f04403601b06905907b0130870b903501f08405d05400605f0a308500306c0bd0be),
   (0x810850760200a100909c02905b00b0a606c04c06c0b102b03d0b60b204508500b0330690680570730bd, 0xa200703f04c08601e01204506507501a05e0520ba02d02f0050830060270500600730550410a30a209c006),
   (0x5907307203b03503d0af00f01302f04108b03401201203807c03f00d05d0030200200b4038065027085, 0x6800204c00d09b0b70030a40b002d07d0b80880920a10770800290210120a403909702a05c02400708b01f),
   (0x5b03100f09e00805d0a50040610530780b106204b0bb02904008d04502904d05d07c0000030b10970a9, 0x4608903604206b02d0ad06a02904f0010200300b40a307e02306508202b0ad0a806800905d09d0620260a0),
   (0x4706103708408f0ab0b508d00a0330760200a107d04b01900c07b01204703901e07b05c03a07906a07e, 0x9e09906e0040a607b0bb09b0480570750a008e0a508605607e0770040040020b70820b306e0af0b107b02e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked220 : Irreducible (OMA.S_oeis_a002893.g 220) :=
  irreducible_by_sieve 220 211 191 29 row220 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row221 : List (ℕ × ℕ) :=
  [(0x9221f0c821f01d01801d1da1761f30251cb02b0b803718f0231a206e20218700101118d05a1e400c17b2051cd02b0f41e01840d806f0661231a003612e0cd13e1b50ed0a21730741420eb21d23318710416d05213a0ba04906d0350bc0c90461ad18818c1fd0770510e10710b416a0800f81240fc0370cf11314907a0d401f14116e06208101e0ba21e07718c12621e1040341470bc18d0eb11a1c91f919b0b813605209201c10804b08417e06322412b1390e20020fc1e60991202112011a11410b219406d10c1570061e11e10ce0151152091011451d81b42200e71de2080d50c51400441900f11ca1bc0211f91d61c20621061160f50300062062260c91ec1661f21a51101eb0ff10c1ee20d0f60792211541f60491291270f917e09c1d004123117017903c0580c822e0be15c00e05f0fd2022140371330d70ef1011e718310e0cd14013c11307c, 0x1b311314303107d0470101170d20791f71a10fb12c1be0011ac0a816f0fa2341020790f412711c1de0c802918118100004204b0940b616a1920660fc0420331540cc1f61c804d06a0641fd00f1a516704616303b19c0471460e71690c11ce19c0561e803b10e0ad10417c0d71a41121240701d61891d706801122919704306b1ca17622713e0721e10631420af0e008c1501a90a70971ed05018c03b18d0e01241f41f215800b0481a90580641490c713321109e0331071a30a50cf04f1471c714507516e0550a515e14620d0e01420bc0e412c0321e121207909e15a16408d19e0640340ca1b21b704f1b00bc16208e1920ec19517b0af12a21d04d05a1640f01a022010813205b05406702413416b1fd1090681ed0c511207913b01e0a522205c01b21912c0dc01e1de03a11f1d01480dd21d00a0f11700050dd0ed0e70e500622a08c1aa11d23522c014),
   (0x16016f1dc00900e1bd09111415318614e04305d1261650ae2222050450b10e006f13500a21902d1301931041be0cb1bf15107a18c11413a2370b221217a02700122a0510641761b81090111db0931801550210a611a12601008f03713410e1430330c42101750081411801941111b01d521f14b1780551f20470501e31101951151350dd22f08f19805c20810d0da1eb1dc06805a01603c0da12f22900a1fa06719c15207404f06305504d1361aa1f80d300113b0c316f0a51b11950320390912001b50922372370bc13221110e1870a50980a500d1870e70950320850d51a31ea03303d05b2210691a60240c40f608a14a0ee1a302317507b01c00c23218e19e10b21300a01c11620a23510c1a51691fa11912904302e2361b20a21460601900ec0d104a0450b803700800e00e08615e23605018c0081320511d61a71df1260750db1a019d1f60a80a7, 0x22410e2230c114306d1cc1b52290640ae05515c1bb14a0f11300f00780510e90920081e11e00ae17d0fc0e51721112270391262370270d01bf06b22118e1111580980150e200b0520a003d0b706205001f00a0ff1870bf0050161a10911eb09b1081cb0a31581d322e20006801f19b1251bf1fb12b0430df1721a60a61660d50591200fd1611150632091b11130cc1cf08a0f71fb0ce0c92091d802511f0071be0570a000620002a01c08f0ee18c18020320f0360880f806f0221be22d03d22711c1491850200850d405f1080d515c16d1b72212171c513122e0e201f18707401c04f0e41751db15106c00522e0401fb1e41a60f32132371131c015021c11b22c19f0e506202d21c0b909a05d0991e21ae0c41511831820761e50b80dc09e11d00f14919b0512350d11d10de16a1ba0961f011d0b30ed0192320a31f621413515b0ba1e715f0440901d5022),
   (0x2061380a80872101641b017c19219907b0470fb0171c300c23510a0d90500dc0a50cf09f1b80251b70a91bf07c0e40260300070df1a30091361f710c02308c0651550261bc0a92291c519205c1461ca19e02221109b05f19612913523518e20f1371de00c0de1cb1c212a0cb1b113b04618222d14612111912c0830c716b08a1ab1400a211f0e303b0081562110282081720fc0d605a08f0a201110604d19123603e11114415d03b09e08c13a10317d16614a1df0801b717d0f91540de19a2030d700e2140c82320e40d10d91461f306c0e22081571fa08b1f31e91da1db1c116f0f50320e111f1c71070d900a1f611201618a1450c10891ce20e0c603f2250911fd18202513e1200fc1320a51ca17921e0781de12602b14d1da07b1692121ea09d0791670d60280b105b0821cf1eb0580f903c1582190291282051a619a0231ae04b0800501d80e118d, 0x15b21121922d0191dd11411f1f10f80c60f622c04e19306f0d319d01e1d61771531e11cd1e415e11022a02b1cb1da1091330df02c1190102120db0ab14c07d1ba12920402a15d00a22909d05d1b21d612a2201541a708718c0ce1ba21104c0b200c22406c17f00921f2071800e015000a07b2331190801ba2031dc06a1cb21c0e900d0201fb0f40261230bb20c18801620d0fc0c91100e116d1611820f208117201a0a61c212a0340421af0eb0b21a817a1ff03e16700011f2011b90260891df0ba0e509003b0fc01e0ae03921114c0a80501d921a1d61ed1830eb21523202c22a0950870e71090f30ba03201f17e08b2221320ab0282240e50b41cd08405215c1f01160471430dc12606604d0d11d520f1ed1560bf1f70220710e312200311e1db1f12020951590c217c2201b316321401714a04f1660ed1660c11e21a52010d218c0ae22522e04406d1b1),
   (0x1d11070ed1d213d1c71ce13011806f0a720210101815105b21c00a0b42011b612f23721f1250291ae1760980d70260671811ed0d515c10119c12a07218f1031081511b20150e212108f1c418405620b14c1c80ec10c04d08b1841b21370ab0ed13409b0d70290de0a822113508200c06711b0551c52182240fc1a80941680d922d2062141fc1fd1e11300e11161fb0e51d10091ce10e19b0e32351ff20401e20a0671c31411b316b0c709e1de0f71ba1aa1551ed0dd1ab0c60040b712d05e1131c505c1c20cb0ea0422140a713b06214815205704d05a1a807504601810312712703020f1a10e218018a0b619712a00b1310110d00351021d00c60b311b19012f1c421d0031ba21e1bf1080b02190231d818121e2000e821e12000d20b2320d206211416805518d06119515c08102405f0c519a0e020d2050fd03b1ee06b07211107e0b506b1bb1141b1, 0x1111122081941bc1e617711b18d1a91841f31b50aa1c312609a0e82190991301460100d40e00040c518114e1890390891a106f0ae0de1180bb00c1fa1bc1e605b1d61030e31311361260120e31700b80fa1401f421c21f17d0b10431540870fe02b1740831d819f0e81081271381af1d10481e30ea2381b41ff09b09006c0b816600b00916d1e316312f02011e1fb07a0f818003c2090ba0660d81680d70600cf2060230661551a413e0341c719714023121c02f03106712f0181b211a1ab0971160c509f0e01f409c1740f11e105106a1b209808e02e04214421003703f0f10ac0f015213d0e02321c715e1a80021911c407018a1dd02c1e60b50e42101ad14906e0511cd0280d407e0850310f01a20a004e21701918019b1dd1f105d12015f0fa0b20ac0bc0071d90bb15a0180571781a40b41cc07513c0f600801605c1ae16c0611071320260a913d090),
   (0x1bd0b41ba0d20ee22d1702092331b716108512d00611c10523806e0fd2000ca12b2130520eb21909603f1500bb11519a1ca13b2040d810f0ef18f2141d405c18d08e21600d0470450cc2040b61cb06f1120c12371e90e216818707d1531da0330da10e22501d12200f02601204820514614910b1400c802220313910f1ca05a1e712f1e911e0ca1a92350d403422716719c17406b2010e113a14d08f05d1140d21ac1a60821c604d14d0e70251cf01f1da1741b51d91441471850611790a019c07a1951de0bb1211581eb1240a40351c41a914210121006d02f0d901120210211019413b09f01c1f013e06f06d10d07d16522918017606c11121e12c1a21f402f2320ee14c13816e0aa18c08d1e21650da22f11e1070fb2101ef00317f14407d10d1650491ee1e61a114f0570e72330e41861c621c0be17a0970191d30c21d322d15116506614214f193, 0x301f60a91f30c40c32321ea06d0c100110300c0230781a80bd1e51221c007b17713c0f60eb1a01741530ba1ee0480d61650ec00013e0bc0591150080571551e21f11332380690890591000651e003814911416500a12603005a18a0a901d1ae1e015121402d0ac07204b0f615e16920a03314019c0d309904b0631f810400917b06602206c22f22b1871980bd09c0d717321f08b0780a40920e10eb01e03c18503900910907719e02116e0981370db1370c51320c30a511508320b0ef1d219e0e81042310bf00705615f1a600c0151470f202c1381e80eb0721dd14217817b1d51d70440cc05b2000312070d506e19011d19003003e1c51121210641030001cd00c01b15e08c20315518e1d11c421b1d00f42201411ae17018319c1fe1390371a90ea0fb12c08f22604111915a18706e1701380600ef05e00815415821f1a51b121616a1c11c51b311a00f),
   (0x601911db1d50962180d02180891f112f08b07c1b903804a0e90f01831c71d915a1721f31541db0671580c71ae18b18a0f502303605120d1c610919c06e19b1b519a13a22f0b70970981cd20c1af03f1201e706b1e20fa08907605a1152040c406919615c0640fc05309514e2300360091090f71180640ba2071b11841731a314620a0ab1c50d81782361601950be1b20a205919c1710dd1e70231de1d021705403f04c17a0340a811e07e00f1cb1cb1c51cc1b80982200e41d62120060111550990e403323100314c1a413a0880ef1840d515718f1f01d00081c90d605d0d704414901413719411d1ed1d20670cb14c0ec2140a61d810e17b0440ec0211b721722d1001c603b1a001911b00b11c1471251c008817819e00104c0b51081da1eb0d82380a20900530080b72071ac21e1bf1d21401c016a12a0bd1291b61c61111bc14d1370bd0c20e21fa, 0xd21570510011e80bf1680c81010010cd1870fb08e22d1431ae1ed1621a204d15506f09c15c1790f008808606c0ae16d12322a01b15521a0292051750871821bd04a0650a419f16d1080ac06219a01604211f21705a0812330481461b61210351ad1161441a208b0c42281b70a204e0be13f02422e2180b82191cb1b31991950e30a21d30c50920af13106710c15808b1eb0ef0af03022915a0eb14d04717d0f40bd0351a105121822e21f0b61c221e00d07a0160a10241391021d71e60de1b411c1a21430211a61a30680db1610781d218b22f0a21f805f1f30bf05f2070cf2262251950c52021ef0fa09707000512a0221b711306e0a11331c504c1711441b90a114c0d21f50f200b00606701e0d413913e1ac1841ad1ad1442001c70ad05b02320514204000315c0b11a016e1091c408e00619013423508222a1040ea1dd10020101e1e62121f615600a),
   (0xda00c09301c1371b02021ef16d02a1751f015b11c07e00a19a0770151e51390de13600e06d1df21d0bf1f10a72131ef0a80ac11408900b0fc1bb0c314c0f322710d0121d70211dd0191d021e0eb1e61a80eb0c510d1c40e11b316c12203b22c1b91ff04d1190bb0c811b1f51c311f17f19007a1a30571981a222920d0e60ef18217f10a0200460581aa13306b08d0ec20c02122600d1ed11a0011d41cd0f31ce0eb21510f12a08a01006404706e0a91af0d61421431781d315a13f02407112b07e16a1e90fc1951791981130ef0e907a1760ee0ef21c0ed20913b0f40fd04e0f111208a10a1fd2121571ce13d15622d1c81ab05a1660582120a80f914010918f1b621d0e110e17d0df08a1cc10110718a12b05603f1f42011771c30b41aa13d1280c50b801c00418310c16506b1df1ab1e516113201013b0b111521a2331d11430830511cb1aa1de11a, 0xbd1be02611a0ef1781990d21492131ca0c92321b71230f711e19e1782270ff0d415d00b18a08210504d0a806905e06b14500807716820f1221d21f90900d302602c1b013015c0bc11a17e0050911741520590860da0fe1830ab06020a02519d08e0091c722f01619504a0020fd1c41590c01041291030a809d1591520011801541ce14516e21013a18410906314417104f0431e31341c700e06815722e1281a30b81d42211d206a0dd0eb0350f72370de15602921212b1461510ac0b515609120213800205b0281d212f19f02b07b2031161ae0a407a0770be01f19215109406a08e16910a16100b1a81e020d1650151ff1611f217511f08a08a14d08b22d0e908d1460f70270512042261fa05401321b16521f19204002f11c06d18504118805316e01b0a515c1f90a30d91d119b08105e0e00f11c30100bd14820e0cc06c1e808c1a11962161480e61a4),
   (0x21803e17306212e2301560341b822510a10422c0b101d16822520b09703f2131b00451d903810516f0e206a19e00e0ce1661be1e40b503f22e04f1c906317f0eb1d108d08a0b81c612c19112f08a1fd1340b20522362071e31f50c41e71221e402f0340670ab1620221e803c0ba1852171830b71b11ac21d1431da2290be00604709e01321c0cd0031162371de1ab0810c817c1411070ee07e2141580e523508b21a16c15a1321960d80ba08f1c31010e70901c804f00410010121a1ad0be0a71031ce15d18b0c00ad1120ca04c1ac1e41781bb10d07108f0760b10930061f51aa1ad21d07d13e00a16b11f04d13a02b1de0c81ad1120571a010e0b416c0bb0301c11c11090121780021790e61bf10c02306a08703505f1cd0a021e1290911cb0c70680570f700200822711510819014216e03d1ba1b715f12018c2100412380a81e921d13415f17017d, 0x1cd11e11f1a21070101f402410206b04d0a30a31600b71d91ad0f60f91af0741ef0f81161190f501614521905023811a06121a0781941dc0721d909e1100f20101d70c21951420af1f71b207f0860721ad1921681a204400f1ad0b01c60cf0770eb22a1d41c40480da0991c92270b107f1e92000d71a210e19b15d1c00a420222e13e15519d1b118d1021ed00d03717f0731b90fe1c20e31b015400300508d1010b202f00b1fb0581020d80152262311bd0e80fb05c0af05422e0d40771e10841901100ec0cc19d05505f21b13801f20e0e40740c009202018314d1280b21c31252071901401e60d80d501021e1180f702e1eb0350f907b15206f0ca03908418b21018a23819c1541ee01d1901940580db2030342131ae0b51dd21201202b0210c20a30a90cd1222111431fe14d1b91410881aa0630df14d16205f0fb0c70a52131cd0c61631690e91cb00a),
   (0x4619e1ab07402814f0e61ff10f0551b32221c012e0fa08a02d11403902113b0200f70f31f716e14f0961590f81d023211421e13e1b71431a616f17921b1fe1c01070a805f0c213522110f1321300c711e1360d80891ec16a07b2211b517e14a0b00680e321a0702310e721d2040df1b70040a61e911717d0411a208e02c02616813a1b620c0e80740ff0b418d14416220e14c0c102d1e711122909a0da19f03317116d08b1230521e50390021dc1f80e01171a31d204d0c70a209013c16b03010a1f80b20f622f22b0fc00321b0140da16c15616815b10d02d1a716f1a622d13102018a03108c1f71d008118215a0cc0ae04704f06e1162151411f90e600b13001e0471c415a1fa0ce0cf10a2180521491352120311741550860a714418106e2051ee0ec1950be0e31b82350f309a09903113405e1bc1fc1c30511a019b0ea08f0300351260550fd110, 0x560f61e90c51e211622016b1390e402001708b0d617a1c00870cc21300a0ad0061650d20da1201650f10e20102181010772372201661870ff0b816305608d13218f1c52281a211819b1621541ba0602010b10390df13914012c0c711721d1da0120620a816a20b0f91650a00810ea0de1382291f20c50b412e2060001fb10f1cc08e0d71500801fc18022422a0610980e011a1700020c302a14b1060820c40c71ac07e09d19805b0212311a51a905d03816816d07b22b03a19b0bf0f71032181851bf0a81df13b1821db2170fc1421b719e03619818c1cb03310c1fc02008c0a103c1391340e21a209101e0d41921b707305e0af22410c0441730031b906c0f400f0ef15318f0f50ac0270bd1701531ae14b17400a2370c31cd19c00000d16b0ee03f0a81c30ca04f2151ac01415b0880ff06712308c0890c70940e61120ab23518818c2261cb1e81ae035),
   (0x1b405f0bf21623101b02b1d122c08e0b00161ec1c20510f01c71d406008805f0ea19516c1fb15d0660c00b72171f01501b818a0681bc09d1491ec22603409e1ac22d1a91430b31a902a0d10d21e80df18410714c1791a10a30980df1cd0b51b21760690501de18f02f2350db0041470380b70840431841bb1cb0f513722b04b1c219113e0220c501e18d1330c60be1ac1bf1b61272260f910417321717e07d0450ed14b09f17000a1411561eb13112b01c0a314b0e40b60a90501be2110a70440e100918f0111900261590a71591db05007c1951f52130bc1181c815f0571c714121f1021a30c121e0d205808916b00f13b0770171c10330d211f0600770910ea08721e1fa1b91031b609f19b1b416d1f510007122005210203b16a0c705f00c0ce1731060040e617120a0810ab0fc22122f0c301b0240541c80e60a007723218d0900800680a70d01c1, 0x4017806000121b15c2130c808c20411b0150080031990b508812d08b04c1e62140390a923019e2250c311b0e51a70fe09b2361a80851e912a0121811b421f1422270830f21971142021cc0e814710a0ba18603200a01d1bd09709d02b0911670350470fb0591270cb03206f16e1c71ab11d2260691da1c31d10bf22611408d08a1cf0e22281ad2380fd2250ca0212031502250110851f91010680b51f81d00c508600a2020e40920ed08909811903c1181820ce15b11a1910f30b40c42080f21121902160f10ab20503e0b704601e22c0261e21ac05c18f01905a09222119f1c32060d404411d11110018d2371a008b05500b09419303c02e01409204a0c01be22409f12b22a0f806b05808c00305f05c23608a13d0540f204a0911d90aa1ca1c522b1f20e92291bc06c00f0d71e41461cf0a11b70f310102d04a0e10f618a0c805119e20007506205c20f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked221 : Irreducible (OMA.S_oeis_a002893.g 221) :=
  irreducible_by_sieve 221 211 569 221 row221 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row222 : List (ℕ × ℕ) :=
  [(0x13806d14914909f0190550950e70ab0cb18519a19810409204601016811702c12706c02615b0b318211a14d0a20b21461800170df0501990290541840ba0730d50db08301e14f0ac00d1b81640c10e811205e10817e1180960da1a10ce07e09d08d1450a40f704b0d811a0ac0050fe18311f08203007b1af00a0690dd1bf0de13e17a1921c00850bc1470c20cd01b04508c1350ea1470f30ea1101780aa17a04f0a11331680960e215e1b902808a0de0a30000ee08e0d21650bc09e12f15b0b51880f51ab1201aa04307e09310916e0e319302f0be08507207016a08301f0eb10412c1471000bf13615817b1290200b10131490ee0d412003d17c1ab04704410e16611a1aa14400613a0e11af02f01618507a0aa00a1670fc0a616a04102907911604606b18e11200705513a0180fb17804817917211306b16f0f710017f1260770c508509a0d30a303a14e, 0xd71a10f80591841bb02f04316b0731b509407513a1980b112f15c1140d80c108d0690801a306314809b02310b0fc1240ac01514b1b916018600c07d06b1320ac19213a0ed01202002f14200d13f05b0da03c0940d40950a913913e14a02f0e10ce0b80690701380d90cc0f505c0be0a408104404f15b04c13008f07307300006900e1bb01106005b19f07313a00e08d1381751181380cf03f12216716d0190d71550ff01300d0a510002118e0200a716f1a40c70161b209c0a604a15a1340490170110fb0d20f301a10b07d03b09010f09619211e1a906c0051021b50251a80161761b716e0f30490fb1ac13615a0920ae03e0c202415302a00a0650821450cf0a801d05100307417e0820f60991650ab08210b04f1060df1b509a11a1b60f809c0b81af0510ee10200801116502708912e13605b19913d0ef0880ec01f0010bf1830d10480ba05506b00b104),
   (0x12b1b303d0000c50980790d612909a0120d911b03014f1a20eb10f06f08f01706c06e06410514904c1b314e1bb09f0fa16f0070f617a03206109f1c012807612e13c0f11170930b002f13b1580720491491af00e10f0e716a1b018303107d0361bc0a801806c19c16c0fe0901b115d09610313d17b0ea17405216715d1a511e05e12509c04604a10c15517a0770b300907206b0cb09809b1320411a70461a11500e80df0031660261c00340241b70d118e14e04c01f0ba17c1710ab0750c714c19212f04619002514a14603012f1190c917f04c14b07e1ac16102501e0c61a308b0921221460bc0310a202b19b0a90cc02411208107414a1530c00470c40680301b80be16e01704614102c0561110c90981010af1bc1b60cf07211c0dc13818f01b0a50da01e07a14b06401211110b1020cc0f001819905a14509d10706610c09e18e07c02c1ba0260c31b5, 0x1b806e0a40dd16200d13911a15f08e01406802809710618117b1571ab0e110f08313e18a18911915013f02218b1531091941950f014107a0b30990cb17d04608c0f009e0d40b70880a316f0af18e0d804f1170890980860f817207206b0850b900104d0a110401108019c1b513408f07d17a09819d18b0371b70390f308d1260980cf0f616214c04610a16d09308c0c117b0711711400f104206309903f06003a02d18001205f18e04004516011d0e600212201008504c1271b916e01905c0a819d18505f0100e211106a03519405c16c0661be07513b11617e0d90740cb04f07804d11d12e0400c01350b90f104009103816d19c17e12e0910380b100a04509900e1ba19a1051ba0ac0610f40d203509e03712010f15d0cb1570b103c1011590b300a0600691b21b60f009600d03c0830910e613f15e1350bb1151490f700e09b0c113e0a90ee15907d0ea015),
   (0x740d219d0e01131280c21521980500ee08a05e0980301091620ab0d206a0fe0e61be07c04a07a15418600608f1910210800040a005d18619008002e1a40081b50b015000f00c0aa12418f0c106e1660470561260cc1431bb06f0e506907916e1bf1641070090311851be0c51190ef11e09b0ef1aa0030730a20ba08100510c00004613c1b50a511418e1b110f0660461930700ef1ac17c05f0eb0441af1bc09819300701915103e0d712401c18c03d07f14f08d11914213512b1ab1031460470a812c0350261010ad12a0bf09f0061b71070c008c0591720e81871290500e214300d1620630d114e11e16b0a80f91321b00650a615515e1a417c1050c30c01860141b519510e08904213c0d413a05e1a10b71630e910c19b07203e0eb0ee10a16f04c0090ba02a18501c0ca0111ad0e912c17104a0e804c12407103705d00b18f0771300461b10a01a31b9, 0xe609c1a80581830d91b51970ae01a1ad10417c0db0c911f1bf05509e08f1360a200d04115d1280e91731220d705b10709b13b13b17700f0741350a415f13f11d13404104306912e15f1bc0c70c71aa12f1411a00081b100d08615311204a0ea0d61bc0781261290cf16f08a0191020ee11b19602e08504616918705516801a03b0da01b1470da06c16709a00c1160bd15504400007c0710cd03803408a15c03b14119f11309a0ed15903200e0fb0940711811870721340bf0cf04a1911b71a50761091330a80111570e203a0320d211b0fd12610c0fe0d41680f10be0d70d214e02016e0420830e60a119b0d90f70491250211bd14d02f00308601807f0200f911f1bd11117d02504403d1900b101f13a1ba1051b306e14c17804a0bf19f04d19a1570561bf09d03b0071641980b21101440ec1a317f0bc0171981581a601619a10008f03c16a1b601406e0ec),
   (0xc51b905312317a1a815318c11104b0790580680c11ae09416a1790250c01591721600810c50ee1210a218016f16c0ed0fd14c04d09c0580ff0b41361410aa0800400070871291320e01630541b801507516e11e0360630d919a0830271170e10b502d1731820c004916417c07c09c07a13a0bd1a205712f0bb01d0991710a705510806801104505f0940df06015c01a0cb0f916213f14814201b07219912b0810a01040af0540c513e17b13013214b0d90a607011b01b10714807d07a1680aa0a405b0c316e1391bd18d0690f80e21a80fe1021961b106a07505b0b108a0770fb0071c00990e016805d06b08b09114e0df0df10201518a0e71461b214c02113109217f0c204711f0fe1291b91af0d80f71741950b216f0d102d07a0d91690f307c08d0d102714718f0031980ac0461b60881601b914607600b08806b09617700a09112d09705e09b08f127, 0xff1510e91431b500e0eb0b10691870fd0b005a00019c15e06705a0e50a915f05b02505314617e0610d00f511609116b15909f11c0ee0090850011be1060ad0ec1721b70a00d306f17d0560621230d013b1600bb0eb04715513306601706a1630f10ee0b501f15b0b60fb0ee05112d0581730191400cc15013808a06e1251be1030cb10d0c106910e0691391ba1bd00a11f0c518117e1750b00e60d40db0f50481250cb1a809b1280ae09606110410907e16d08f07d06007206512c0fa12918914917719618e1b906c19815f0fd16a14d07504a0ce0660d90a313c19400e0b70b70ef0b211202b0a70060f00290691591670231250ee0be0991121211701a90bf1431700461060621301570160c703816a0d30ec00c16400c0f40ab0ef1bc01a01a14507b0340911ae05618902812313d0ec0eb0b61a50820e80990e11a800b04f19e0170090490a71470c115a),
   (0xde1b80070ca12511f0d00be0e00d219401a1471060e209f0ed1690d61a207815103f0a21a807807918a19607b06608201a04d11304e13918601b1110bd0460b30790150fb01a00606705f0570d00cc0fc0d102900a1431550f40ea0680520850aa09b1871be1861820260860ce03503717e11012d11401510d1471360160ab0c90a914410908d0ce0b706318a1931811ad1a10901ba02318600305514908d0050ce03503215b17f0841191b71a104a0100751a50e70160d10ab1981801a81630b21061b11a11411c015f0e111c18702314e13c03811d13713710017804f0e00ba0ee12b1470300690a018700610909f0ac0ec14b19f09417210b0851070d104b0dc16416b17d1a10281380d61a90920fd0a519918103f0010360a018c1a11040f01bd02b0cf09b16f0400041041b400e0f60dc0c21661051ab13817001b0c91741920c714905701900103b, 0x2211c0ec0210260b91b715716212207c0c00e91b90f91ab16f1ab0bf02a1ae04b1590d518a0ce0e71af0500d21b112c14f1300d71a614f1af16b1a317401d0c60e417617e1120ac0b31a30070a801212318911d1631420da19a0ba19b0051290ab05b08800d1ab0150fb1bf1280380bd0400091bb05d0e509019b0600b21041690901a00dd12d15902210504a16218b16d0c70ca12001f0f711015c1541911511af07d15f18202800a0241ac1860c319b02a08d0b313012d0e011908e0eb16a1ad0fd0dc03d0ea0f01410cc14f16908315d15905e0e30871460e308101606518406112c0430920d90bb18314803f0ff09b14412b12508511200a0450dd05514908b10404e0350ad18c00d0cf1b90f314201e1920c80bf0cc1b503b19c1430040b216d19607b1490ae13015418709501c0500910a702118d0bb04701719b00c19213111d1af1690840d408400c),
   (0x12c03808f0b31770061510be0841650cc15d0680e70c402314412405414318500c0a10ab12e08a11606115c1920ad05b05211507711f0c000b11b19b0e816b16901e08202c12500e02000f0a51a806e1721261590f51b102b01904016716b19712b0001830b61890a608e1510810bb14303104906d11019912f1a712414c01a08b17d1bd10f1230f717800808101906b0b803b04514500f0b905a10c0f411108d08701a0561bc0251be1291670da1581a81350cb0481870701760bf16b04e06208e0aa04a1610db06d15e1a61880080b31731800fd08216c0dd18813a0b20e21451b20591a402e17810f15c05512e0811a609415218609d0140c112818c1980791831031bc1b814b0f71b80e815d01c10314a1190b71130360120431410361170da0300580ac19814809d0d406312604c1641950841ba0db0b809e11113710c0870ce16a08100115b0fc16c, 0x13f07e05f1721411a60661630b000f02f0710b116704000305c0391a70ed15511a17516c19600c1bd09f0de1b90111520120e515f0150bd09d1740db0961931a508902206e1390d118a1431340221260481481931330a50d40f403c0110e411f0520260390d61ab0570960850050991b20170480981b00fe03515804512319f0fc03c11819c1be11216c0960ba1501aa07901310c1160770e30c803b16a0660451550a302f14b1480130d411205a00419615914614601908c08d0bb0440a019a08514b1a10f10fd0280670151a70d919b07713c14d19e06213202318115918e1690e51410e91020250cf09a00a0e10660860fd1360b314c06e0730e10ef0c41310580eb0c30621160a704005b0d319609418c0fb18a0d60f50e706609414314a0bd0e316c0ef0e81180680681150fa17f0ff1bf05918e1781ac0fe08813513902809105f1951681740401581b2),
   (0x14715109a06c0690fb10a00814b14904c0410b613200617313e0ed06214d0f810718218912b01b0270ab15f0100420d315f15e13000c0050f11430bd08514719514f1b61290ea14305e07215f0af0a90821690fe0210b41ab1bc07d15209b19409401b04019000d13b15d1171a00ea0fb0500a603107b0710c713519013e05e1a209b08714c05a13014318200b06311e03e13b0bf0681421410620b71690fa12b11d18d0161b319800b16715518a0e30d505502818e0ce1ac1700e117610e12918403c19204108a0d519101709710617d11919e1100a219216117203217301f0391b417916608b1510dc0680340d112916b07502412710115c13e0f813d1200100c70e901a0da0280be10e1b902d19b05b14d13f0b30c008504915e0da04c04917910c0e015f16d11c18d0571a60c61bb0e819416f14c0890070610ff17e0f215a0041970350e006304e195, 0x1850af18314305c0630f306300c04d1260071940de1a10551851390680b21931520760440901530a80500f10b11390f80ab0dd1a30e113502a02614e11101313b0ee18a0ae03e0e111803208503306e13b0751c014019c0d201616d13c09d07001f17903d1360470510fd0080950190fd19412b09610c06b13419819817e0fc0bc1bf1360020a801b08d0b40db1960c31200011820f10b50971a30120c20b418a0b10170730140f50a60ad0b116b1310cd11400e15f02f0681530950080b116c0700ff16f0451961810f00b410b0ec04c11d0c50280e106d0a21440181820b30930f819419911e02d0760171370ff06103c0500e90e50161840680030ac0651c00c603f1550211b416417c1020b60e916209b0af0f91120ba10f14a1b20050480b004106505f16d1111790fd0b60980381a80df0c81460241210cf0a61400100e100005c0da01d0e514c080165),
   (0x11118404b0e201f02f0bc09513c1580630f61701230531a90400f40ac05717908f00401404f1360941850b70d510103215711311909c1270ee0b50450461600dc0981471080f815607a0dd0740bb1181710c516e1b209d01909118118010c06114a08014606211e18a0ec01702f18408d0ae08110400d0a50460111c01b014f03004d0c419a0c80f41951b20820520ba11602718b0f40db1c00680031b903a08819618c0940fc0a01a409304805f0790610e21b90290cb0471a80fb0d81bb1ad1041590bc07516906912f1161091620f505f1440360e315115c13b08607f0430091280010fc14d1a013d0ad03206b0ea05a1bd0c40d108514b0230600be0070880d11230cb0cb0ad00b0c204114807402311f13c10209b0ae19f0de0e70820f30ad11f03d19517405b0bc06806806b02002d0a30400dc02a0080a406810a1131a019c0e20ab1681140c3197, 0x10313607001e0d606c1600720af01a03404a18b1240b006205111c1381290210920ef01d1860c719a1930d81551bc1061a209f0980a50d804e1000ef19e04f15f08912815610106f1511b10e416a1691990c10521bc19d0a60581910820891bc1870571a70670c604a19507916e0631480300df19a10b04e00413814404c09104610508513a1570cd1bd12710517c1a41651331b21061271ae0d30ef17f00d12f12103709d18f0d21840e404c11204a18711610a00b0c709a08d0b40f510b06f06c1a216b15213210e06d0771070931b60860c50920a20f90200d110815104003409b14a11a1a613c08601318406907a09116605a15209800d11f14014e09818911900c0851530e117d13814c0da1a71a00890c00eb0e20d50cf1270290ee1bf11e1520bc0320221660181b31871b20bc0d200b15202f08b1b71151620c60b503000a1810111b41680fc18305d),
   (0x1300c60fa0490d604d1ab1bb16802d04f0881bc14c0ed11214515f0ee09917e12d1580221511a80aa16515715e0e916a14305714412f09904211c14d09c0eb12115a0ae0910541050da12309706b11f0550620901b90a60710b414d18412214a02e0e31980b416a0c71ab1380b21751370e003f17d0ba1b60210060270e00740eb01a19d0ae10513711a0b205f00608f02413208119e09804704509f0d509305814d0931b114f1910c41b61890d51910a016815e0bc0d001f1740430c80b303618c0c01a118d15f03c00117719012501a1491520dc1a010306100318c0a112e13b0de05a1250b114416314a0c01290a91830fd01200b0960ae0511180730c41b713a16b0d41a20580fc1a21220fc1080dc06d03d1930e115118f0440f116216205506805a15b0e20750bf06b12e1920320d405300516a08e0560df0de19d0310ce1120731340ef10e03b142, 0x1aa0700b90aa0ad12418412402201d0280a51881b10fe02e07b0eb04b1b01821b212b01019a0420dd08b0590aa01517306f16e18c10b14c10f1750f814f14e06a0860ee1a40c916c18d11e0200651a30810af1520d907b1ba1340de0cb17811d0b01a60a81581251b80321190890b91850240b20c50b507008d02305503919610017013d1600010c207206701a11e13f18607504a0830f51170de0410170ce0db1191120c216f1591b002f12d1551890ab14213606701416a14915119b15405412904e0de19c18108909b02e16308602b0ed0c304217405a0a00800121a31be1751710770711930680041bd0e70e21b10930691061b90e00090ec1b41340ee0bf04e01a0ef01b09401504101416a1950c113a02e0b90ed06e10e18307b1340930e70b716013907f09a11504a00b03101c01c19511412b0ec03c0091ac0cd01c03801e0eb00e00615903f10d002),
   (0x9615103b06314f05903f0c718305006a08a0f618803702405c05b1b70ea0740f31510160650c30681401380ca01d0f21b20581500400cb17b0130221be0c21450e01ac0c50dd1671340cf0fb05b00c0d407518e1970f219006d1521740e90f602c1750f714602118417f0c118610a08f15f1501341c01bf11b0d711200c1240061351bf03210d19801409f0e906c05b00817d11013b10602701e03c0f70e900a17c0330af0ab01506001c09302a0000b40e30e10321a80d619d1401251490f701c0920c90220760de11809709c01c0700ee1ad09708d1b312c0211630ea19b05d0700df0f812e13f18711607c1ac19617104113010705101819e11c0c41490cd17504d0f11b708615e1451371630ac12b12413f18a05700205b0df0ec0711140c60ee1b009f05201b1a60ad11b12613c0e60ef00801a1a518b1370900d002d05613f0ec0130aa06b0a9144, 0xba13b0e71210bd0c00a102814c1730cb0720c808212305a10408a1040e200303f0f800f1130e018610b0890a91121a907203810009b0f308d1b810700b1b707809810e0060590690ed0880310c80d31451af06215c18416e13208b09108d1891230f81b70b40c60341b90d30e802b1b40220ef16a03e09505705111200300108903f04e0040c60f517e1771030500c50e812e06810f13a0f806109f00c0860e31640990990df0d010809411110611a16e0990531a91a90e91000730780810740620ce0490ff1b30370061070180f21090131240220300f80cc19215919401409b0d800619502e0160ce07307c0520bd13b02d18d0070aa1a00601481630520fc0e41400c711306617713019f1240801090cb03204f08013e03f04a0790171bf0631901bc01609a06f11213512e1a118409a04906b13b1860f41ab1020ae11c09d1c00130380af0070e814c029),
   (0x12506314d0181bb0381760f00ca1b81b005302a0d219b07a0b211a19d15c0440ba0030440e605011c0f40e20761431040421be0b10ca08a09209a04505105c1a80090fa17e0ad0661b51b50b10bd03418d0190130ed1a310b0550f808219f0380610061190181471a701111f07c0fb0e219017d1350720030c40131310a703910d1a214d0f70fb00a02b0d41230ec09e0790f509e0a31560dc08d06d0f90e40bf1ad10b0eb0551910380220a10ff15b1160fd0d214d1701500720f90fa03102210b0fd0e817102e05f02c1bd0710480040890891150b618718115003004500c16e15c13408f0b70280640401550c108c04411719000b1891001751301261360c20f501617d00c19911711018605f1920a21890510aa05706e10c06b18118b05d05211216b16116818a0a50220c80e705e09404715f0660c41bd0c01b81730d40d813b0440d60590fd0030c2, 0xfe0391160db0700821b61370c50070240b20310ba0bc1520e305f13117207914719318d15d19312b0c31b500f03003707d05705e0aa0be1541a512900616507217f1a904c0d415a0fa10102c1750d50c817a08c03f1610111ba09c00f13419a0ce0ab0331320c90e316a1aa12e16516616c10a16918d08202d0cb00e12a19f1741a112608110c0c01390580f005702d06c04a1680be0511461920a216d1aa06801700412b0980330f715f0130ef0f61ae06b10019c0dc16e11100218d0a106e0e613a01e0be0b409a0271b80ac15504c06908c10a0d80a60340b710a04811a0c407019b05206311f0a611b08b0830f203b1a10840ac06808f1730bb0761390cc13b0b712e1891151830380a704b01c0590751b30621220811bc1010f015718b0400990700e50410210000850011b110911307d1b51970060b31961651510150941801390d916e00e1380a30fc)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked222 : Irreducible (OMA.S_oeis_a002893.g 222) :=
  irreducible_by_sieve 222 211 449 222 row222 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row224 : List (ℕ × ℕ) :=
  [(0x6d08a00202d08704804104500b03408e025, 0xc00760a005d01a0880220920b101d046083013)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked224 : Irreducible (OMA.S_oeis_a002893.g 224) :=
  irreducible_by_sieve 224 223 211 13 row224 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row225 : List (ℕ × ℕ) :=
  [(0x9b0190b404304501508a08e00202c00e00c02b05d00b07b05609008608703e0a40610b001a09501209f0a007f02f0b400105e07206b07905808501d05a05a06e, 0x80080a809c08802d0ac07b04007a0570630140460a500601c04b0370a403202101303002504d0000710aa06605800805e03703f06200f05904301405400c08d019),
   (0x5c00d01503906309a02906302109200907700701007303902402502605708208f09a0a808300b01e03408405a00e00107000200109709204604204201a02c05b, 0x600020960a90af06304909303e03f09503106301a08f03e05b05308705701103406201a05801e07b08a07e03f05a05d0370020420810660a101306306005b08404d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked225 : Irreducible (OMA.S_oeis_a002893.g 225) :=
  irreducible_by_sieve 225 223 181 44 row225 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row228 : List (ℕ × ℕ) :=
  [(0x6500409405c08704208a09006904009b0b40a705402209b0570870c006509004200001e0090b708c0a301e0a2, 0x3301204804506e03c02c0a501f0b500605c08407a01705b0c301302601c0a80430bc02e01a07c0030970a703f087)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked228 : Irreducible (OMA.S_oeis_a002893.g 228) :=
  irreducible_by_sieve 228 227 197 31 row228 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row230 : List (ℕ × ℕ) :=
  [(0xb70df, 0xda0e1096)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked230 : Irreducible (OMA.S_oeis_a002893.g 230) :=
  irreducible_by_sieve 230 229 227 3 row230 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row231 : List (ℕ × ℕ) :=
  [(0xdb03800e0040d503109a, 0x720de05901602f0ba0580ce),
   (0xc0340230b004d075034, 0xbb01c0b10480460750840c2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked231 : Irreducible (OMA.S_oeis_a002893.g 231) :=
  irreducible_by_sieve 231 229 223 8 row231 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row232 : List (ℕ × ℕ) :=
  [(0x4f0150370b508c0820bb08e0700b10170380b70ba0b905000409401003f08b05d0990bc0b604708803c0b006704e09e057069, 0x1a0c300a0bd06a06c01d0ba0790b10830bf07008f0520970710860340a800a04f0170760a401909804605d07d0770ad00e0c304b),
   (0x4700309903f0690bc08707d0120a70350080ae0630bc07000e05700103b07b0ad09802b0340210190a00b103f031059073071, 0x2000e07804602b0000680750c202e03506208b0b202e01b0a000601c07c01105d0060b00020ad08e00502401700e04000107005d),
   (0x9e08504903c0710a509701606308908108a03d00503d0a209e08c04805c0700a206203704805f0c00660220570a50a601c066, 0x9a00a07705302406e04d01a01408e02b03a0860450b400107b0000880600300c302104b0ae09803408c0710290830bd0420430ba)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked232 : Irreducible (OMA.S_oeis_a002893.g 232) :=
  irreducible_by_sieve 232 229 197 35 row232 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row234 : List (ℕ × ℕ) :=
  [(0x2502301200b, 0x8d0b40000110c3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked234 : Irreducible (OMA.S_oeis_a002893.g 234) :=
  irreducible_by_sieve 234 233 229 5 row234 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row235 : List (ℕ × ℕ) :=
  [(0x1b04e04200b03506e04f02908308800305902901400807109f01801c00108b05904b06506301e07c08b0100a601c04e06e01801900807409a09b08106d05403c08904d0270910a606400e08c0b005a, 0x4d05202d04107d04006407700600603401a0ac0490ac07d0060aa06702609a04906e09c03e08d06507407805b0200ac00a0110050730a603c01f0780700540690ae02a06e08e005017025071071052017),
   (0xa201d01407009909602501f03409300a00e05a00b0160a407900f08503006901506a01909504909801e06a00701c0380210290ab0710920b00610100a00a80800af0b002103b05905c02c055089065, 0x610040540a90230a30a50a60650610a401601a0850960660870180a60750400920b30ad0b406203300107907508500700208203707d04701806205408909304e05907509608105c0a408908b03b088015)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked235 : Irreducible (OMA.S_oeis_a002893.g 235) :=
  irreducible_by_sieve 235 233 181 54 row235 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row236 : List (ℕ × ℕ) :=
  [(0xaa01c00e0ab07702a0900a60b203309b05b0b70aa0490810a90b004b00c07303b06303308b01508b04608e05a0a40770930180560180390ac0760940bd00d, 0x810960a406301705c03902a06507706601703209a03102900001f01b0b50570400020570a20420000b008804405001800309d09805f0180150b3070027062059),
   (0x4803406b0320760460b100f09801602809e02d0ae09103b0610930210480610ba03b06a0880850160000ac0440a406e0bb0300b901000909c0b309d009012, 0x2801b08f03302a0520aa0260a500d0be0b707e06407d01200d03101c09009504702909d0bc0370500be06a0b506101c0690550070270bc0420700a708009105f),
   (0x9c0ba05907505302503b0a400709b0080610320890bc08c00f00d0b50aa07e0b405a05d09b07503003705d08806b0bc0be03b04000706406107e09d0ae051, 0x1401004805601e0310780ab09f05305a09e00c08c0a703407408409407b0ad05900603108708e0670130a805405701107c07606a04e04f09e07b03105e01a0a5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked236 : Irreducible (OMA.S_oeis_a002893.g 236) :=
  irreducible_by_sieve 236 233 193 43 row236 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row238 : List (ℕ × ℕ) :=
  [(0x2c03d01c08f0a804d06407607c0770970a90200150010130990b103407801e08603d06f0a303305e01306d07006209407d04f0230b308700b02705109002d09506006607509a01302c06a0700b30b001605c085, 0x6403b0240ae05d06005d05106e0960ab00b05004203f04306d03906c0130250a906d00402e09401405307807e07409b06f04c09f09207b0830ab09c07904606b04000507e09501a0ae00d07a03f0ae098076059093),
   (0x9108f03209801900a0a204e05308701b07d0670020230a508207c0560270410aa0a705903f0700470a506807a00e00302f03709206002704b02508f07f00b03302b07309a02c0140080950580660290a604609d, 0x9808500900301d01308a08b06d02907803003e03c00801c04701d03300f0730010b208809109209d09a06b07001104b05d03800a08901f04505400905d0790b40200b007f00506e02601708401906807b0760b0001),
   (0x130ae08b04004701609207101d0590080750a708706000807700206700f09e07b03c0a008107f0120b307308e0b001609706108700d04604f06900006a00b08c0a305408f06c0b400404e05c04e040016032053, 0x700750800310a608c02505c03b06a0760a805b04302c04903508707009a0770420290360520250a90090ab02307d06f08307802f08f01105d07d00203304808907908001801009206e08809d00c08009502808d00e),
   (0xa304608d0a406001b03002c08804007401b08f00f08000709309a00b01209908903306604901e01e05d03f00f07502205e05905107d04000307507b04102605d09304f05001100906109b01d04f0850a703408b, 0x90400580b402e07a09d08702b0aa05b04709e07406800209b09a00107d0ae0010870410b400704e0a606807f05209f0b302301608003c01303a07601403f0a401f0ac0a009c08305b07503208d07307300e01c058),
   (0x720a807a02f0b20a00250760590720630ae0550a507e07a02300208701e06403f07406602506801304c06700b03b02305503506a05201a02707a0500110a201a05a08f03904507705401a0a006a05208c083083, 0x8704908f05c00c08307d07501b09509109d01f01908f06406906507e0650ab0270540970090a40590990990660aa0680730ad00d02408e03c01b0390a505008507d0820350ab0390b008705902406f08909800f08d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked238 : Irreducible (OMA.S_oeis_a002893.g 238) :=
  irreducible_by_sieve 238 233 181 57 row238 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row240 : List (ℕ × ℕ) :=
  [(0x130670c60660cf0c4, 0x8008905c0b20a5004000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked240 : Irreducible (OMA.S_oeis_a002893.g 240) :=
  irreducible_by_sieve 240 239 233 7 row240 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row244 : List (ℕ × ℕ) :=
  [(0x170060c9011, 0x400270c80c103b),
   (0x4f07604b057, 0xd905a0280170c3),
   (0x9309606b064, 0x410180d80ea084)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked244 : Irreducible (OMA.S_oeis_a002893.g 244) :=
  irreducible_by_sieve 244 241 239 5 row244 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row245 : List (ℕ × ℕ) :=
  [(0xd01a01300101801200100700400601600b00000d00b01801901001b00600e01800b015010008019004012, 0x1001100d00a00801001a00900501000c00601100700d00e00401000c00b01a01b00600e00801401600401301000600b01600000301200f01200c01b01800d00a01901b00600100a00d01400b01c00200000100700901701301100900600c01c00f01b00d01700c01701b00901200301901301b01c01601000901a01400b01901200801701000000201900501c00001101800d00100701b01c00e01400200200300801700d00900d00100900900200f01a00300901a00700b00f01600501600d01400200301a00c00d00401500100801801301500100600c00801a00900900a01300e01200401c00a00d00401a00c01600100e00801800b00000900600a00300b00300900501401a01c01900c00901400b01301100501601901700701001501201500e01500e00f00500800a00801200801200700401500900d01c01701b01601000700801500d01401a01800900e00800b01100701a01300401001801200200a01b00201800f009015000008010010),
   (0x1100400d00200d01801700300300101201300d01400601a01a00200a00600b01101900801800001701100300201200a01400500501700b00301801500c00d01301a00600701401900601600901a00500c00f01a00300000701400700700701900900501601000700200800400001b00201b00e01300901400701c01000b00601900601500f00800f01500e01701500d00500000301001c00200601800a01100200800800701901500f01601901a01101000100d01901301701a01200300800800401500a01a01000d01c01600d01600600700800601300400b00d00c01101500101601201700501001000101800f01300c01801700501601500601c01700300c00a00500901501900900500701801401a00000300b00a01100100600000801500000700b01100c00900601101800100400300b00901101300200a01501b01401b00901800d01c01201401401501000501b01601000400b00300d00e01801801b01000600b01201a00300b017008, 0x1800000200a01400500500700101401700001700a01200d00300e00e01100f01701a01b01a00a00300200a00601901c01c00c01001601001500c01c00800c01801301601400900f01301000900301300e00101401001c01c01801701100700500300e00201500700200a01a00f00201b01c00b00d00100801201101a00d00701700500e00b00701201c00501101000901501801100e00d00700801b00100f01800e00301501001b01401701c00301600500101400701b00f01100f00001100d00c00901b01900b00900900101601401400400801300b00b01c00300600f01500500300c00e00200801a01300c01b00c00d00201c00601800a01c00700f00a00400f00c01600500f00e01300d01801501700f00301600300201900600701200c01c01501b00801a00c01100101500100100400201100800200901300e01a01a00501800400b00200101000500301800600e01601a01501201601701000d00b01300100201c00700c00000400200a01b),
   (0xe00f01300a01401b00801101201601400501201800901700700900b01500901c00900800d01a00b01401901900300400d01c00800d00701000701500800d00000101000b00d01a01100301801500001500d00400400000c00901200b01501001a01901300b01400a00100501000701700d00000b01800201600701000101200e00800b01800301400600200701800100b00700f01600f00100d00700b00c00700801100b00d00400600101c01c00100b00300900c00200d00b00300c00c00700d01901200101b00e00700101b00b01300d00d01700900000d00b00e01801300800001300b01601b00700e00f00e01901600300901801a01800b00f00c01200400c01000100c01500801c00501301600d00c00001801c00601500b01701000200200c01100701601400500c00500d01900601001000d01500a01000c00d01900201300100e00001901801500400a00800201500200001401301c01201500d00900b00800101200401800c00d018, 0x901600c00f01c01401901700b00200000401001900b01000401001b00b00f00700c00f00901001401a01101201b00100f01200b00e01501000300d00800c01500701800101c00e00900201401c01201700a00c00600600c00700700b01a01100201001300600201b01201000400301c01500f01a01a00b00301501701100201501200200c01100901601100a01500901200d01c00900800701b00700301301c01101100a00400100e01001600200501c01c00200201a00701500000f00400f00400900a00901400300a01400201b00901600f01600900a01200600800000d00a00400d00000000101b00c01c00300c00e00b00c01700001300100300e00900000b01c00f00f01c01b01000000000d01401300600000c01b00900c01a01001b00801201000701900d01301601601b01900600401700400201001400c01600500900200301c01601500400100b00401c01700300800d01c00901500401400c00200200701401000a00401200c00e019),
   (0x701101b01801100700b01200401000d01000300101b00e01801400c00d00e00e01c01200d01101001801600d00600f00000e00500900500100600a01300d00101600001300001101401c01500000f01801b00a00800501000101b00500500700301900400200b01000d01500001201c00701a00201901100001a01601c01301100301300e00e01400801a00a01b01c01701901a00f00b00d00101501a01c01101200e00500a01a01000a00701c01900e00a01401c01c00201400400000001c00500d00100c01301100d00900f00a00600500600900c01601c00000f00300c00000b01301001c01701c00b00e00f01a01501700300e01400500500e00500901801401900201201a01600501b01700801201001a00800301200301b00300600700001501701300a00001201901700f01400b01b01201001b01401b00e00600d00500d01300701501600701500901701000101b01401801201500a01800e01801c01200201200f00301b00700d00e, 0xa00501001601001000a01101701501400400400400600c01401500800200d01501301400f00400900a01901c01400601c01300000d01501000300701a01701b01c00400e00b01100701801900f01700f01901401000a01501900e00700200601401001700f00f00d00601701501300e00901b00d00301200b01001800b00a01201801900400500001701900400801701a00201600601301800a01a00101300300901101700b00501500f00300900e00901c00100601600e01b00100701300201301501701000101c00400300200901700c01800800601a01500000c00c01601901301601001400100500600501300700000500900301700500801601101701201301801200800801000100301a00601100300800d00a00e00801801400d01a01500e01401001c01200200f00901101700b01100e01100a00100e01101b00600701c01b00e00f00b01600400101901400400001a01b00400701a00200001700a00e00b00401800d009009019006016)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked245 : Irreducible (OMA.S_oeis_a002893.g 245) :=
  irreducible_by_sieve 245 241 29 245 row245 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row246 : List (ℕ × ℕ) :=
  [(0xb302b09e0c504c07c0c50c606002602c047, 0x740ab04b0690cb07e0520b50690680680310e4),
   (0x8005b0bb03a0ce0ad0b40350850020b303a, 0xb80b408008708d0450910d807805105e0300ce),
   (0x7805b03907f05d06c09d06702607a000088, 0x5405c04907a08f02c0bd0b106f0c80c60e2008),
   (0x830310820670c900f01d04203808d090009, 0x880910cc0170640870b10d60870ad0560bc0d7),
   (0xe40140cf0a20cd0460df01700307a00b021, 0x4802505b0500b70950d60960bc01703f0a60a2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked246 : Irreducible (OMA.S_oeis_a002893.g 246) :=
  irreducible_by_sieve 246 241 233 13 row246 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row247 : List (ℕ × ℕ) :=
  [(0x21a1b91c004a1ce0942141561e218110414818c1af03d0681a21640e31dd16306209d17101818913c1eb08506f0c91e60c40ee17f0011871170380bc1b205214a1b80d30fb1bb17a03d07a13805c1621c30610ec1dd1a800e04b11705d13d20b1580f41c71af01b1fd06102f2050501de11117d0f015d11b1b60cc0071141b71921c20e70880a41b61590881aa1c00f505a2140110590330be0f500718515c1260e11511630b60360be1fc1bb0f10800371091c40951a71d40941b307a16517e17407101918116010620d0de21900804414618d1131931f420206121020a1a51161c30b221a21c1c51110311800300680790df1321170740ca14008307b0a207202203f0420e903b04708602d1701a80b71a40a51c109a1f21ec19c20a2160a91c202320410d18712c0842121c011a20c0850f20bd0750de0900d50cc05814008e1651bf1390cb1bc1c70470f515811b14a0b014c1e50cc0a11de0a61110490120621af2090a71370730861ce2091c7189, 0xef12e1061eb0bc1031db0ca01d07e20419811706603d04a09a0d320200214e0ba0850880660df12c0b004319a0a50dc13514413921616c1281a402a1da22012e14100f13f0f80131051a804918f1fa1e100e0a312e0b30fb08b1ea11a0c31cf0f31781160df17b13f00a0d919606300d1940d90a90bc0f30ff2091f908e0d20070160e106917f04603b18b0750b303a0da07204402d0ab18c0fc1da1c11ff22204a2181d904b0341af03502509714901b0d00ab12b20e0b809e1e518c1191a71322001660550010c920420c0fa0261120000570f80f605d1e70e415104a1ba12e06e1d419e07e0c41d21a61e804c08c19501306c0cd21b0f716906513a0801e113915116817d06517d14f08813c20706c13303c20015702a1901da01e02717621c2110d508812f08b01b0b21aa15520806316c1131010e71571b41c01d400d0aa0ad0c91600b011e0ca17213f01918b1ca10616202512c12a0ab0da14408e1810901791b314902c10f2211f90a415f18e16e),
   (0x2d1b60e40180b30991dc0161140ed0ea2031f202c0e314f0000100da08718c1fe0fb1a90ff2100011911a61ff19412508607602f1db1500e91d102e0641d61e71340ff1c70dc02a0ae0421bf15a1bc1431a50f315b0fa11c1b61351221f10f71cc00904620519403e16e0ec13817101c0fb17b16f1ec0141db19011b1821bd14b0a304f0c813103f1d111809716c10f11e15618820411821e05c0360b415905a0661421e00b51cf0622081831471f12021c401113408a0ff04516810921309f19d0c81b109911009b0b20f91e30b00980250df1051210711631da0f906f0ce04813f0f41b11530530331d20041e52081271431f01ad04404c17b0c40741f90040ea0fc1aa1c101721021b08e1f41eb0a40d40bf14813204819d0da1181780bd03002c0e204714a18f1b013c2081dd2150b801411508315b06b14711717f04101e2130171680e71b502c10a08f1711880652140392211f80b901803d0680140ed0861c219a13704d1eb1fa0a2005035066, 0xb00281a80020eb0d70250e21060c50d319d0e310b0fd1a20c921e14508d1ca19702601608d15817c1a20b61ff0121202011c70051e920b1171621e21fa0921f20c419b21d0440711ae05906609a0770da1ff2051920b20e315f1580e513107d1e115a1811ac0cb21218c1590ff09a1300a01c401408c1a616f0520b815b1bd0f310410b0db00417d1d10a116a07710d12d0d61a103a1e404c0161951830241161bf20d18004f09814105f11b05d1511581c01511360a812800e0800cd0d519614008b0f20b61030a90ed05609618808b0af0831ca0110e80470e70ec20a1bb10a16921c1a61991c409f06f17f1af0c40e91780e60a313320b21c1f81a61201a30bf1f91c11ef1fb17a1bb1c72211b104007317913300e2051fc1f105e07010807b13a0a812c1d319320b1d300b1df05507409610f1e30a40aa21c1c018c08704821d08820e1e21f901b21a1380ea21c00c20d00b0121fc19d0f20321690d621c0341f30851eb17c0e11341491ab13e1df1a1),
   (0x1631fe05316c16b15c21b20f0e71d703404a02915c1860381661c30460211311b61170051881980431a41130810c00861dd14a1341e101b07b04a1961cd0f41fd18e15302f1a502c01707517505200d01b1b71a82170b911018a01321f0c10101941e113905803b1b518c04e09d1aa0261ac06922014e13505e0021d31d61a30350750e51760de0ac2061dd0bd1770b81321191cb0ce07d1d414a1cf1cc1061452151d11b31520790cf1d920419f1291e60a008618a1390c21eb1e70220f80ed19914c17206908608613d17d03f0f61660441e912b0f60ab1e91d115705d09505e0ca1a319108101a00e0051471e01ef03c1e020d20411904010d0080ac21819413215c0a504e2101050381bd15e14c1a012703d02c1840f40be04c1791941700cd0771200500320e20de0310b91f72000471ca0560a215e13707817b02d1341020e20670071011920d814209904910f1b716e13302e1cf0db05e1b91210d61c81491d416f0910491c20090b21ef0fd20c, 0x1a607914f1c80f40b315805218c20603a21b0131c313c1461d805c0831d005b20c11a1ea0710b72210d001f10508c0221ea20b0d00481cc1241471900972150300b611015519420605303a0ef17a12b0e71e918c03e0041b30f00c212d0ed1810ff1891ae12c15707c1f204e1e91ab0311580780782041f621b08a20013008604110b1a30ab1ba15906918a11507f0d21d214702813b10b03b1560fe0141530ea1760330f909c08f17c1550780e603f0f00720341640fd1b31a80320050fc0c901313716c04112e16b13309800d10e1390ff15321517b19018905913b08810a09f0e504309b18d0cf1eb1071fc11e0bb18313717515e1e713920811b00e1a204a0701bb09810e14e03021313d06b1b40231230350800d612d1221fe1371112111ec1380ca1f715c20916617d1550de02f1630781af0ac1561051fc08a0a51eb0a70520e91140c10731ee07304c15f04707a08a0861681211a408c10813a15607f1ff12d0a00761bc15616612c1ba1431f8073),
   (0xc50190470df13307f13f0671ff0581ce1f308709a1991ac21608110910d19e0a41ce0c91ba0c31ae1b809c1fd0ea06d19c01612f1531d309516704819a0f61271c31d30ae0df02800e12713a0bf18915111a1c120317104711f1ec1a61040ec0571bc03116809f1871720be10308010415306519e0ff1aa0eb12815021c1931a316215b20f0b01ee20019f21104001c0461780e904d09d0fb14a11d0e51e113c1960f713d0fc0b10d406a0d42121690a21d02100d216b15507701c01413402409d1540120740140d121f1760ae03f0bf1bf04d0710b12020b105b1b711f0460c112b04417502b17d17b10519c07309708906c20b1bc0680f504403a19618100717b0780c812818c11000a1a419b0de08c21201114607a1ea0ba15c02607a02810901f00616b1260ad17c21108f06314e10602f1980331fd0dd10416605c08b00d1491980360520200591e91100f208706f2171fe02b1de0271e801b00211522013906f15515a0911e90c40b71e11ea0dd, 0x1a71c520e12b02d12105202709620b0b80151ed07e07320b11917811f0f40e514f16402b19a2010b808f0d71610d80bd06615410013c02310e2171431b704407c0de1eb0321a50961ac09f0931b10c916c1bd12e1a521d1dc1ad0fd16a1c20501f40f204d14b0df00613901118204c10800812508b08412f0770661670471df1cc1810462191d800215814e13c1810501071ba0e31251d803502d1961ce1800c509118600502a0081e90f504301d0580a301d0b80691ff06121702b06e07b0dc1d51b71261740152132161a11fc13c1b71ac01a0a30c818a2041fa0fb16e0da1650551651971901380011e60fa21d0272180470b903a0531361b503a14906d15211c1aa2102070ce03d06f1c70cb12218e20201520909316216600a0e613e16b0f30ed1bb0de10b21721b1b60431540ed0811b11c32130c72011260f60d318b11f0781ea1471ac03a0040031070fc12c05b1f406d07117a1e116104b0200e91741a41540ae2170700d302901b2151d00f51b1),
   (0x21c1e90ed1171d00b302b0310401080451510f51900be02100f1e812915816602b02207316901817d19c12416a1e121302214c0c91b217003d0270c31300ab1110ee21a0fa0ae06d00a10b1e71c911c14f1e71fc1f11331cf1d500e0fe08b0440dc0430940a906717106b1b91c31950e81af02a11208d15403e1892131281010ee21321c0a321c2141f20f50751c106b1401530cb1d613d2101fa1d710c04e01515311b1f51a50921dc1ad08415b16414006c0771e01260ce0860d22070350af01f01b1460190ad0c117202a13f0ef0ef16d15f1410790f11b117717e0b107420e0730300bb1db0db02613f1801ba13e1190111d205a03317d0ee16a09016803121c0de2061571210af10d0260340160280e205219000f19f2020b909217c03721f0ec06902216500415a0ea1cf1fa1d919018b1510a411512817514b19f0d31801e105b1cd10d02c09e09e11409713212b0ce0420030c906d12f0061760580b11441510a60061050da15c16002821a218, 0x13f17813a1720f71001820240a41fb1a304c1a51b30001f419e0621b20a61f404e06710118b12503603d03c0241801e91950de00c1af1a11c71a40f40b812b0cb0ce01f1611cb04a17b08f02a2071b60a01ad1c116d22104021707516300203c0ac1560391e60f21911bb06b1831ba1a11520171a010301c05d1971cd06e0fe0320560891bf05b05d0e12140f912e0e400b1770d31641801e400f1a606c1f81af08e1f608408f0b60521700ee0de14015318f03b1000d41cc0eb17f21d17714c01b1a301718f21416a0fe20a09b1711dc1171240d105207620d0e21b815c01703617f0821f418514712900b17e1361b016103c0e40750341d40840e61bd0260980160fe0800730b40541571ca1ff17b01c0b61920430e90f00b90801cb10b0d004e08716b18016d1d614f1ab14d19c0891161510811e42080350310381c618f1221b20021cc2070051ae1710350e60e705317f03d1791761341791d002f0ae13709a03f0cb1dc1ac0991ed1210bd1810d1039),
   (0xf01cf0c916700c0530611d21c80850cd0c51ca1c217e0150490730e51ba19b05a1a61f91f01680e113221e1300081eb01e1731140300c91a11b91dc20e06b1581290f50581fd10216d1b003c1d020b19020915f0670b018f14e2201fc06013a13d0191e407016d0810e705f02c0a401c07f14d10706309b15511622015414118a2130af1ba0430d503215c1fe1570ce2060c612107c0d90880e21911e913f0730eb11d10821518e0ca1340a509a16807b1e60ca0cb1de19b17c0ce2180a21820830b91ae1ff0241521571c600212707e1401e80fb0991ff07a1ba19b0811941661b908b2202180b70731fb0c10660ec0eb0601c215404d1270cb1300131372190e01be1eb1c11960d600607a0c70bd0660cd0680a61cc12e1b210a0841de02f14a1dc2071da18103d19906612e0b61f41701620ff05f18b02700c03518f1620f01410012070ba1b704f11f1241321190c62041010b21591961f220d1560830e806f0ee0242180a61ca14c15e0340d414f, 0x1c80e02131a815904a0e507015d21b1400b61dd00912f21a1c71f20ee10d1d404a0a204702f1061cf21106b0ce13903303802e0f70c211a0e11f50621721e21c80651fa06c0af0342121d21c30e01c51ee0531752060000720bf00616813a2051ce01f1b11651751cf0850b514f1271331e40a11d716501b04b0291490411e913f2011121f30be12010b1470211f51481680e510001a02a03f0d31db1c70ee08e0801cf05007c18b1c91bc1651fb16e03f0ed12513a0831541e215a0a815a20b0391e21a20bd0db0380dd12910b19305b21208614a0b81c80ed1250a40781e51500350ca0b42030f61560ff07d0f70bd0d11170dc0970ef13e0061e21bb0e01e91c90301ff0a70990bc2161e816603300607d1c400319c2051d01c21e209a1da1f10030b02210710ad1b700c1b802113e1dd0ea1e80c00720ea1b10bb13e1890ff1cb0181f805e0891dd1d30bf15f15418e1c615408f1e705d0a00c303920d1761572080951a21700e91bb22218c09f0c418e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked247 : Irreducible (OMA.S_oeis_a002893.g 247) :=
  irreducible_by_sieve 247 241 547 247 row247 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row248 : List (ℕ × ℕ) :=
  [(0x8902804808d05208f0a604a09908c04709901107102407608007808201104e0aa02803c08604c07f03c05e0bf02e04e09704c04209b0bb04a0120a403008e0310a704806b05600c0be058, 0x1307e04401d0ac07202b06502f0620ac05f04305704301004906204b0100930af0140180580b207100a0b603a04300a08a0b104d01f0b607a01c0960930c10a807e0660b301d0300b705407b),
   (0x340710b609f06505b09c07c0a80730470100b60210c40b509104608f05f09c09c02a00300002806500307500500c07008d0160ac00c0430890660740610a10b60330a502b0500b007e042, 0x3c07c08902a0630b304f02d06d00606a06108307f04601104201801d0390b205c0720790a50260b90a600e02b0840310a30c406c0850160210640b007b00404a04c04707e09203104408d093),
   (0xa70ae0930300560650a909e05a09a0520210b702409b05600a05f08a0450410490980830a007400105a0050350bd01605700d05204c0440050520350a90c201e04f0a906a07a07c0ab09a, 0x9e01f08e06804e0bf0be0030af06107606e0250a70a906c0390a408f04002703c07e08b04102105506209d0aa07a0c207409007f01e05e03e00e0360210bd09b02b0ab03309008906506f05d),
   (0x1d0520220b60c104409002106507f0250a209003f0a80120920680770070a30440b100d01601606d00a06402f0a000703d02a05204002e08e03b0770430620b20990020610ac0770bd051, 0x8602f0320510900a60c40c102204d06209100a02206901109100504202b0b900008806b00307b0260990aa02905e05208a0720580300ac0a30ab03e0a70ac03b0ac0a908b0c300e05b0720b0),
   (0x9009a0460060a802d0670270c003806907506203705d02f05e06b08203f0a201b0b305b01308805c0c206a04e0350b209203a04203006202b05209901007f03306f0410230ac07500f07d, 0x1401a07f0bc0150b800d0a10b70260960940850ad0430b306506c0a605608604004c00f0200490070a206702307b00f0a605803003902807408e00908c0250480b508e0a203b06c02a02904b),
   (0x9803003a0290720a506805f0080370100060580bc03401d0120bc04006902b0140a70420000c109e0c00430530a50a807c07201a0700a00b90890a80840400bd06e0aa06709701f06c004, 0x9900a01207f0940850a106408909101700d06a0a402b0540a304502207903106d09700305601009502104a09108e00b0930ab0ac0880050650920400780b203301804e0c306b01908202e02a),
   (0xa301202200e0b903906703d05109605c05a07505c08103b00d00700c0430970bc03d09101e00b01c0c000b0140af05a06a03801d00706a06e0b001703301b0310020890220170b408c061, 0x3508403302f0000530970070350730b70360590090a90460a40600b50ba0bc07605706f01e02205906f09301002c0bc0bd01805802109e0b00700300c30a802404300c06d02a0c107a0920c0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked248 : Irreducible (OMA.S_oeis_a002893.g 248) :=
  irreducible_by_sieve 248 241 197 51 row248 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row249 : List (ℕ × ℕ) :=
  [(0x450a708807f0790450920660c002702201308a04507c0800c901201a0c308400d01505d0690430560d10b80cd06c00005a07908802a08d, 0xad0c601907f09f0a40a40c500202800605d03606600809a0ab00a09502c0360920b50200140260b301807705f01c05404c04f09d0490280a3),
   (0x830cc0ae04901404a05a03702b0100b10a00160420b500f0010bf09f0890090080470b10060d008701a0a607c0d104c0ba00d0b802409e, 0x520630c605f0a70aa09200600a0360a70c40530c50aa05503003703d01e05e06608302009101c04c04f0cf03606d09305b0cb01b08309306a),
   (0xb604d0cb0420100ac02902305705f00200b0ba0c20ba0790b300b0c20a40b404b0ba0d002c0b40b00aa0950630a30c109c00100606c086, 0x690460ca00409e0a201009a08a04b07c09c02804203a0a70a10c507c06f09f0140d10a30750560d003f06609c02c09f00e01f09f01f0230c9),
   (0x300690090480c106a0010220bf08a04a04507700a0b306b0450a70270530900040170240b40d00180ac03d01709007f08000e039049008, 0x8c09809203c0630910300ab0280af07906c0bb08407001f0c20c703a05b05001807404e0360ba0b405504d04901f09102409e0a40b70660ad),
   (0x7e04b0a50390100510d20190280070b80810430830ac0cf09b0b30b904406b05a03106f08c0c50980d00ac0030c808406905208801b064, 0x6b08203d0be02a0360730b700b01f0250600b40a40470150980bc09801f0a00610050310340ae0aa0160590b709005c03c0a402500a0be0b5),
   (0x1503f03302b0290d00d204409502e06a0b408304a09d01e0940c300c06406007606f01d00001605507e04f01202c0bb020085064030034, 0xc906e05d08900d06a0af03203500c07d06105f02600409a0050600af0b200f0260a903a0bc08608e01b00705f03e05308908207b00507e020),
   (0x4b0580270050c901a07a0b50c40b80aa0b407001e03e04503000606a0ac01a06e0ac09a01f0b90580be01e07f0820650b800d0c9098026, 0x4e0540a00150d00cc05903c0430ce06109f0aa03705a09309a01c06808309704f0c40a70a60350b004b03a0a405f0b504b06403102209100e),
   (0x4d06f06f04a01b0c305404f0b50b80b905c00009f06b0ba0c10c70b20b509804105a04006a0bf0450150560bc0030c808003700801808e, 0x2a08601703202b05d03e08f05a01900704003b0c302a07b07e07907309e0ad09408808601a01607d05002106b01d0c900404b07d015032036)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked249 : Irreducible (OMA.S_oeis_a002893.g 249) :=
  irreducible_by_sieve 249 241 211 38 row249 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row250 : List (ℕ × ℕ) :=
  [(0x1ba3321a02ab0552b30a80c02f700e1e311c3250e60e605402e09b24a1b81050da03b22b31a0b427d0800141560cc16e31c05601a1ba2311431d53072390071f62492901512600fc30a12628106e27f2d12ad0eb0c42b01b81090012fa29c0e603321101a3321812d506f0b32c91be3362ba01a2350f406c2cd0b51762dc1db07e0bb2982cc0be30c0c826e2be10e0010ec03f32311424f0101f62bf0f01442551181ac0741302892020051280c928314931008c3061bd1c521c0982a406b23d2da0f22872ce0f11fc1e30b60cf19d24d2b20102d92572380562990240581ac13d2093090b31a51080e30ad2172040532f71b80162ec1fa23402732e0d22c71d22e117622018907c2730b62310a41a01f81fc30a2f028a05e17913d1fe13f19816b0e001c2c20f62640982c70bb07912330c17e04b12512206f02223502b2942ed2eb32026926d30d2061ef16917427c13f1481520942ba3211100b60d81e72ed1cb08a0c225b10d2a413b15006510109a0272d10b9, 0x1a91a522a2aa28822620904522d28728317c2ac2d72b40af2962d60ca1910da04e01a0761902880101b51b12ed2e11f50551ba2ad0b702a2301781871900cb1fb1d32b50111e40480980fc31213a33a0ca2d323a22110225106a23c27802b20b28d0dd0601c30492771222e21612c00fa05d21316b1110c828924809c08e2c510e0150c800e2842602b41632e615f11613b2a02022311ac1621fc2db27c1b83330291131d71a81f311b03b03217c32e21c1aa22318507b2931a12422710330c31ac2b72890431f901308a1000ef1982b91230aa12e0c51c71291e61612a12352612792711e31cf05c07126c1e628327e33827b12726e0f824327f0b412a17921b0032bc0161f233425d14f0112841522a910801522000c2912d10ec23b0bc1370bf0f30031360592820440a92c91eb29a24b30c0a00030e42c90c81261472e11c12a605722224929b08011313d01210a0d213f03c2a61431ac1260c62af2fb32e0011ee0472e023e2a61431e207c00507e0c9140009107),
   (0x2772820fe0fc03d06e0980c50c908f0680c913717a0bb0bd06d13d1240cc3161671021e01811ac15523a03c22c19526506d08a26f1642812fa32f17f2390a72fe0c32222df3383010b908b25a15c22104d08d0321df03729831e0ea3191980713271d11660de32d0c414b2090cb15c2751cb02b02a22a1a004f2ca3000ef09012f0751a82b62a516e05124b1400a21401e411306e18e0620300472850bc09d2192b21dd28a0aa0082500fd0ca2ac0340a333331e0072e303d01707a16317900630f2e527d21c1932f629501501d1d21bd26c0681790f02d31010871880901800492d030b0602cc2db18120311b25f2c81b300b2982fd25a20105a0e127b00823c2150ea2992630720202fe0c10cd1721d22b616c2d01cf1e90491783010800a31ff2ef0c01e43311fb2b61670e80a203b2061f22951bf1991e91af07c0e029d30800c0620b00850dd2fc2c014d2990cc04922303a1ce2791b62ab03922f05421c1291b31f81262031ea2020010cd0e914c2262bf259, 0x3f0172022a603310e3141c611501925c02a0ec01516111e3021672ad1211510300081751e41b13222f028e26001a0682e830b0030181b21ae14c0a61440941741c030a3211b930d16901d2d826b17a11c3382bf28f1f00452642ae0491223381f51862a728912d1bb02d26e29a0cc05415c1c80af19e19811828a2a22e514617507a30607420a0761be1a62ee1750f51511bf2bf2443200031f81910800cf1db0bf1472bb09602e0401f02891c61012b00471312f00ab3231460101cf0881bb08b2352ef27813c1d13010b909300023e11c01c20310f2fb02d0b12f71282660b21841fb01821f09321604e31d31801b1673070ee2ae22b16911c05417228913824706d12f0f825319130803c20c22126331e1e51421c62c50831123280aa21b1f61281c70d700c11e0af26d3081ef00417d2fa15b16e2c20e42711ae1aa05d1002a719018921c2751de15d11c1841ab10b2cb1f804f23b10e20315515c0161b71682e822b2b32262d30d62b315809c0d901c28e0aa25a),
   (0x2e92a73132fc09b1e72cd02b32c0d722804a0711111f928c2260220d63261a906932028b12f16a03104e31024d0221220ac1eb0401d031c0c10ba09e17419b07b0bd1011540461b20e510a06b04d1b209409202f0a52722a81b615b1682ae1dd09f0db01014323f1350b80e714a0ac1432aa07e0890ed31c1701212a926213a2b425104c19532b1c41ce1ae30e2480f80d100f3111772ca05c27c2720fe29f26227725f24f0d50a81b40990e81171c309d0530990dd32a19f17806b1b022808c1a32762c13130fe2420ad1ed1e306a23e07919827c30e2bc00f1841440930f300114c29619d11915c26b1a12c20732b31560bb09c1f62681f432e1420130f610919310619f27b1db0bd07603912c09d2940ae24a1090250bf2b604e00325d1801812d30ad1fa1cc0c508a26a1fc2f70680222920790e528d1a60050061cf0832d01f30972782cf0bf2412a30020241cc12a05c2c72d91a11d830026d1d313625207823906c31225c17920122b23407013912924011f, 0xa618e2201f20371612823031fc06c24306f10732d0350510b30481640702830831bd2d201b0df0bf19e0ca2231b204a1f82d602a2ee0c003823b1b21d91ae04816421a0dd25701e0620f92a830d2f83082cc02c2f203b08c0d71fb25f25f24b07028009d2862c307f0bd00c0ac0702951520d708b1000d12540f80fa0a70701aa1b625124121c28816302008731c1751c201010a3211f509530523120d07107c08e0441de0c62161d92591431742310d811c18120c33202d2e504307425e1271ce0002f419b22902106418502a0552b31dc18d32a33716c00811418e1c929611e2542fb1d40ea1e030f2e72a70420fc0a50c926c1be14020e1432801792500d10431802c82bc2221792861d00d60bf12b0ed3092ad13b2501e92200a71b932828b0fb2351be1990371242b30cb2270da0a41fc1f23302b724a2bf28c0261a52c327909b1581de1a80e91902f429e0510cb2901832cd0cd0e730305904e2ec25c2250662570971ad2741f13190593180b70341cd158175),
   (0x2990282bb1ed0a40e511f14125c0962b809d1091181fa18a26e04331f1a31e61ba29c0202691dc1140db0f319c0c300a1dd2de0c60930341b813f2541500f61c42cf2f91343222130142ef01b1942140201472c20a81261c222b31221306932908b0732d70db19408b05319f1a40c63281150ba2fb1861cc0951fc27d19d1070d226410f0330631e616b19217909f19218b2572510180d71bf1471112c41e008e1dd20b02d20f0441e321e0b52061341351f325f21433a3142051830f22402f30d01860c625a02a06d1d80f022b1d91f12051da0242d315c2f108701810a26410d3283261d91232883041242611522c72db2da28220d07a01e2b52c312523f25b0f21631b22f317b1fa11d30306825c33118a33310106f1db0bd17b1131ce04130127d03319e3371cc14c1ae0132e82441900f31ce03e01926901f0e50800c71960b31722662051e20921450f20b307c2a10361920c623424b1980ca27532507d12a2610c203e2bb30c2fa2a51211491572b90f4008, 0x2f91e427802817a0380c41e202928d33813214210d2700150a60e70721251be1532b002b21120e01102120c0db24200a1cd07c1bd0df0bc08f2fa2cb0652112b21291d70680840a82c513906d24e22429631a19b31f0d22642940a408e16b09631a2230b33111472673140cb29011c1212413382d71ef2f00d103c03512c0942c72a23230b42082cd30913c1850963100ca0f22df0251fa3262af05833624915e1460e806220621607f0021a106719411e1f61eb1911b32f70d807e23313f08608a0022050492e62280ee00309c2a02ec04d04c2ee2110592f33010f62b813408c21309f2973091bb2dd28e14b0601ba0703212be0cf06a0db2460671b409d33118b27e31c2b61420dd2642a504f2d61970cf1ed10421217c0ef2d611a00327608414c02b1ea2e12ec27330c1e811d1d705a3100ab22912f0fe03313b0102c42d031024809225521d1440f80f22e505b0c02bc0e509331d0f108c1922931912ce14303e0bd1471b90770953330412280a00c61dc26a2f9),
   (0x2c013a1a92d22be2e82a409f21b1b60350a11c71962d00fe08c00804419c1f503e05d1210470c90982df0490e632f2cb3370d624208502023513813f09c25813e19c1642ae1e720b01b0ee0552521b606e23026a1802bf31b1811910e51e82fa2142a52790b12320b024a31329e04c2b906031c0181d010220d21b00a1210981480af0a50df1522b30e90610c02ab17b29503200722925a0252102440f231308d1a919e2da2a10631791432041e11b414e15f31205b11032708c1270162d201a17f01029a0c122a2a12942281771932e920e17315e2310f40ad0240672ba0fc19625a20a0552c91bb2ff1ef2292e62b51690662b810615611b08003507122407a2190ef1b614202a1313290b02160de07320c02420c13a08020014e2d203625817730e2210920652460a72bb09e20f1480f02cf2ca10913b27706c1c22ce26017a24e2320ad10f1ac31b2bd2951a40a513f1ff10718220e2b920d0d129108b12716d09f09403c0720b002509400e10c26626b08907a, 0xf32372d132b01f27719b24313917b1a414604c07c02f00a28c3112962cb1f431a1ea2921013130261cd2a623e2810bf2052b40751c504723e10904b04301630e1501242e11c42c71ff31121312b14b08f08b0dd2d00a823031e1370682a02cc29b2ec00b27605d23c1f41d927212b27709723221420d1db1db2ed1521ae27019f0b43362bd1fb02e0550192af02c21d11d2460562d92590ff1f809a2d504416200c0b80b217a0c72381992b12a001622708f0dc1082aa2e20e22f916a26e20f21029c2db24b3301d530e13509a25a0ad2422a111d1fc1f11d531d19231727417825b1410a00233102d908a2db10d06514e0ad2942ab23e25806206826c09902926d2ba3282001d02852c91fb2580ea2871a518502d11229118608d1b511125e29d20700b0a81b32b01032001e70b82f20c828d31c2170d83022721a80c32832f106004c2e80e00421b42310242030062b021c26630a0390f02292fd0781753392640a80d405713607d0ae2a419e0e91981271411da14a),
   (0x2c09a12713b2f101215b23b2dd0381d014f12433810427f2b00651b01e511e1253180520e632413c0f23001aa2862941172e63321441e50e30d11c70712c90c320b2d50f80790002422ab1092f01761852b11da33629019e21207c1a60401a80b02272d422d06422329418e24e2fc0ad25e06d2910910051fa0c905601c06c00524712517e30e20e2970541660d617b01e15d21b23c0502231950da0fa1a01642c70470a41da29314f18329f2d52660541d123c0bb0e10291d90d926b32f0a83080a802a0f92160e727400107a1df0c00a92a80be2422362220eb1c52dc1d92d51d703914414c14a1150a72e71c106f02f19d28d0991fa23320828e1db1191e504815000d20a20218411710e3131db22d11f1c42fd1a11f016633a14c06c2e71c330f1f010c1ff20c11d08f25a0130a831c2ca24d19505b1c92461e431e00310c2fd2c43211162710b52773392802c723815f2a23141712d90bb1f329d15021e0122e82d127c2442bd08716a21f2da01f0590a42ab, 0xb00721181b532b2e131d2080bb24c2b914f27a0d63182f526c07b2242a814912214923e13b0661ae27d2762a70af1e300f1df2ca14e0f430424214e2342a50021f302a29f0821991c405210e30a02f2600221fa2671c92eb1e72922d01f210f1cf2770a53210a02e517c13502428411b1e033110210d1db30928d1140e017d2cc03f20e15117b1d20221dd0dc06a18c15e1610340a03331d219132931f23e27d0cd1f63322f42ce0e108a27229e2df1cc06015d04109113307b28312f2400822cb09e2f50fc0492b30bc2671db2021e206815000d3272580e106431e1d72ae3100ce1f00e825132117904e01011318d21623d23910d0bf22d2d90f802a0542c822f28b0b11ad2980682041d42dc0e706f2470222120670b031227004d2990ae2321a31661df29b10d1472b210c12c2c616a10b0431ff26215807e0991372ac0ab12128718e16c10c03126c2df2ae1f027225625f17906b2f21c817b2cf1ca08b20921314209924d1db13600525b0dd11e2b615e3271f8),
   (0x17e0671421991c317232f1402432b82fe1a712d0652652df13004d0c81201bd3341322dd2290ab0332501ab10b05401726113006917a0752710fa2012472542a800217f32d0601ad2c217d0ad0753061a122327828a1f80c310c1c61f83060321832ba1cd0b705725f1ba1d705703c30000923d1dc17c23922e1540be29632f20805c2dc0b512730301207c2611ad2810c816b15a0c00a82032020f80a33112653051de1370d11a52ae0041af0261d11c40000bd0312a510c0d620a10523b2fc26308e00d1a00d026103901f0012033292500ee1981be11a2a30640ee2bb01e0f700b1160ad23023901b1f70a42d832400d1bd2000c414f1841b914d07e2b820525a2d61b90451930a531203c2f40032d00770611a916126005208b16a3162f93071710921d03380790cf1630bc14f1682d92d11842620db1a51142910e616d29f12418c0ff01b2f10930562682822bf02f19d0521300a43133312623360ce1b60d506a28d1280f10a106610a0bf0350042711c8170, 0x3012bb2001c81b627329e3001133052be1080401b224003e02e09902410110e28f1e318419d00b2d21a724a2801cc0450f919521d0ae0440ce24526f2711952c21d21790a12bb20609626d2bc1f306925c2bb1db21f01721b01e05e04710427011c03a1112902d70a11be1ec2142b224008629e22b0d302d0991062102770f325e0cc06202a2fa1602701d014429115509511d01018b0382e505d2191df1dd29d0f02a723506c2c60d621f27b1240f71c71af0e70b624416625c21f2ec03e23f2e02330401eb0542462ed2330190cf1620b416c0b911a22532729c08f2c205a1320cc1901652fc11510001c1450830682190a021d21330032102e2ca1210cb0811771a82aa26617020a3312891b90af0111842fe1e40742e212f23d13a0d425d1972202072ca1522600e63022c817a0741d31710ed0c516411e16710d1ca29c31324e30419c0701b522c04800f2f831e1801262f504f2f52a42ff30522e1691f823a30b0422a71fa0a021721c1e01be2953142793320af),
   (0x18a1fb1f030f1f52bb2a330e26020f2eb31c20620e1b21e21aa33410c3131db0621770f61853021fa06c2ee10d2992542d400d2fc10819d2101a70f911d0cf31820f0890e402202818922300a06e20515623120413818e28012322922f1de10733333a3251db2b02ee15e10229e1971162242c231f2dd31723532504529726a23d24d2262521c12c917301005a04b0b517e1e00f11642011da13d0462b30aa01c0a525b2f10fe0671f42b62a306e1d80e917e1fb06c15129c0520940262e907e07e22c2a41083032d71252c306e31f2391851c90b621e1db26a27328c1ef2300eb31c28820a1052e81620fc1f72543081a60891ae0d704931b1b919d1e92ff0001ea2e21cd32722d19e06518e03a08b2282120b02390ea0ac1f40a314d08d31f18f0932ea0b82e326b1cc0e80b82400601e22c321330419f26a2100810612053000ff1e00373150071761762131e903a01a0110901cd0f502a0c81c714b25013719f1da04a13f2e913904123d1410cc0672fd31e006, 0x1791ed16401e02720a14d07409730d2d213f2a226632f1ec20420b2342b12321b028d00712130d2640531d112e13031718513c0030f50ce1f92b52390ea1510471671d505a30d3022fe09622b2c92540b714f2830550fb2552422060dc1921a80690520e01b31390ee0b819820501c1542d70d11811e723908c1c001620325722a0560ab2720220921cc2782940ab2850691421c526907604f26213225a04a0fe18b16f0ea1b409516828e1c330210813000d2761cc1ea14f28d28f10810c0a72540d42950ec1322242561011460c80222f314d0e02d10a01b604b11221b09d08404502c2eb0a52882791b31082520563132d10ff0b308c11f1c01640ec0102650071c024323726c0a720f0552cc0e12240532990e727a16402d1e02160751240120eb09e1d81151841401fb2e21de24d12432027532501b1fb1a10700662be2872a819e2712870dc22c02c30805c0b505f1863281b919520c2862690de2e608d1600e40a92b61be29f0831582e82ea0500732973090a7),
   (0x2070d50920801f203820d2c33230701541303072d42362de09e1bd1880f73002b719011411a0362da0990ee2b624731614d2da23e07b2a50fa0271cf28a2c612b0a51820f414619304b2e508305a2800ff06029e0ac03d0870c60e422627f30213e29a00e0dc3040d62c101b1361a11091832992c91c62500112422201812950191860aa1d50c404608c04f2002c62d520d1262710961851221a40471381092b30251af07e29e20e32113a15b11f0b90b60ec02911607e1f119e03e2f10b52c924423300c0941de2850101b613719c0453000ea1fa0ab24623a2dd1af0951dc24b1e421a2fd1e70b53231f21e609a0ce1631a603108a3102261810f123f20a0e01c50bf1c625e0db14613627e18e2610251962f515903e0ee0041202202f41d221927832426823502f26413f1af09522d12f1fe24311a08216a26232924423d09705027b04e1ca3262f523d05310119b15b24f1ee1931a02c71d30310e529c0eb08633a09628411d23f2ac00f28514f1461b0209042, 0x1fc23e12519b2f80e31992e80d103001221f2f22401022fd1851c403215e21e1b03102ad0661012b019a0671ff1d228823615d2162041b51110d230e31e15311523117301e0281ca25e1d42a70f43050a726c07404b23721c0c221c0ed2342391712fa15122e22b0590a03051490901162aa2572322d425a23904f12a2eb2c43280fb0743301e10270a626400228423d03820d1bb1700322411f40f31752452a820c0f420324027709b1b902e1c608510000429118f1ca33222921c2da0321182d530e1172210cd2b41800d511e24a0232c604b0102a00961560c726d06a1f91a92220643312ef24f2080f50d907d01c0272cc18506904d20026a21006a08d2f927802b2c505c2ea1293170db09f25b2ea0741c11d42d230d04222d2401510c214a20408c16908a32a1f60bd16218f2f927d1481d409902e22500f13b27a29025326b1072932e22c816425832420f2bb1720d11552b60fc2602df0d02db1f70a22e73220be24a0c811002b31c29315217018a1e419924f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked250 : Irreducible (OMA.S_oeis_a002893.g 250) :=
  irreducible_by_sieve 250 241 827 250 row250 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row252 : List (ℕ × ℕ) :=
  [(0xc408d05306f0ba05a0bf02707e0da0cd051, 0xe208f0970b40d50e80e80730950690410080a2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked252 : Irreducible (OMA.S_oeis_a002893.g 252) :=
  irreducible_by_sieve 252 251 239 13 row252 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row253 : List (ℕ × ℕ) :=
  [(0x7a00c0bf0d204b0830270910320740bc06c00e0530a1032004064085, 0xb10c90890190580070300a30900a807b0e208d04904104501402505f0e6),
   (0xc703b03607409703b0b40c605700b05d05d00609f04305c00f0a10ad, 0x300640df0730440a30980450570160d70950e10cd0580430650c5059098)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked253 : Irreducible (OMA.S_oeis_a002893.g 253) :=
  irreducible_by_sieve 253 251 233 20 row253 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row255 : List (ℕ × ℕ) :=
  [(0xeb03704e0760de03a0db08006702e06e0e109e, 0xa60b809b0b60850640490480530b10e00d00c9099),
   (0xa401607e0880510910c50af0820d20e504b0cf, 0xc30cd05d0150870b40560a308d06709f0c303804d),
   (0x5902f06e06109f0e90aa07a09c0a405e039030, 0x8e0180510a10d105d07800702c0d40950b00b006d),
   (0x4b0d30820bf0af09604a0970d906c00c0620c1, 0x5f0ed0e903b00c0c706004d0cb0d10df05b08904e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked255 : Irreducible (OMA.S_oeis_a002893.g 255) :=
  irreducible_by_sieve 255 251 241 14 row255 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row258 : List (ℕ × ℕ) :=
  [(0x340610630020a007109a0c50ba05705200309d04f0370ad0a706902f0100c10af04b0a302d03408a04201d08d02109b0870b10b90cf0bd06c0030a306c06f04c0030b7022, 0x3a07b0360b80450970cc08001505600c07b0a006404c0850b706709806e05600501004905304a07d09e06804602609f0070280ab0b002c00009508c06906305702608d081035)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked258 : Irreducible (OMA.S_oeis_a002893.g 258) :=
  irreducible_by_sieve 258 257 211 47 row258 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row259 : List (ℕ × ℕ) :=
  [(0x790b802109206d0d303f0ad0e30a50470d40960c700b04300a, 0xbb0c80bc0080ad0700810190b60210cb0da0930670ae06e01506b),
   (0xaa03b02e09108807003a05c03b04001e08d0170da0aa0830de, 0x6d00502e00b0530f004004e0000c909b03e03d04d00b0a8037077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked259 : Irreducible (OMA.S_oeis_a002893.g 259) :=
  irreducible_by_sieve 259 257 241 18 row259 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row260 : List (ℕ × ℕ) :=
  [(0x6d0400d70b00250a30e60e40a20c004405d06205000f0e70bc08e05809b, 0xab03c0d60ec09a0250c70470b900805704d09708d0af00e0800ac08304a0ae),
   (0x1303403106306304b0830c30850c50510610150e80550ee0640bd04e0df, 0x3d09b0630e60960190bd0250ee0af06202c02c0720e901c0710e80090cc01b),
   (0xa10a403608400601c0690a90b009c0510e90740460b907b0750cc0e4017, 0x330710a208201b03c01d0b002d0be0ba00a01c0630ec06000308501105104d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked260 : Irreducible (OMA.S_oeis_a002893.g 260) :=
  irreducible_by_sieve 260 257 239 21 row260 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row261 : List (ℕ × ℕ) :=
  [(0x970d007b09902a0af03c06e01803b0ad0a40330d600c0bb0de09e081, 0xb90a40bb04b02b0c10490990070ce07f0ed0d108601f0790ea0150c708a),
   (0x1e02707403504e0eb01500e0040aa00203e01901c0720e4028021070, 0xe02408c0bd0970c20950b80770d802f0970890450070c206704f0940ee),
   (0x2409305903003e0d50b407b0200d70c30140c80400d308700a0eb0a0, 0xa00520c608c04d0660db03404007e0440bf06f0d104900002902609b09c),
   (0x2202b0360990620a50b60ef0a10050990e604f00a07607408f0db0c7, 0xcb0a40d608606502601e0b406408b0650a90da0740ba05208d00e05e0a9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked261 : Irreducible (OMA.S_oeis_a002893.g 261) :=
  irreducible_by_sieve 261 257 241 20 row261 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row264 : List (ℕ × ℕ) :=
  [(0xd0f005406504404f, 0xb50b001f0f60e80350a3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked264 : Irreducible (OMA.S_oeis_a002893.g 264) :=
  irreducible_by_sieve 264 263 257 7 row264 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row265 : List (ℕ × ℕ) :=
  [(0x690df06906005603305206e02d06c03502808a0980c30e606408802c01f05d0bd0820cd0710d40a903d0180b20b9, 0xe40430980b307b0a005c0dc0d600100d03f0890a90820080920df0e501b0ce01809407e0da02207b0cf0210680e8072),
   (0xf0860a50e402f0b208301e0000b50c70390c50c90c304f0320bd06c01a04b0660d40390d20850a00b004809d0dc, 0x6402c0480c80230890680a004d0060de09403f0400e70d50a70a00300060a303a0bb00f0d207b03601806600b00c066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked265 : Irreducible (OMA.S_oeis_a002893.g 265) :=
  irreducible_by_sieve 265 263 233 32 row265 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row266 : List (ℕ × ℕ) :=
  [(0x780050f109402d05f00c0c8, 0x7a04e07f0140c20630e500208c),
   (0x7602404b0870d70e8031022, 0x1b01f0010ab0e00b709f0d40d1),
   (0x8d08000f0f10a60fc0f801a, 0x8d00104907e0b00180860120e0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked266 : Irreducible (OMA.S_oeis_a002893.g 266) :=
  irreducible_by_sieve 266 263 257 9 row266 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row267 : List (ℕ × ℕ) :=
  [(0x911b919f11e07f1751a91d10cf05021102a0171ec20c0f20f61231a510715f06f0791d90e100e1af0ab0681091020f609611018f17b00f00012c0391a01bb1960fd1de13f20f17d15a0571150691ee1e60b21281450af1491f90b21d015400207a15119e0a00f317009b0ba1b11c211219200d0c91fd15814812c10517c00a1ec0e81230cb08921f1ac17a16c02d03a0000f50040eb0aa0222180b30ce21208f1981c81471502102221490cd1240790530710b30aa07216f07812808915f03f0a00fc17a0f41f210e0502200461d61b418e0cf14d0a91271270e00d60e201912b02a0f01170cc1972100730ad12309913a0bb01800c04908f1db07a1ec0681c70f91c016e1271ff0d820219d0e417013411f0c62201331781050930001dd1540d30661d611e19501519419a14b1a110b21c1d807e1bf01404216c1180461a509004405f2181090070bb0660e906c1c50fb09702b00403815201f1191681fc0f402315e19c1051f00f01a100420700d0921cf1dd1a106309a10616317b0821a01971e517f0d809d0d30540f10020b2, 0x15c06600504c01c1bb1cc20415b14214d19412b1970de1ae1d20dc02e0ff06b19f06d03d0301c10960310fc2060f808506412f0111fa17d0c504a01011c16204212b1ac13517813f1460051e620a13700b1f40b40a10fc1fa1a21011861c808a1fd0301e021d05814513d1a113b1e418d17102508a0d60f20d515d03306c2051951bf0a91810540e21190c80281fb16004d1771121101931621fc1ca06d0a517513a15808009512406806b1e409108f0870ca1ce0240c02021950321eb2151db0831e21280ef0721961691671b41710991850a304e1b721c0dc0711ee0922071bf0fa1830a20780cb1e216f1860791ca20c19d2222070a11db1a21d31441951101691e101710c0e30d90f317b08912602f0e705420412310208c20e1ac02118e11b1040b517d1111552170c00f80401e418105c1d10610f500e0c40fb0cf0a120d1010711c613e15e20601d09704219c0d41930b204d1ce1ab0db0331711af21b1ae0041070a31db1720960ce22108c1571640270aa0f30992030b00cc0eb03d1421ed0ea19d1b21d21931bb0ab1f90ba),
   (0x1122020811ad14408910413a1670061f505f0c413907c0d10f50fb0e80fb08918e1170640250a506601310220e2010c30aa0df1a41e50391311d806721120e06017a1d013e2161211fa1b81770ae0221f31520ad0991532110fe08c1ba1920bc18406d0320111de20417e0cd1741110e41ce1a40650a405c0050db1d80e12051730df1cb1060ae1a40db1dd1a403314b0441c108915907f0a22081d01d41881290d219406f12318f1961db11121f0e91211790e11b421d1a207c16a10d1d30fe16801c1bc1cb0e316811b0891fc07616a02e00b1930b002f0070b010f0260c21840941f60ac04e1f112707b0af05116a12609d1ed1dc1ab1741f81c008f11b0011b709f19a12a07d1280011d00ed07e0a011b06a06d1a81ae0dc1290b00c415417405a0030cf07d1800de0d50b800411405e21d05420608a1e80f21b90751530930400df03203d14420206f0d205b10210502707f06d1f318c08604202808e15a1d11841dc21b0d01201550f51ee04620817c01d0e80e91350a40c01a10bc02505615e1001c60841c00b60e71ac087, 0xa01b71f00042150e019804f1c811a15a1480cf1020e20d204320d1d01e304517813b13911204e0882081571ec00017d01b07100906714112905f1b80c51381e20ff1280810c60ca0350031ff1f60b516201510410f0681661cf0800a602c1680601042030ee1c41e504905713712a1621e621511d1aa16900506a0d214f17f0811bc0f108015421719a0fd03f1310a91ff0190311b22010810b016909f1fd0d12220e517800b0361ae1601f01461e818c1561da0ed15918d10606a12a1aa10a1991340a61311090c416e0f709010313615412d0bf0321631411451fa0572101501bc1610710ac11621216b0481c01271cd1350ff04e16006d1cf06702d0560cc1361bb22211b10e13f1b313804208704e08307602d0c117c15d05c1990fa02802d0ea0111320c01b71b40c71640c909217311221e1c601d1a80b102014d1fd03e0f118c0b70f91621001fb13418b1b919d0c719102a0c813c1fb12102b0c30690280bf0220301fa0000a81cf1c20a720506d1e30a417914b1821b008e07e19b12813700021303f1260c11e50b20e11e9),
   (0x2a17b14d0e020817604e1e31250b62180f10891ed12e11010b1db07e02706521705a13c0870021b30f406d00e1af0b20bc0b30130ae0ba0ff1f31100271e60b21a805f0f41e50351d205013403f03002e1ee19e03c13415c1c813910e1d01be15109b14809221d19017608b0dd1cb19a0d91ab10311a19916701201d00005602c21e1171340191670a40d30b12171f21a219011f20917a0650dd01021f1720f01730df2120c118217b1171eb0a114e1560901d50020c512b0a40f11821e91f515e2070a21d506f0140730621c118f0fd1be1850e913c04a0d00c90411d60d10fd20b10b1a219d02916414c1621ab0b22221710672200490ec04620202d02d0501b71dc1221c21d21fd0540041a91970a105516115505d09b1720f013509104d1d50620971940db13e01f1fa19a0dd13e0380ac06f0b806d1d414f14e15f20413e0f21c210f06d0700e601f1c705609114019c1871db16b0b51c00a621620f19506e1e11c410c1fc07c16209c1e916610208d0951280600cd2130cf0aa0210290b30a91f82220cc0a21e51f80141ce, 0xfb00a1381cd0160b61910f20362080c204c01c21a1781be0b21d702022120b0d11ed12e0f91901551a607c14e1840a606c0cd03a0060fe16702b0491fe0b01e91a800b03a0d420e00f05c0250be1cf11510f20f0690b005f05a0f902b06b15c20809614d0a70fb12b0ab0ef16f1041642021b31b00aa19d1711f20a51610e61ed0511a70d40b51bf1660ac08a1e10b81b20040aa0450ce1630ed1f90e801c13b0000ef15b11e10f0250781d91320371f215b1fe0b001b1bf0af03a09921e07d0300da10d0091f50ba1411530170450d619c0f120f03a11620316106714f17218017511101020f1d713b08f1b90f90460ae12a0811241461470c60801722020481e002418a10301715921100d17008520c22208a1581120a80cb1ae20804119b1a01480c10dd05e1c80fb0c80f50e60ea0600b117a12515a0771f30ab1101fa0d31b019108d11900a0000ca1f506315c11106c12602f0ca07716c0470ec0581e81361de1421131450d11fa1e31b910a05607411c0ee1071e804516a08020f1630221500ce11a0021ec22220c0f40f0188),
   (0x1ed16f01f01d0ab22111d15420c1430730ca08a0760991791fc14910f06d16902d06c1ae0c606916814116d17116700603f20a0ba21d17c0830bb1ca0ca1ba11e15c13b04c01a0ed0461490870191461080b912b1930ee1e309f0ea1150cb0040e51462150561051db1c201e15c08a0541330700a213b07111004d00913d2201b804c1d420607b0d315105a06f11011a0c105a0070ad0880d10e01751c51da1b420d1d501412201a0cd16c1730510a105419000e15a0d71030861781cc1c40c51f40711a71591e101615313a1960c119f1580051570be0b91d31eb21e1f51441820ea01f1e521a1d60b305a03510f12916d1fd1b017805d15202b0f51c91521f31aa08a1ef02e1de01e03b0e80d51a121711b15a0e712519b0bd0ca20206512d18010518700918f04c0b90a717712c1da12b08619d0750f10760400780811801901e613413d0150eb0900891ce1c418619008c18d1c015d07a01706915614416b0531850a810403610001205b0081cc2010cc0fd1422041d81c90b81d716620e16816b00a1cb2090af21e15d2191bf, 0x1e11701ca1a71ab0801fa0d31de13612c1740ba0b919a05a17b0dd06814217d07200601f0ed0f416a0bb15f01e1d420a0061fc1be08819c0f01cc2130811fb00b03c14d1b811c0ad1af21f0120be0d920b19a1741440de2061c51141cb0711150c516e1e21700d403b1850df0131be16e17d0631b516814912a09b12d0f113805911a1a30091100f419319e1e31861c40d01e21180450391971950901bb0ee1dc0d307f14a1ea11d0771f006202a0aa0ae18c1121db0bc10d07a21514d06616d13f0951320690080e507b00d0621b808d15d04b0f31251ec05217c0650b70a60d71d319c07404a05a1d01c519d03c18319c1bb1331c210c18406c0420961261f51831620ed07c0e80370a709601220d0601d611f08b0f70101540f516206c0301390ee12a01703704102e18c1731301f40e61541e11122101bd1c80d00dd1871820451020d70bd0de1e021519309b0db0e41d620716a0d401b00d16b02b0441411781ef0e31370071d90850131f01ca1860011620b207c0221ff06620602d0de0900711191c10910441181d40830861e9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked267 : Irreducible (OMA.S_oeis_a002893.g 267) :=
  irreducible_by_sieve 267 263 547 267 row267 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row268 : List (ℕ × ℕ) :=
  [(0x1909e09c0410410490b609d0ac0860110a409907706f0c208c0b802d0c102009406401f0a60780c302e09c0710780920440ad0280320620470ad0b806a05504b01a07b0510460af09103d01706e0be08b06c0a10b108803b0860ba04406f00200604f035010054024, 0x1d0610740770c30a907e05500e0aa05701e01b0a006a0a100b02302402805d0240a200e05a07d08906b0910980610b502907f0b902108206300403b06601801a0a101c04c00607801803f0570950000490ab07503d0890a00710730a00a000d00a00b0b708400b03d054),
   (0xaf04f05a06909906a07102805502b0760360370c405504700302507a02d00d06c0bd0790860b80ba0be0b803201208f0080c10950810100c307c03b0390370c307604f06706200b0570940960750b401808f07e0870b102400d0bc0b207005506307402b0a70280bd, 0x6208401409b04509906603203f04605d07b01d01300506806c08c0a30830a403802e04208602e07304103804f0b70c307f06009807203e09d01606403b06b05906d0bd03306d05e05907504b0be09c0a601107d08a0ab0ab04507e0c204203e00602b0080bf0be0b0099),
   (0x6f07205201a0b104808f08200107d03603e07f00906905b0930c20570ba07802e0180560070740090530650410830c409d0150230060330ad09400101103b0a008408f07903300f0af0160680520be0a405601504b01206c04c05b09904101204503904405906809a, 0x4107100505d0020af00b06d08b07407d05801004800001304d0a90200370330a807b09804508a05701d02909209c0a301d01f05c0b405d05f0a00b903c0170b302e0c004c03c00f0b107d0a308a0380320310b605f0310c109d09b0b509c0310330b203803d007061008),
   (0x7c03501301506306b0650b202006b06908f0090910b605304b04e0950230160a90b60b707202204d0320780560b202a02e02a07604801c06a06e09405c03a03e05f01a03507e0b004905400500002f0910ac05400a05605b05501c04103a00909004402e0970bc086, 0x4209406c0460070a707402207202e08e02d0410b40000ab06905006f06b0a60350b306204101b05e06d09409303501f0040b405605c04108301809208e03f0a40bc07c03007c02901100301203005b04105407d0a108c0a602906708505105903504d09e0b708c0a00a9),
   (0x240a10600710350ba09508203c06d04d0150c30a20650c202b07b0ae0580bb03601009a08e04503404005908e07205f01307b01b0b501f07505d09102d0a00910770170780b502907f0b90a30160a009b06f09300007e00a05f09305b05807704e07a0700c103c010, 0x5103409d0630a809b04407b0b90a302c08e0bb04c09603004702900509000104d08a07805f09c08e01c04303105d05306c03607f0980720a60250b100609e0aa06505b08d02a06108b0420b605e0200c20bb0bc0b50af01903003b04e0b306507f00200604c0aa02e062)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked268 : Irreducible (OMA.S_oeis_a002893.g 268) :=
  irreducible_by_sieve 268 263 197 71 row268 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row270 : List (ℕ × ℕ) :=
  [(0x9d0800db0360f60b6, 0xf307e05d05602f0a705d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked270 : Irreducible (OMA.S_oeis_a002893.g 270) :=
  irreducible_by_sieve 270 269 263 7 row270 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row272 : List (ℕ × ℕ) :=
  [(0x1103a0a80220f50270c2099, 0x10500608c02505406103509806a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked272 : Irreducible (OMA.S_oeis_a002893.g 272) :=
  irreducible_by_sieve 272 271 263 9 row272 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row273 : List (ℕ × ℕ) :=
  [(0x6800a0740b20960bb0110590cf03d02a08307f0b003d02d0950620cf0c00770870ce05600f0aa09f0ba05902c06909b0490720460030880710100b30280bc0ba04e0830210390550730ad0950450880730390080cd08804d06f00f, 0x7c0cd06009500c0b60d10610c80360a60340470760c502706205b0ba04508502704805708707600c03307501005502205008a01500708401405c05b00f03c0950620c006f0d202803309708a09504e00001c07500e07e0cd08807402e),
   (0x1b0930760210c307303c0cf08c0b60c40b80a204400d05b0210c00190200000590a703a06e02b0ac05b02e0720b803608b0aa0c409404c0130a007e05f04404200d0bf0030ba08509f07d02208203207102203a04f0ca0970b40be, 0x750270170bb0af01609405108b06701902e09f0010720120ac0b100504103b02d0360340130960a90c209c09a08a01409404700509b0b80130a30b10a006905700e04b0c809006f0a301e0310a401606805e0a704806406e058003066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked273 : Irreducible (OMA.S_oeis_a002893.g 273) :=
  irreducible_by_sieve 273 271 211 62 row273 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row275 : List (ℕ × ℕ) :=
  [(0xf50f909904f0cc05100609903309806b03505f0870b70a30dc08e0a30b704f014057, 0x8a01106f0880fa0aa0e802e0530ac0b10c400f08e0a10bf0ad040014083033025090036),
   (0x5c05905f0640d609d00f04602c0cb07c08f0210860c00ed08f0470600f809f09d092, 0x7101000b0700990e90e403106f0f90d30a00750770cc02b05503e0c30d800504308f0f8),
   (0xd006602a0370030720e00e60c70a20380000380260590700900b901701c0ae07100d, 0xcc0c502b00b0d901102b0850ab0060fa0d50250e80ab0d20cf0ea0c505a0d103a088075),
   (0x9c04f0ef01d0330b40520770ab02a06c04a08a0d207e05b0ce0ca07702903b0d9052, 0x1a07b0630730660b50630b40220ad02a04e0ca0da05108e0910b403603800209f0b7089)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked275 : Irreducible (OMA.S_oeis_a002893.g 275) :=
  irreducible_by_sieve 275 271 251 24 row275 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row276 : List (ℕ × ℕ) :=
  [(0x4c0d90a405a0910b2, 0x8906601b0890730870b8),
   (0x200750130000d7021, 0x830db0ef01e0100b90fb),
   (0x7808d08403e105012, 0x5e0130810c80aa0b6005),
   (0x1000cf0b4067032091, 0x820ce0af1080d40e509f),
   (0xec04f02e0d6081101, 0xfb0cd0690a90a00ba0d1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked276 : Irreducible (OMA.S_oeis_a002893.g 276) :=
  irreducible_by_sieve 276 271 269 7 row276 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row279 : List (ℕ × ℕ) :=
  [(0x2e09e04402a09f07906e0c40550f703003c07107806e, 0x3a0810cc00407d0800b30dc02301209809a01403e05e015),
   (0xbe0920320590de0db08207d05a0570b70750dc00401b, 0xd402c0cf10104e0900d40a204208900a0290bc0bb0d607f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked279 : Irreducible (OMA.S_oeis_a002893.g 279) :=
  irreducible_by_sieve 279 277 263 16 row279 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row280 : List (ℕ × ℕ) :=
  [(0xa40cb0da0020e80e40c905308703a02f0610ff0bc0a804803a01e0210bf07e00c, 0x310f801507902f00c05e0120dc0460a70be06102c08b01007c02404d05b02606d0ec),
   (0xca08f0520c302902c0790dd0450100220560df0af05d09e0c30a10e803a03103e, 0xc50ae09401c0300200330a40870cc02f0ff0670560a30d00640000600300450560b1),
   (0x390c410006e0e70070210a505600a02508700702e09e00a0a20930980d60ca0c5, 0x4603705a08005303102d0a50090bf06908d0d30140ad0890b207606f0950a60a4088)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked280 : Irreducible (OMA.S_oeis_a002893.g 280) :=
  irreducible_by_sieve 280 277 257 23 row280 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row282 : List (ℕ × ℕ) :=
  [(0x970af037107, 0x1a0f403009f0ba)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked282 : Irreducible (OMA.S_oeis_a002893.g 282) :=
  irreducible_by_sieve 282 281 277 5 row282 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row284 : List (ℕ × ℕ) :=
  [(0xef0010a70ad07701e, 0xda09b03e02c10b0900c2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked284 : Irreducible (OMA.S_oeis_a002893.g 284) :=
  irreducible_by_sieve 284 283 277 7 row284 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row285 : List (ℕ × ℕ) :=
  [(0x1ed2491481fe03d02822e16a21519710221113e0e417600921d19623e0a31cc1340971eb0dd07e1ad01716c03b0ea2421bb12f1dd0bb13212f0860261d516412d1bc0331ac1da17e22819009f22615900e09e04b06807921f22b1172440960d21d515c0330980421751c61680cb19b1271021c81ea2030810dd04e23021d20c03c19c18e1670f40b41d51170331890370a202c1c317e1c407204a18311424f1dd14024e1ac1102430101e912224c1f10e705f0940b810f1440f71ea0b718208223a1b40b019b1350d000d0e11941b806e1271c01aa1b618e01f10f1d80130170b80c11ce16d01d1da1f01160381a115f11107005b1d50c21ad06a09e14d0920030c71c011306a17f07012523e0620af2510322281e914b1e821d10907d09506d2242370a81b924308c1c21c910c0e114f0171790dc08a12909506e0921140ab16b1510c61891711e30021331682091b11790e00f41b101707a19d01003d2282261640d00fc1ab09a23001f0641f012b13500903413f1c11231570f607a24c0d00ed1f32000100620611d80c70cd1db13018814b1f603405c22f16e13408601624103815e0ae1c21d1256, 0x14722804421f04c03a0e209315313513f04415917b00311210410025216d2240121b722a23204a0910411e92381ec06e14a0250c209b0bd0511b41021771c61dc10c10212b0d003c0282290231070b40710890db1d10740410f01690fa05a19c1be2190d617901317b06f0450bd01b17102508a15217f0e619b12b1661990dc2011951381872060ad1ba22418323e01700003d0a908919810a0f80a310c04621f20914014d12a24e12801621b1e103002b21619622e0840431941e520f04b0d71640d922207d1591f500f2460fe0da08d0110be16e1e219b0af20925207500f04e0bb08505c1641060c41660e305a02f1a01c01a21711da0a916a25107e04e0e30710af0c80840521ae1172460240140461831271342271a80d017a18c13812a0261081591f82300850892211f50780cd04c03f02f0af2001eb1af1341770d91af12115b1e801e17713a1da20b16f1d910b12724c21c09e03902820b0ba0291d30101ce02905613220c0270a70f01b906500e1b51df00124b0211c419023d11803f18306e09d09b0690ba02a08918b1b802d00405c0c80290e30530910e81051bc19d07e02f11c045237058),
   (0x1200db0af0f11601ee0a207e1b007e0a10a21722501310141a017f0011771681d41650450ee12a09f0981820a115116405222f1b314a09206708816d13e0b90530821cb13e23003a1d211f0fd12017109a11706d21921b1ef08f0411b00700320f41520971032040220df11b21508d2071920cd0f11441e91ba1c20fe04e04810c16614c23b19806b01c1bf1ca0f119205513918c03b00803c1a70350f20cd03b1730b105e03c01e2411b01650410641511221c204312921907e1660571821b40550c92242110551ec09d1891901b02170930561e90010300850b705414b1e00eb0fe0fc0aa0e206807106c2410f11a210516518817f0c71e80951df19212700e13d0691cf15024a02014c03c03b17c0400c811023316f14715f05800212504b15806709c09d0fd1f51330d115111301512f19c13602102a1831fa24805005c0eb13a10e0bc2540b805a17a0f520b08f1c006321522c0cf14a16d0070ae0f000014f0ee05c2220ff03608005a24a19613208f1fc1ee06c0201521ba18a1121ed02605a03d19615a0d010b00515c18b09c1eb15320b1ea1ae10920f11506007123f0701910d90b30381d5, 0x2290ad06701e11122118a1de10d0991851441ef1b412e15407c23b1a023a1ac02d1d40f00f60c01902031ac03e15b00d1cd1362050d313512f19222516107d1ee21c1711900de1da24a18d23c0511861bc1e31c612206e1e90c30bb23a00d13a0b605801e03e03b03814415d13504a0c50ee2500fc00c0950561050330a90d820a10120605b0be1921581251201bc1cb05908916803e0151f21170910410c00db0f52371e212516313803e18a0f51d61c70530990eb2360fb17a15e06023f1e116e13319615d0f215b15910d0a81960f100c1a30dd1220bf21602113b21317918f06908320f04d13b14408009b1cb22d1bb24f22e1ef0211f71c813423919421817714f0572370f609e08221e1790141a916c1fd0240940cb23c1ad13a1fc1dc0132481a318f19f12400313b04a09921d1441db20f16719414b09b12416d0f315c2261361571de15f24905b1d42181f01a806e2310dc13f0b921d15811d2261421a40e110100602c1150241a11bc0251d30582340192390f30f80a725512b0d71d30c91841371be1cb20b12613923c0aa0380850012142020ba07111319118f1df03711b09c18c03e12a1ff)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked285 : Irreducible (OMA.S_oeis_a002893.g 285) :=
  irreducible_by_sieve 285 283 599 285 row285 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row286 : List (ℕ × ℕ) :=
  [(0x1d09008b05302506a0c01010150080cb0720ad0800a50930cf05d07b1060da05d, 0xb609308a0280c01020ce09d0eb02e04e08509d0c805201a0ef07908902f0640f106d),
   (0x8b03c03502d0c90da05d0310350a709c0d300003307b02c03803d09c0ef07c036, 0xab0a50b40c00990240bd09103e02e0c50f307f02c0bd07a03d0780f300c0b900e02a),
   (0x330f700d0ea0b305c01908f0a60e706f06b0b407807308808e0eb0910c40de0d5, 0xa50ae0b101100e0550c404e0b40270100601010bc02b0e20d80d10990520970920f6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked286 : Irreducible (OMA.S_oeis_a002893.g 286) :=
  irreducible_by_sieve 286 283 263 23 row286 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row287 : List (ℕ × ℕ) :=
  [(0xd30a20bf01010c0f10eb0fc0e7, 0xd40720330b20c01010e410810b057),
   (0x300ef0d90340aa04606902a0be, 0x3d04d02f1080c600e01510c089094),
   (0xcb03911209204c0e907b01c0e9, 0xdf0650520fb09503b0690b10b210f),
   (0x181140e611009c0df00b0b00b3, 0x5a03200705c0c009505706b01f0d8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked287 : Irreducible (OMA.S_oeis_a002893.g 287) :=
  irreducible_by_sieve 287 283 277 10 row287 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row288 : List (ℕ × ℕ) :=
  [(0x1f02c02a00702d01802c00600000301600d02d00a01400b00802701702c01902d01f00402b00301801101902a00602301401101002901c00102302601600d007012016008009, 0x1001b00d00400d00a01302900b00502501501401701901702600501d02202801501301f00900b00902500f01902800302700902001801b02101702e01201002201102a02101d00900402a02401f02502e00202d01500601c00602402500200f00d00702c02201b02402000100201b00001800701001402c01601901000300200a02802b00b01502c00200800500f01c01801c01702602501d01302301100f00b01400602d02402402b00f01802d01401501a01901800d00001401100502000201701401b00401700900c00101901001a02e02201d01502301e01f00401f00600401400902102000100d01f02802e01702301602a01700701502800902901d02001d00f01001300b02002701800400202802c01b00802b02301200a00402d02102501100701501c02201e02b00702200f00e00100102700400702200802302601102701a00d00d01b01f01a00900401201201c01702302800d02502200a02a01c02d02401502000e02002801602d02302101c00702602701802702c02102901b01d00701601a00302300301c00501801d00100d00302a00800900b02701f00601501b02500e00b01402100700e025018),
   (0x2202e00700001501e01802d01d02701201801f01700d01d02101e02002700f00c01202a01f01a00301b02801902a02d01201d00901f00e01302601c01100901900900500502802b00400200b00201d02802101b02e00e00d00d02401302800802a00f01501702802700e01600101a02e00802a00400800d00600b02a01e00e00e00702701101b02500c00602300d00700400301702100200a01c02601f00e00c00501102c02900601f00e00301e00f00802100e02400e01101601600101c00e02501400500e00901800302102c00e00201301600d00201202b02302501c02300d00801f01602802d02702502b02801f00201201d02300a00402601402a00601c00601a01b02901001102a01201b00502200401d02a00400402500a00200c02600601901c02202300e00900501400502000902901901801202802600b00001c00102b01701600c02801801d00e02b00002a01401401200100302001100201201102201900200702201901700800f01a01501501302a02e02e02202802e01e01001900600701302801d01902e00c02d00b01c01c01302601800802400100b01000001500a01c01602a01001d005005, 0x2801401801e01102101501502502801c01e00201201101000200001e02001800501f02302900601601a01400d01b02502702502a01800b02002c00c01c01c02001501602602c00f02401300b02c02200601a00e02401d00b01802701601502101f00802901000d01801502801f02201f02501f01700002302d00b00a00c01800a02500b02801301e00b01802400502202d02702801a01b02402600c02901201c01902c02800800f00202100401401e00d02000a01802e01b02c01300f00b01f01c00f00700202502301f00302c00000401502302c01202001d00b02302902000a01001f01801d01c02500600200e00800e00201d02002002902901202701101b00a02d01b00000201201a01601e01e00901100c00302201300401102c00701702900202100200402a01f01e01501f00502a00602702c00402b02a00b01900601102900102402e01c02e01c01a01402401401102000101d00300c00d01a01d01901402802601a01b00500b01400800201301900000e02a00702802300901800800d00501300a01701301402d01100201100701c00802c01401702902e01e00702300002e011001013010012029015003),
   (0x1c02c00002601401501f02b01500f00f02201700b02601301f00900c01302202d00701502500702000201802902502401102202701300301402201f02a00601a01d02201b02301601300200701302901600f00100e01f00302d02e01502e00c02901101700901e01901202900201002601702202c01401401802000601c02a02c02601f00d02600c01300601301702e01001a01b01001d00f01f01d02c01302801d01901702001f02500501001801402302800702001002b00a02000f01400901e01200f01c01300900c02d01f00501c01002d00f02a00f01102701901001f01e02601501002e01901a01702b01801200700a00700b00202b00801701502c01902b01802800900400102c00f01100e02801b01101e02101801401702500d02400202b00801b02800300f02501101302602500001002800c01d01602701402d01f00402800001000201f00800901101e02501b00201601d01e02702300b00e01501400701901802200a00400902901b00202a00800700001f00a01400f00802200501e02d00f01702e01a01302302b01e01a02c01f01300e00700000801901502801e00f00901f00202b01f027001, 0x2d01100801302702400802001b01101301000e01500502800d00002900a01700701b02301f01d01802300002300f01001d00000d02600302e02401d00200d02002d01b02202601000d02101101b01d02501201e02302500601d00600402802c01c00402d00200b00400700b01000301301100100a02102602501800001402301802301d00000401202901d01901a01f01c02b00901301100102100802e00102301f00700200901b00a01402402900f01a02300301002300000300500600c02600b01202001100401a01d01a02402602c02b02101c02700300500502600801300101402700902d01b02c01802d01b00201900900201e00802602201a02002c00a01702500200802300700400302600000a01b01f00300501700200b00c01901000500b00e01701300202802202602a00500400800402301a02401100e01501d02002c01900e00b00a00200f01702d01a01700e00a02402d02400501501300500701700801c01b02b01300902400202e02201000902200401c00c00701a00301c02c02902b02b00202b00301002002500a02e02102901b01501701402300801601c00800100601f02002402b020007015),
   (0x1f02501501402602302c02800001902d00800101600202000102701600501d01601c00f01b01700401a00900e02501001e00e01802402800c00c01400b00b02d00c01800701c02c02d00d02c01d00f01a01b00500902500501200002a02900100e00600c00802c00801900700901f02300a01b02b02302402100b01900501f00302501e01402a01900800202b02a00e00d00601b02e01c01902d00102801f00100d01702600b01901d00e01301802700402700401000d00002c01001500c00b02001800a01b01902701301501302001701a00c01002e00602302901502a02000601500d01600401f02b02d00c01400a00100802601900301900100802b01d01301c01202e00c00802301a01600600101002c00301f01602b01a02601d00a00700902500b01700c01000e00302500502e02d01a01700002801901002c02501900802a02302a00100400d01700d02d02b01f00201602a00500a01700f02302e02e01400000800f00102d02800500201c02d02000602002801802601600002100100400a00502801a02b02a02e00d02100c02801a01101602e00901901102700200601b02302801f02601900601300e, 0x602b00c02d00401901002901601001701902a01600e00000102401600b00b01f01502000d02001d01100c01100f01e02601d02701601001c00101801f00501a02b02501f00d01a02702c01701202801902102802b01c00501700000100400602b01f02000101202200c02d00501b01b01b02d00602402001701a00400201e01200701401c00d01f00002501a02100701302801f02801900900202101e02c02e02701302600600600901401c02a00502200101a00f01b00602900e00d00600601200401400e00b00002e01e00501200d02701802200c00e02b01701900e00100701700000000500400700702700802b01801801401400202500702102001502602200b02501900f00501b00602001a02900302902a01000202d01901d00002c02c02602402900800502101d00800000701701602901100100001f00501301500302e00f00802600000c00102001d02900202400c00302800402c02900d02601800800600100a02302400702100000101400b00700901f00c00502100802c01a00500f00c02202c01c00702a00f02601e00d00901102500100300b01900002700202800900a01d01100102900200a014),
   (0x1f02401600e00000c02101300a02c02001d01f00101102e02202302801101f02b01902202301900001801001a01700f01701100400902701201702902d00f01802001c00200000102602900702600500a01102d00802700201500e00b02e01b00701002000900602400d01100b01301802900502c00101b02202e00902601202202801c00702a00002b02c02e00a01002c01701601502300702b01300801402000e02501200a00802200302801b00900702101000902002e02900e00801401c02d00700700a02600801d02200c00602901401c00602600602101900901b02e02201901400000c02d00501301c02e01200a01500000c01c01d01200f00501002400900e02e01802100c01f01e00900201c01502202901c02a01101b01401c00b02501f02a01f01002302d01d01f00001c00300002201002301202b02802902702601e02e01e00101202001600400002602c00900302902700e01c00901902b00400e01902c01101302d02d02e01400400502501c00101f00002d01700b00300d00d01300c02501002800302100601302801300400501201201f00401f02300002d00400302801f02601002d02401e, 0x2402e00101b01d02a00400000902602700f00601402c01100901302102801602b02801502500900e02200500802600400902802801101300001c00101501902500301c00e01002d00c02a00002001001301901502002901b02901c02602d01e02301401c02e02e01e01701c02302200a01201600f01302601900b00600901900702b01301701f01d02101f00702d00801f01402101a00802701c02502700100e00d01002400d00e00d01502302b00401b02800801e01401701300c02c00a01c01f01f00a01501801702400a00701b00e01900602500c00600d02702502702401302c00a00a01b01501e02602c00f01f02402d02701302202902100100601501602e02202c01600100402200500e02302700302200601500101c01300d01901d00200002600702d01000502c01b01602802200900801601d02a01902101c00f00302800902002801500e02902200400b01802101a01802e01100d00600b01400202401301e02502702201601b00602800201700401d02400702700901402b02102002b00102c00c01a00001b00b01b01601301701401801b01f02201c01000e02c02b01c01001a01e02902500101b00f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked288 : Irreducible (OMA.S_oeis_a002893.g 288) :=
  irreducible_by_sieve 288 283 47 288 row288 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row290 : List (ℕ × ℕ) :=
  [(0x790100170b80440f308d09102f0360a3065, 0x70480b109003006105b08e0610260e00f50c2),
   (0xb30d905a02f0a00480ed10f05a09a0fc08a, 0x700ab07902e0fb0160d205b0340c900d03b02a),
   (0x800dc0bf01209e02a0330bd0d40cf0a2074, 0x6e04808c0200a00af0b60260ea03610d0b808d),
   (0x510f303301e0b007308c0b910c0c00b2013, 0xcd0d60ed0641120db0830e60640c61080fd114),
   (0xd80f30230140490330ca07205d03700c0ea, 0x2710b0fd00d0610b906001100703a06d0dc0a1),
   (0x5200505c0450df09f06004d09706809a0e8, 0x111207f02a08d0120d611104210f04706207a),
   (0xb00920820640d102b0380d103c06601d017, 0xe10102c0f908a09805800501203f01a0a806e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked290 : Irreducible (OMA.S_oeis_a002893.g 290) :=
  irreducible_by_sieve 290 283 277 13 row290 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row291 : List (ℕ × ℕ) :=
  [(0x1906106303e08e06d0420b30ae0960d30f00c70c80490911030ea07f, 0x530d804108600508909f0b20c00290d903808b00b0b20fa0740280800b4),
   (0x3203c07b0ef0de00303c0d802404a0ad0e80ea0ab0f102505b03c09a, 0xf20bf0fc0d006f0de0ad0400990b70030eb08b10406a0580270390c3040),
   (0x1090d108603905200c0c30fc0030a40500320fd0ba0f60d30ba024106, 0xbe00f0da09c10503e0170490410af02303c0ea03f10c0af0cd08e0c709f),
   (0x400d610a0010680c106f0ef0a90e50de0330b702d02a00701200109d, 0x10c0850ee0490cc08103000f1030970570a005d0c60c706200007f016067),
   (0x10500701107f08f0ff0f007703c0ab0d608400b09704910e02407506a, 0x5a0c00e00bc0260100030350260300b905f09c09a00a0cf0c80c50ac0d9),
   (0x620100a90840e50ca01607902605010907b0810e309d0a20b8040011, 0xd20650850cd0720c103705006a03001d06504e0a50a40f80de0a004a020),
   (0x5c02309710c02705009d08100b0520e30550d70770b202f05f0370f0, 0xb203d0ce0e300d0f90cd0940f502809e01b0ce0b00d80af0dc07502010e),
   (0x930e21040520a300c0a00dc0ec0f304d07e04108705b0ee0330710e7, 0xbc03a07f0440fa0d20f110305509105501b0af06e0ac0a208b0af09a0de)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked291 : Irreducible (OMA.S_oeis_a002893.g 291) :=
  irreducible_by_sieve 291 283 271 20 row291 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row292 : List (ℕ × ℕ) :=
  [(0x8f03302408000002103f0460d909e0ee07f0bc03b0720880780490a606808b0dd0ca07f0cd0b503306005608001b0b00ab0890c509d00802b0380150a60510b700506005d01f0e50c806d062072, 0x940d102309a04d0e409703d04400304d05304306f0570b50650c409108301705d0ba0d40c70830ba0130cc02c0ab06700907502e07b0080b40650e80510e105b0a802208708905d01a05001b02b003),
   (0xe00bc0280d50af08f07c05505101e04507908e09701e0d00c00670d40280820160440b405e0a100a0700b20a40230be0e106606300900d0940240d30410e204308106e06c0ed0c909008204a0e7, 0x2302509605400d0c20b30e50df09907a09a01509e0d302900f08d05000b04902500a00b0d30d60dd09c01703002405d0a103d0a102605204903f0460430780c50d40370ba0920b50490c901105707a),
   (0xc005106903705d0ae0bc00b0a002207f0e907c0210910e20c100102409d0060ed0ca0830a100b0b406d0e50460c609600d0210ca0b107d07800400802205108f07a01c0790df00e09202d014047, 0x9a06c0320220e30db0560af0ad01203c07803302a0770a106d08d0730950770a308604b0aa06103b0d40240980a504c0470ee0350460a302803a0b40b90c50a10620130080ee0dc0630580280e5095),
   (0x690be0380230120da01a04b0b40360ee03802b0820730430c50cf0d002904906b06003201301b0ec0d401000c06c0580d90e30b80dd06a0170be0c406300903b00d0210ba00f09002e09e0b00aa, 0xcc0520bb08805303106103f07209100809307c0eb07e06c0190bd01d0b100a09f08600a0d502008e05b0740b10b90e20c109e0d400a09a0e40b609c07f0650480bd0a105805f0730ae01b06b0d10c8),
   (0x400d008c0640a002b0d90280630270210d80df09205a01d03f0820140450640b409f00c0550860960290690c00580930930e308e0d209500504c0cc0a600c0c50d10620b109803c0cb0570800e6, 0x4f0e200f03201c09e05007e00105e0ac09c0b20b80cf05f0880b309d01708e0610df0e603e0be0170ea0cd06d0220cf05506103b0830720c900201a04601e0df0980cb08d00104f0cc0430b500c0cf),
   (0x790d506c05707d05e05200501a0b105d00f0880ea04003605a0bd01001e09b09a08201f02f08f03a01d07606c0780c708002600c09c03c07f02c01a0640c40af02a0da0330b605e0240770ba0b9, 0xb70ce0750e40740de02706a06609309b09c07808f06a0b70e80370ce01d05202303404b0120340b60380d900c05a0a304802e0a90a407205e01107a0930d00340ac03a0580060500d00020ee0b60b2),
   (0x1a06e0510d100b0b10300360ee07e0710810e70990d10510da0620a003301f0db0210460e50d807b0a50d10560090740430200d30cf0290090d50de02c05901d0b205c0590220be08107408603d, 0xe301601106009c05e07d0470c304e0ec02f09e04800400001d07e0870bf05003a0ea0aa0940eb0080a60940b30660bb0d101a09800701a0410c506f0b90c301b0930350560d102f0800a707009505b),
   (0x208002e0ac0010dd0cd03b0320500d90120d407a0ee0d703203704c0dc0cf0d30700460ad0a90370680b101607b09d0bf0360a80be0310380be0c10450be08c00607408a00d02d03807b0500dc, 0x660010610860e802202f0c403106f0590d30de04702507d0100310b007800e08308c00a07208f04e0730b902703d0a203f04f03c0e60640a40dc0190b908f09a0060ad06d0e30bc05a0510ab0e60c2),
   (0x30260130d408c00002907708508600e0b201c0250950c20200520a100e0ba0c608f0ca04601208d0d30420280680a605105809e0480d70140120a50250eb0da09006207c0120620420570780c1, 0x7a01000e02206702709f05c0d20bd03b0d60ea02a06306e08c0ce08f0be0c20ae0df0980750490380a400907607e07208a01e0a306c01d0e00ea07b0b104c0cb02d0820c60a907c0440a802008a044)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked292 : Irreducible (OMA.S_oeis_a002893.g 292) :=
  irreducible_by_sieve 292 283 239 53 row292 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row294 : List (ℕ × ℕ) :=
  [(0xd0a003500c0a201900603d0aa0d4, 0x4008306c0f10860810530890e502b029)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked294 : Irreducible (OMA.S_oeis_a002893.g 294) :=
  irreducible_by_sieve 294 293 283 11 row294 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row295 : List (ℕ × ℕ) :=
  [(0xd90d50800290dc00a0b810308508005309d0580a90b50cf0f7, 0xc40d20050cb0df0f30240f703f04f0e90d10c20070f80b303b02c),
   (0x870ed0730110230150af05b03809d03001001907610706c017, 0xc504601f10d04c03301e0ec05f0420890d000700c0b30d306b077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked295 : Irreducible (OMA.S_oeis_a002893.g 295) :=
  irreducible_by_sieve 295 293 277 18 row295 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row296 : List (ℕ × ℕ) :=
  [(0x420cc0210cf0450120ed0b30c70140cf0c808f1050960a60ed0ed0100bd08200709d0fc0b80a50c20a50060570e201f, 0x1e08d0de0f401808f09a09600600f08a0ea0e70580640a30dc0240ad0660330a607e00907701e0bf0d002109d03900f0b9),
   (0xe40b00970df0bf0ad0140070430120c903005108c02d02f0b60e209d0f606e07005b0650060c906803d0b80b80030d6, 0xf504810507002503e0490670320300c409107206907402601a0e80090060800ac0f105c0db08502801f0b2091020022014),
   (0x390ba08b00400a0920280f30ed00f0220b70960ea0f40c20520150b80d10de00b0b90750db05f1000a70ed00f0dc080, 0x4e0170150f304208b0a50be08d06f03a0230770730d50a70280390be09b0d10b107400c0c80c40070d80c70f806b01107c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked296 : Irreducible (OMA.S_oeis_a002893.g 296) :=
  irreducible_by_sieve 296 293 263 33 row296 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row297 : List (ℕ × ℕ) :=
  [(0x1a01e0a00b903e0660bc0bf0350a50b50bf0440540870930780a704705009009107306704306e04f0ab09207108b02401d07700c01402d08d09e01c0950550b501b00d0ce06708b02108b08a00d07503604705409207b00909703009c09a0a50c006601801f01b08e05909e0000250520020bd0030c801b08601506b0620cf, 0xca09700201b0cb04d00008d0d108b06a04b0c50460b00620550c00c800900e0bf08500702e0600af0c407307102903002202809903508f06707a0980610240920c70ae0c409c0c203901106403906e0a706a0cc0230a10bd06b06c02a07f0410cb0a301101402a05a0ba0390660b108a03a0580130910970440350110320890b9),
   (0x320630c202402f0a107b0700c609300002f07802c0c900e00f05503a05b06402b0a404707104d02d0060c204906500a0160ac0c70a50ce09706802f0b107d05608b0b70ae0660640c306408602b02c02f0bc08109e0c203304a0970670c101308106d0ae0b30d108a0be03c01b01305005305e0b00bb01004c04a07508d024, 0x730160190860140b407b05302904c04207b0cc0c10420940700c10670a60b508c01a0bd00d0c30920ae07e0460b401f07b00c00a03705b0a400707c06e07100b08707e0570230d002a02905e01106102606803f0b30c40aa0c30b500a0bd02c0b90240830960620690220680ba07907800701605b00806009407502102f00d07b),
   (0xcf00d06c0b006009103300e04000502705c02c0a807200d0ac03509909207a00905d06909307308603701a0320790b300901907604b04b07e0630480170040930b205f04b05604d0230a60c60600650b705100800c07005205104a05b0050b10a402307404f07804407b03506f04001000f0420c101e0d106b0a80550b2037, 0xbe03e0340ae07004b0c40340bd01602803b00d0720cb0610670490c200701703a0650370750b60cb01e0310240b100006b0b205600100f06b06c0790410c803807900f08604800b01e05205a0540880240b50850a103e0420050860c00ab04802605800f0010b40610a905303e0040ae0840620b709100d03908009408c0780c2),
   (0x9e0c206f03101702e0990a905e03f02507d08704d00e06e0c90ca0b60600b503301d02408e01b0d00c90320ae07203708f06d07008d09103f0370700620a20d20d10890930690880b807004702102c0d20160a90c903e0af0100aa08904200f0af0c802608804003002a0c10140320b206a04500b08a00d06a01406c07907a, 0xce04a09e0180850ae08b06c03d03401b04f08508d0670d20760330450590250b70a602c00a0b109c0a803400708d0160c30a80b007a0720470400bc0660b809403f0b00330260c405a05c0a006b04a0770d20050a00b70a605401f00405104504107602d08001e0ad08904b02806106106609b04a0af0c301e0620190c301f088)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked297 : Irreducible (OMA.S_oeis_a002893.g 297) :=
  irreducible_by_sieve 297 293 211 86 row297 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row299 : List (ℕ × ℕ) :=
  [(0x18007507c18e05e03523c1290cb06d2072081f518320f0ae0c103008f1b02781ee00c13611c0fc1ae2061a909711521710e08c2081fb1931940bd1b200428d2470d21e321b25908d05b1a417c17c0b62ac14813e1e21352840d817b2570401b11382ac00a24f0e008a1cf1a41c413311227d28b09601e25817101004d12802124b11223e0ed09c20822503802506f08727d10c1b200e1701311c01d00e50d109b1a81b916407e10a0ad25e2a520428c22419112a0d72a328b02c04115523923909d10910b00e0d528429d04c0bd16c02601812f0c41f522b09a1a720707910627408a06821d29c15d18c1260041610192082010ca0541aa1fe1510ac0e21360d712a1a30290a71eb0032480cf2711620ac00011c02b10d0f10160012a00230721360a122f0c22200e01ee2911bf08f2502641c807927813c1d204f2180f918b16001002204b08d0e31a708d1720161ff24d1cd0e312d0031a828611203b0b51802081c40b507d0c405e0402740b204018721808a1ec26e0ba19e19420d08105c1cc2b20d200810303c10b1760e724e0f602b04513018606a1440540bb2241a123a04902b19f1012471b50231ec0b010027126917409501b16521d1061d2121, 0xb125f1c60882a724b0f02791ff2871c725c0560740b321b29e20a1450e205308129616f22d14d2aa1c905e1142820ac20913218d06110d20b1270a301c08525c20311e19f0511501b30b403505d18d0162721311be11b0d01ad18e0d828a07b22b2022292422860e50420372771042a61fc01d1ef1f323212215d1db08c09e0a516b2a30710da0ee0450c40540b70c126a2820612530fd0002810550071ee2441480760ee12e1bd1611bb28a2050a71fb1e22ab0d00a82791cd08d1a60340c62690ba2800661bf1f21d00db28407126d16f29301f10f1410a426806d06f0ae0aa07600226a1860c423100d2641d90912991501b30430c70ae1321d008c16f0c72a204708928b1700ec1d819602617c20c0e909f23c21607a23b0572911280e600321516822203c04309505418603020123d1eb0d62b020f16213e1e017e0340760c50451860000300a11a32461762301d32601fa1d722507e2651ca0ce20225101515215e0d91d02351841e61631bb17a1761370ef2350ca2af2922982651c410427900506016522211923e16d0e821e0f01262a51540b90161f61b01701d51350ea00018619c0d004a12224b07d0f90d512c0d822023910c1351891600f020d),
   (0xea14707e24b13314b0ad2450b921b06b2661731ea2230ed28a0861fc1fc2511d11b407b23b0cf02620320c2591fd1120601190c609518029f0e326012b09918823e0aa1861a013325f18600c24b0422a80c521d0d021005704b22a0c70712322860980442821731a20dc2671aa2181c211e27d0450f400a08610521323b1c72041f621b0d81751b806514e24622924719428e1f80291d519326a23009124120c19200718800a21a1e41580ca16623d08e2100921a22280040992b124f09513112816c0b80722820c21e829b12926f2422120bc1700970d006415e1c71ba28315e29e21f29e07424d2392172700e42a51fc1d726602614c28f0c91db0f10c51b326c0281e71f20bc27a18e0400571672191f600827911408109429828900c1fc1400a818c04b2012410d20b812416523008708b0b414014f29d1820501ae12b1f41470950cd1dc0220c82070ab26708d04816419003c11610c17d21903a0fe28611212d20817a22d11e06616a18822d0761452a90e41fb0c305a28402d0c21c30870e30cf1aa2a804c1f815022702c2701e126b19c1812a311f0ed0b60f31a11631dd1cb18c1112301ef28113728320d20909126f2b11c428821f223228144, 0x1ef21a26621104400703415e0f90942ab06727314d0c402728c10e28218517c2980470431fb06313519e2561f22a526003f1bd1b611906a06d1f104923c21b04515027c00f0c126116002215f2150a20781871231812050112a904c0a62aa2af2081030b518912b01e23c0ab04209721715a02a12714f0b01710f105017d14725a01a13b10908913309f0430ac17f18b09d17c12a1ed05f14c1fd2041721042440e403b1581d00f819721529f12c24e19419206301311e0e60ba1c621b00119929b1bc12b0b624628620e1b403b19e0550f50f40db27c2b203c0a91851e204309703619012309e2ab0fa1d61d012c21c1002390fa1861b400a00801613d1940d11370b821c0d11ad22329a27b2311721262431de07b14f24f03f03a1d21a826510007e1ef0721f700b0d902f0c91280d625f04b16c03108606e0ff0150981981b82930460d918823c10826e24a1fc26b09905719a1302401df23526b15709208913520c01d21a23326c0c505f04a13809b22a0c71ae07e0a619c20e19d07b10a02002f20b1872a719a01117e1dd24d1ad1001ad1712211082301da0771350480840f81160c513a11c1331fd1db2b21930a72650c82382310a327d27d297221257),
   (0x23212600b16523510c11d0331941f41b41e711117a0671032981e91f524018a05917122a14e1231be1231520c40e11af05a01115c1fe13a1e60ab04800926706201b1b41d703c21911f21a26408708b13c19e1370dc0551fe0cc0a708b08308d08312b0841af21725216b2371412440bd2571bc1c607d24b1ce07910b2aa09a11a06f0111190b910c07111209c02b10d1781211ef0a80ae1db0531690c123c02927b1680cb08b26e26202f18f1650fb1012642001022ad07e19912d0da05318c1551d823521804306912f1871c90850f41fd14112b1341421c00fe1cb2422641af0c11ec1971060d227519511406208f20421f16100b1402af02e22206a02b19b08d1fb0ba0df1801fb1802841f801605f0e10f40131be0da17c0470ef0aa18a0e00991ec27a23c19400b01021429912f2430f42482882871610bb1531870081962981bc0cd27d1890aa03115428c0be0bf0fd0e31ed1440360c816d2010371080b522d1471e31dc08c22511706301c12b13d0ef12b2571321551c80e82560210e429905d1981551662731c91e707318413403816516614426a2a61bd15c18608b15f10e24b1c321b0132992781f412907525c04b14610a2b209123f2160d5, 0x1ff1ac1c318d2a32a40710a41bd01a21a09b2b10ff0bd2b01391330bf0d028917c1040e814d29d1ec12622b1e819a15b1de1330c516913d10723f21d24d1e72a30021572361f522125f1da0c818523220a0281c50d900926417a0040331d300215616d2311262801b926024b28e22123d0c30a117b2341a61ca0c102c26909625813917e27d29527500e2570f707702d2200070d52631c610720129e1221aa09a16726403c1bb28417003008408003d28f1ac10d03c1b62742b00940d913404501c2640fa1fb0160dd22d16200012217d0b616100b1b12a825614824b2af02d0d513812b1fe22d0762010ec09a06401f1440261e40e814e05c0ae1b42441f70430730962351c40d21290531fa1001b81000062322a625b03418e0e920706c29109c1371d80050380020240a710601605e25d10217d11e18f24f1961ea19917b1e500720d10f0b615329416a1e629708b08b1e60792ab18428003a0fc07f0a309a29e04b16817b1b11c006405203710215313715208a1db0501d124b1511b01d212a0410db1310781a316302010006f03c1922131ec0b80dc0f916c02d02a23f1b216705e2a91e31c80c20900da2362512531e518716a11221f1251fe0ea00629a),
   (0x2282601fa18622f0e71dd0c21fd2432ac0c818212000707803a13112a0320981b623a10226b07314d16d0ca1eb1af13b12800f0ee1712740b322705512519124606c08419716507b0a721b26e06c0571d604117a1241ae0f418d1360101d00761971310ed0fc1dc0361b12730e603528917a1c00a72a10512980e712528e02500c1cd2091072aa21e0a720419c1050e12332922461dc2611e415225e0f70ac0552660220dc02925d0412120112450b003921c0b71e907419507f0f205c2271360792771850fd1a01d30722070702a60751ec21f01d08a0120e22861011bc0bb0a91f80801e41a40361fb07e0ea00d0c110114524518903802e14b2180441070cc0700ab1b223c1fa0eb0de1ba07b2201f52a709f0940ae2021281ab0552ac27509713b1ab11527a26929110e1651c023400909a1ab2870050550df11018a0882230480b521c0260e11da1e928711e1e80d215d0791471012770c304f12127502d0812a222f1eb27605328625420b2661101740381760351c61da2522031040fe10b0eb1552991cf2350d817716c2a71090a91e31a32220e118724f0571232161d10af15e01d1522950560a00e81c115f29e04e0c42ab1961bc13511e223165, 0x2a317122d0030c80bc06d2211a42a62b11900521f926b1521d31db0b80d912f03b13320601d2780341811c711a13e06f23c1a51892650e521b1b524c0fb2832822271092411340f91bb04e1ad0f129b0991ab2ae02b12d2601790c627d1d824f0591ee14d2062131cd12c1c61352b009605528602412a2280940650ec03413723d11008200f0e31b40910481e81c40b02052650480600661c40711cf0e00c122b29818b17111614b11215f0451b61190251c605012c29a29b1d313b13a15218415c06127308f16927b1880b309e0511df1bf28001614d04525421f11724625a2991731ba2581b312606f0cf17c1591f11f52a121b0b809b1ea26d1ad2a61850a314c0b71431e917e00026a1d211409e1061321b100d10501a29b1ac22510521b1e51c416428817122a1ae2a907f1120e22571382202411db07c1f71f810c1a710001b09f0170172692530351b319a05306d29e1780eb03c18019607d1b424f01b0752091fd10312314a28914e09413c0760ef0f62331991462200ee2660e41f415d12f1250c22331be11a0371e424507801824406f19500107204515923717320410616f0a80fc0d11bd18d1ca0210832040a60af2630fa0550c325a167106139),
   (0x2ae0200981db15a0222200bb1900801f42271fc2af17a0e313b1640710120512a80d11722a405d22d01825628f0ee0902a72a30ed01715c1a80eb1c40eb1dd13020106b03b2911da12c05509523b04f1541e228229c1ad0fe11b2512460ca23021b07421700426701f10705a0c81532ac0d122827b1ba0b20a02971bb20611324e0e720b00016616828e0c821800828b0762a82721892070000501f815f19208102c1a202b24d1582ac21e2691211851d701427b1cb1c32ad2010ff0a127d23628328f17001814b05523b2020ac11a06a1211a717717b03709415a12f18d1ff20711c01d2810600601821370e70b32731df1e903a1be0692021671f112a1d605610f1ac10c2b120b0df1dc11f2850fa0901f21bc2b20f61b425715c1e41d304105a0982a02b11ad03f01405526e11403627c2880a32ac11424716825028c1cf29c24d0771c20f70f222f0930062020c91f226826418606d11815a20102e1b719e0d614102807728d00e15003e17f24716219b1c62a010e0790811920032481611b70e42a202f2480fd1ee06621402f08409f1b70951ea2962710ae26423705d01826015e16a0822aa1db12120e01520d1d91b80ce1f10a90bf0c117213a282, 0x1a26307f19d25d01a29f04007809c0880aa06422c0f31002492a30701d51331a725906e0c32190231661831e91c017f0a30b306f0881fd14f01c03917a1401da0ec1aa00009324e1c20aa17d2af0c927821e2701a41361141710b826911d02417f19622109a2af18c2860f81a101422923d13f1d31c02ac0e20652770d511f2a92981952331a122101810c12010f26b1781420b60341df25a2250f30fa2090c00cd09d2452230441621dc14a22425c08e05816015c0360661c702c1d81c30a801b09a29e12215624915d15b1271d41d21a72100a203a0d61680401ef10a1800f00e80a912c09217d29a02920f11423d10914c01516a22813400801601d1ac21d0ee1fb15d0fa25a08e0fb00110c10717424b1bc28b0230981692b11b71320391ca16d1031532371cb0760b50821b40881d623d09002004b0ab2940fc1432120ae1302041c70c70172980ca0040ec29e12b01b13f16a1061b519f0c907102b1772132270e916d2000bc0e50d52081c82671dc20604526729c27a0271e00362ae2b02860cf1362280c91391aa0cc20c0581771b82012af10818e2470d712905800a1f62960892851211b001a0a325713d27b0680c42660fa06a15c07b04727d262),
   (0x2160e208e18f0f809129f2761142a52320c52460711e800207c0841a415b2ae11c2221f602915d23f24a2770bb26325b20f0fb1d50ea27d0e517a0ee12002921c0aa0b208427016f04729e0b019411114129f10e24819c21018f28503f0df1721321fb2041cd0ef10f0ef0e31ea2052b11fe1370a828b27d28c1950c10ce1af1340ed04d2a02091950850ec15826d1800ac01c0b61e01b20be0f51ef00411f05204107917605720319e07a13f00d0ac1151af02d06e1742741c104f1851e320e0b509c0ae07e1f924a0bb22e14f12912e22128819501922427a09a27016e1be1850d30471db0e616917b03d0ea06921c0a718611013f0d51a81a817c22e26801724013823125509a0e029b26e19216802a12418b14c0121dc1a50660192971d411318c22a0a424524e2a41471ec0fe07b19f1f30731f006622a00113414628f22a1461ad02f06b0b807a0f22160f024d22a11619b0202251610aa0d50ac2520620e72ae0aa27d0f921627b14f0a108911d01b15501626d28525b2601910cf04818310d0b510b10021d09608f1e01a81fa05317127b1da1a82450fd12f0ed0de0af2001d42160142080e90fe11f0e81b521022903015a0db02c22419104c077, 0xb11481f30e71840aa2721eb1760341a718b2111721290230b00831071be12718c1ce2b12ac0e923401d27c13e10a25d20110427101b0f414c1672660e01710bb0b00e708a20612405d1c113502621527d24713303414f14110b0d12820471cd05c08b2321be1390481671100f726410f1401671ea1f11ae1df03e0c008d2440a803e1581f608c17d1c212a1220bb18921b1ee23319300a2850db02a2230f51091a51270ff0461431b129c0b509b0be15a23004a0bf2830a51850851641192970632771bc02e07206b00008b20a1840180802410fe23610d18f0e726228222c0c70690871241511f106119b1c211304c0940060e81441b82871d20d911d0882860670aa1db2212261c623e12f09e02d1fe00c21a1ed05728907a25125e13428616115405826a0ff1631da17725f02c2590372270c504127b2210a109323a23126a2021d20791f91fb12e0461270b506a0d016e1412521dd12515221f2162590ca0341ca06317201a1e50701bd10f08521804a09c0df1eb0d32040450c025511c0a02290f101402309f1771d92160882821bb0451e20cf1de12a2121b522c1a71032390c528e0c90822890af1040260dd2261cb0a61401db28214716603722c067)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked299 : Irreducible (OMA.S_oeis_a002893.g 299) :=
  irreducible_by_sieve 299 293 691 299 row299 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def row300 : List (ℕ × ℕ) :=
  [(0x8600009c03201703f0c400f06805900e0cb01602c0cc0130c00140940660610000b302c0b60610a406009b00e0060a30970c30ad0030580840950420c503408100f0b805301407c0c20ae0120450a20b40760030b30a101f09a0860060b80280ac06907d02c08202e01d0ce0000170970140c20b10410cd0810750640c90840a20c1034, 0x2408b06105501a02b05f06a0cf08504505305b0a001302f06203b01208406f0410160010ce0a407d0260300230bb01b07a04604209f0470780920b706a0700360210b306709a05405008901202109300005e0800b205b06f07e0990b40530170930b906e04201e0600390bc0450840a30bd05202001d0ba0c106705906d034009069048078),
   (0x8a01905d0c70b305209803f02e07a05a09908207e05001e0ca03d0030cc01b0240ba06001b0630d204602b06e0990ae07a0810280a700c08307e02502706c0960120c704b05f0850560050180750910b005b0c606d03c08e03409d05002906103004605d04809a0580a408d0510b809b0240b106f07102d01e0460550540590740120d0, 0x950410640820940c709f0820a104803202a0d106806e04e0b709f09005c04c07006508f08b0cd0cc09e04e0cb0c407a0360720290990bd0c50560540750c70a604e0270920600b409d0910630360bc01a0c005d0b20380620840bd08508e07402706b06507103e0520a003406a09f0b30760580af0780770410080a007805402404003f0c7),
   (0xa00590a80c300702603f00905c0250450420bc0c50460a604802506307206801009f02e09c05503700608f09108c09004b0c20c607606d07b0cb02c04d07207c08307f08f09508f0b80830a307a0560990ac04501f0370d00aa06807401d0640900490520490160bb01e07805e0c801000f03b05f0070cf0c801d0330a40c702304d04c, 0x706f06505200b04c0850b30350ad0950520c10a50370060bb03508205a0c20ba04c0190110570980a600d0020a809f0cf05d03100602705202007207207e00d05c01b0ae08107800001809608504d08900a0bf09a0780030570090340b20a50c50c90b40a509008e08501503d0710a903208702800605e0b207b08605209b00f0a10cb046),
   (0x6703803b03b09703803a0630190600a20a906d03c02c0b708a0d10bd00207c04704d00f04a09103405703a00b05e03307001c02504905602107708c0cb0b20380170cd0980be0ba0300aa01f0910a90b80460c60d00130570130b40c10c80c009503c07000300f0cd0700290210a407903202303a07e0940b102208d01204c04f05b0a7, 0xb04a0690a600302705c0b70360d105205c0a30720130a501e05706403d0b90bd06a0b90350550070830a60930cd05806206600f09a0240cf0a206702f02307a0c505605f0be0ab0550a10d208105c05c05c08602300c0a20990c50640240030830080060c207e04b0520700150c100b0a909208c0af04d0be0630a50100310230c503209b),
   (0x9e0d20990890760170840ba03405400e0b109800701d02c0b80980b904909106e05a0b007106405d01909d0bc0250c600b03701005d06106404608d0a907c06903f00e07200600f0ae0200a801608c0b308c00106406802900f0ad0200ce09606c0b10af04f0590a60a401702407e03302204e07b01305d0ae01505f0950820b80c0070, 0x105f0840580c70a90700a700e03404102405a0250220060c80ad0b20af06705b02202a0040aa00008d0c90cf09509b0b609509a0a002101e04f0310b10b208c0b50450b408c08a06c0390760b502d05a09c0700790c30ac0560ac02303f0580450a704c01507a0320130b200c0d005f0960c20bd05609f00500c0ca01d0460710a507b05a),
   (0x8509202b0880550b40410be0b306400905103a00100403d07603907d0230c40cc00002e03a06406e06a06d07d00e06d03804e04f09300209605f03508300108909902c07303701e0aa0130800cf01f06803a00a09a03200405809203e0700720cc04e08804301701407e0100470b006a03e08509304d0030910b504101609c04e03207a, 0x4d0bf0c80b907a0a507304f03103409b04309d0ad00802307b0a50ae0790960b201d0680bd05e03104001d07f07e01700401c06d0c601804801807e0c80880350a107100604e02707c06f01a0ae04401a03108803007807802e06602b02407a0690cd02201a01007c05408e09905003904206b0540bd04a0a40880080640a20980a207f05e),
   (0xa100b0800040900ca0c60ca00405601803709108c01d0a909c0940590250bf0900550200240ab0aa0bf08306701505a0c60730ba05d00a0b50c20580af0950030c500604108805b0120c603902905c0090cc03d03d0970a10390360660b707a0ca0870140a80af00808e04603908f06a00809109007406e0b203b03c0cd0b10bf0a306a, 0xc80aa0150260050690790000c60940720310c50bd0790c00710190700670810b902600903c0240050720c20670060b308509e06b0940070ba0a80c007d02904602e0c40b809808b0cb0ae06406802107805e0ca0ca04b01904a06c04f03301b0740180040b401b0200b804c01a05601305f00d0a10160320bd0b805f0ac0a805f0690b10a5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked300 : Irreducible (OMA.S_oeis_a002893.g 300) :=
  irreducible_by_sieve 300 293 211 89 row300 (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem range_irreducible (n : ℕ) (hlo : 150 < n) (hhi : n ≤ 300) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  interval_cases n
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 151) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 157) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 163) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked164
  · exact checked165
  · exact checked166
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 167) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked168
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 13) (by norm_num) (by decide) (by decide +kernel) 1
  · exact checked170
  · exact checked171
  · exact checked172
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 173) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 179) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked180
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 181) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 191) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked192
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 193) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 97) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 97, (10 : ZMod 97) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked195
  · exact checked196
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 197) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked198
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 199) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked200
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_67 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 101) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 101, (10 : ZMod 101) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked203
  · exact checked204
  · exact checked205
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 103) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 103, (10 : ZMod 103) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked207
  · exact checked208
  · exact checked209
  · exact checked210
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 211) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked212
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_71 0
  · exact checked214
  · exact checked215
  · exact checked216
  · exact checked217
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 109) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 109, (10 : ZMod 109) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_73 0
  · exact checked220
  · exact checked221
  · exact checked222
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 223) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked224
  · exact checked225
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 113) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 113, (10 : ZMod 113) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 227) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked228
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 229) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked230
  · exact checked231
  · exact checked232
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 233) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked234
  · exact checked235
  · exact checked236
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic.cubic_79 0
  · exact checked238
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 239) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked240
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 241) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 11) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 11, (10 : ZMod 11) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 1
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 3) (by norm_num) (by decide) (by decide +kernel) 4
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 251) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked252
  · exact checked253
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 127) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 127, (10 : ZMod 127) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked255
  · exact OMA.R_oeis_a002893_R1.PrimePower.barrucand_irreducible_two_pow 8
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 257) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked258
  · exact checked259
  · exact checked260
  · exact checked261
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 131) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 131, (10 : ZMod 131) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 263) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 269) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked270
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 271) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked272
  · exact checked273
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 137) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 137, (10 : ZMod 137) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked275
  · exact checked276
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 277) (by norm_num) (by decide) (by decide +kernel) 0
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 139) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 139, (10 : ZMod 139) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked279
  · exact checked280
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 281) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked282
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 283) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked284
  · exact checked285
  · exact checked286
  · exact checked287
  · exact checked288
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 17) (by norm_num) (by decide) (by decide +kernel) 1
  · exact checked290
  · exact checked291
  · exact checked292
  · exact OMA.R_oeis_a002893_R1.PrimePower.sun_primePower (p := 293) (by norm_num) (by decide) (by decide +kernel) 0
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift.irreducible_double_prime_power (p := 149) (by norm_num) (by decide)
      (fun ⟨x, h⟩ => (show ∀ x : ZMod 149, (10 : ZMod 149) ≠ x * x from by decide +kernel) x h)
      (by decide +kernel) 0
  · exact checked299
  · exact checked300

end Barrucand300

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi _ _ _
  exact Barrucand300.range_irreducible n hlo hhi
