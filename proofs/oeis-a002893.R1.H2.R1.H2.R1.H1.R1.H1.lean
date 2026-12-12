import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a002893.R1.H2.R1.H2.R1.H1.R1.H1: degrees 101..150 by mod-p Rabin certificates.
-- The certificate checker is copied from proofs/oeis-a002893.R1.H2.R1.H1.lean.

import Mathlib

open Polynomial

namespace SunFinite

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

private def frobeniusBasis (p n : ℕ) (f x : Coeffs) : List Coeffs :=
  let basis := encodeBasis (reductionBasis p n f)
  iterBasis (fun a => multiplyMod p n f basis a x) n [1]

private theorem fast_frobenius_sound {p n : ℕ} [Fact p.Prime] (hpbound : p ≤ 4096)
    (f x a : Coeffs) (hlen : a.length ≤ n) (hsmall : ∀ c ∈ a, c < 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x)) :
    AdjoinRoot.mk (poly p f) (poly p (applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x)))) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ p := by
  rw [applyPackedBasis_sound _ _ _ hsmall, frobeniusBasis,
    iterBasis_sound p f a [1] x _ _ (fun a => multiplyMod_sound (Fact.out : p.Prime).pos hpbound f a x) hlen,
    poly_one, map_one, one_mul, frobenius_transport hx]

private def testAt (p n d : ℕ) (f a : Coeffs) (w : List (ℕ × ℕ × ℕ)) : Bool :=
  if d ∣ n ∧ (n / d).Prime then
    match w.find? (fun entry => entry.1 == d) with
    | none => false
    | some (_, u, v) => checkBezout p f (add p a [0, p - 1]) (u, v)
  else true

private theorem testAt_sound {p n d : ℕ} [Fact p.Prime] {f a : Coeffs} {w : List (ℕ × ℕ × ℕ)}
    (h : testAt p n d f a w = true) (hd : d ∣ n) (hq : (n / d).Prime) :
    IsCoprime (poly p f) (poly p a - X) := by
  rw [testAt, if_pos ⟨hd, hq⟩] at h
  cases hfind : w.find? (fun entry => entry.1 == d) with
  | none => simp [hfind] at h
  | some entry =>
    rcases entry with ⟨j, u, v⟩
    rw [hfind] at h
    simpa [poly_add, poly_negX, sub_eq_add_neg] using bezout_sound h

private def checkOrbit (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (w : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → Coeffs → Bool
  | 0, _, a => trim a == [0, 1]
  | fuel + 1, k, a =>
    let next := applyPackedBasis p a basis
    decide (a.length ≤ n) && testAt p n (k + 1) f next w &&
      checkOrbit p n f basis w fuel (k + 1) next

private theorem checkOrbit_sound {p n k fuel : ℕ} [Fact p.Prime] {f x a : Coeffs}
    {w : List (ℕ × ℕ × ℕ)} (hpbound : p ≤ 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x))
    (ha : AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) = AdjoinRoot.mk (poly p f) (poly p a))
    (hsmall : ∀ c ∈ a, c < 4096)
    (h : checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) w fuel k a = true) :
    AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + fuel))) = AdjoinRoot.mk (poly p f) X ∧
    ∀ d : ℕ, k < d → d ≤ k + fuel → d ∣ n → (n / d).Prime →
      IsCoprime (poly p f) (X ^ (p ^ d) - X) := by
  induction fuel generalizing k a with
  | zero =>
    have e : trim a = [0, 1] := by simpa [checkOrbit] using h
    have he : poly p a = X := by simpa [poly_trim, poly_X] using congrArg (poly p) e
    exact ⟨by simpa [he] using ha, fun _ hlt hle => (not_lt_of_ge hle hlt).elim⟩
  | succ fuel ih =>
    simp only [checkOrbit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlen, htest⟩, hnext⟩ := h
    let r := applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x))
    have hr : AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + 1))) =
        AdjoinRoot.mk (poly p f) (poly p r) := by
      rw [pow_succ, pow_mul, map_pow, ha, ← fast_frobenius_sound hpbound f x a hlen hsmall hx]
    have hsmall' : ∀ c ∈ r, c < 4096 := map_modCoeffs_small (Fact.out : p.Prime).pos hpbound _
    obtain ⟨hfinish, hlater⟩ := ih hr hsmall' hnext
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinish, ?_⟩
    intro d hlt hle hd hp
    by_cases hfirst : d = k + 1
    · subst d
      apply coprime_of_remainder _ (testAt_sound htest hd hp)
      rw [map_sub, map_sub, hr]
    · exact hlater d (by omega) (by omega) hd hp

private def sunCoefficients (n p : ℕ) : Coeffs :=
  (List.range (n + 1)).map fun i =>
    (Nat.fast_choose n (n - i) ^ 2 * Nat.fast_choose (2 * (n - i)) (n - i)) % p

private abbrev Certificate := List (ℕ × ℕ × ℕ)

private def certificate (n p : ℕ) (c : Certificate) : Bool :=
  let f := sunCoefficients n p
  let x := powMod p n f (encodeBasis (reductionBasis p n f)) [0, 1] p
  checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) c n 0 [0, 1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
-- This version checks only the exponents n/q for prime factors q of n.
private theorem irreducible_of_frobenius {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hall : f ∣ X ^ (p ^ n) - X)
    (hcheck : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ n → (n / d).Prime →
      IsCoprime f (X ^ (p ^ d) - X)) : Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  apply (hf.irreducible_iff_degree_lt hf1).2
  intro q hq hqd
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hf.ne_zero (zero_dvd_iff.mp hqd)
  have hqPos : 0 < q.degree := degree_pos_of_not_isUnit_of_dvd_monic hf hnu hqd
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n / 2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgPos := hg.natDegree_pos
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdiv : g.natDegree ∣ n :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (by
      simpa only [Nat.card_zmod] using (hgd.trans hqd).trans hall)
  obtain ⟨c, hc⟩ := hdiv
  have hc' : 1 < c := by
    by_contra! hbad
    have hsmall := Nat.mul_le_mul_left g.natDegree hbad
    omega
  let ell := c.minFac
  have hell : ell.Prime := Nat.minFac_prime (by omega : c ≠ 1)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd c
  let d := g.natDegree * v
  have hnd : n = d * ell := by rw [hc, hv]; simp only [d, ell]; ring
  have hd : 0 < d := by
    by_contra! hzero
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hnd
    omega
  have hdn : d ∣ n := ⟨ell, hnd⟩
  have hprime : (n / d).Prime := by rw [hnd, Nat.mul_div_cancel_left _ hd]; exact hell
  have hFrob : g ∣ (X ^ (p ^ d) - X : (ZMod p)[X]) := by
    have e := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show g.natDegree ∣ d from ⟨v, rfl⟩)
    simpa only [Nat.card_zmod] using e
  exact hg.not_isUnit
    ((hcheck d hd (Nat.le_of_dvd hn hdn) hdn hprime).isUnit_of_dvd' (hgd.trans hqd) hFrob)


private theorem certificate_sound {p n : ℕ} [Fact p.Prime] {c : Certificate}
    (hn : 0 < n) (hpbound : p ≤ 4096) (hm : (poly p (sunCoefficients n p)).Monic)
    (hdeg : (poly p (sunCoefficients n p)).natDegree = n)
    (h : certificate n p c = true) : Irreducible (poly p (sunCoefficients n p)) := by
  let f := sunCoefficients n p
  let basis := encodeBasis (reductionBasis p n f)
  let x := powMod p n f basis [0, 1] p
  have hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x) := by
    simp [x, basis, powMod_sound p n (Fact.out : p.Prime).pos hpbound, poly_X]
  have ⟨hfinish, htests⟩ := checkOrbit_sound (k := 0) (fuel := n) hpbound hx
    (a := [0, 1]) (by simp [poly_X]) (by simp) h
  apply irreducible_of_frobenius hm hdeg hn
  · apply AdjoinRoot.mk_eq_zero.mp
    simp only [Nat.zero_add] at hfinish
    rw [map_sub, hfinish, sub_self]
  · simpa using htests

end SunFinite

namespace SunFinite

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

private theorem irreducible_from_certificate (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hpbound : p ≤ 4096)
    {c : Certificate} (h : certificate n p c = true) : Irreducible (OMA.S_oeis_a002893.g n) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : (poly p (sunCoefficients n p)).Monic := by
    rw [← map_reverse]
    exact (reverse_monic n).map _
  have hd : (poly p (sunCoefficients n p)).natDegree = n := by
    rw [← map_reverse, (reverse_monic n).natDegree_map, reverse_degree]
  refine irreducible_of_reverse n (Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod p)) _ (reverse_monic n) ?_)
  rw [map_reverse]
  exact certificate_sound hn hpbound hm hd h

end SunFinite

namespace SunFinite

private def data102 : Certificate :=
  [(6, 0x7816214006a0b80a015f1300290af0790040001350e10fe0ac06b0ef0cd15902d0b30ab0e70e306c1670af0d904504b00304f0970a301b01d08411313b14b0120ef0051011030ea10c0ec03617500f00510501208b15203c1400880f10d109103b16512f0571080dd0530f70d60d51190a30720721081680da10001c0ca09106713c0ed01f0720fa14115d1111570bf0a206901e14b155, 0x10c0f30600cc0430600bd1001270041051310fa00902c09e0b10e90ea15503914017909e0781591490e202511f1140020cc07d04904302206c14a0160c307e11605900a01104b04f0ac15303a03e14e04a0141011360e30ff08c0810f20fc06d02c0c001d16605502605e09103701905705e12b0e30db1480671040c30120701570d706007e0c508205913211a1530c60ed09508c1070c80f4),
   (34, 0x12f16f13911010c0630570b601c01c07909e1510e10a900415108b0f40ee05d01f0a513a0bc17311f06f02213902907a1740750071780410f900306200306a07717106806a1211581111270dc0fa01a07808f0d51730c20dd0060d904801609f0431501480c00bb1380cc01715a0570be0a013714d02603c02f0d013708d06408f15a08b0550850e21511250c50f2105134163029029092, 0xd804b04109c16b0250ff09306312f0130b109901000313203e10106711a07909b0df0190061780580b71681170fb0540410d81440761081780a012f0a30b70110ff0c906e15505e1041350b80b10a010c04016712113f02f07904014f07217111d01b10705d02203108c0f60140d116313407b0e307c0e306606801213e0e514f02514b0cc0ce0a80730c40490e010007d16e0b0125078099),
   (51, 0x17409902112900814504f0d800d0fd0fb02b0830870100901080a90a905905112d0c80aa0420ec08106a12b03d17817904201010110609a1600410a50d90050760bf02b09f00507807d08d01409d16109101e0550eb01c0180271290e112b1610a70a20930f105107516b05f0150b50b614915a0011101521380b013802d0c70041650c905814a14914407201515209a06b0300120b103d, 0x1490131370e00a90710b106712a0ec17015213d1100ce17713a0c410016313611814c11d1090c70ad1140910d90c70b609511c12c1790bf10d0a515e1211140e50af0dc00111a17a0bb1681461200a80f802b0a311810c0470490ce05a14b0ee0ef16a0ec0070a61480770b41440b702604a12c0b91230b20a404e0c302613f06416f0cd0c202a1550240820a11590c21460c70920d5071137)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked102 : Irreducible (OMA.S_oeis_a002893.g 102) :=
  irreducible_from_certificate 102 379 (by decide) (by norm_num) (by decide)
    (c := data102) (by decide +kernel)

private def data104 : Certificate :=
  [(8, 0x1802500402517100b1110a414d07c14c0b315219b0fe14d0cc0e91a90b010308b1a80971230ad1760b314211216b14118514a18515e1c30c400a18a18500e04606606517b1450d81470bd13f1791b516a0c31640c40dd1220b40e20ac11609e00d19915a04f01914c0c21ae0eb1c20420a90c71590c609319b03116809a10a0eb0941b60301a61241b80d515b00e1100e20e317f16903c11805c, 0xbb0ab16f16405b03614f17512405d0951b00b21bd1111700b414f08a0fd0631480640ff07e1a70ac0210090c302317819b1a70f310c11e0eb1320381800700c70e51270591a615f00b0491b312101311b08f0ff1340c317619a18c03917300d0181610dd05313103615f05119a07a1380cb06204a05616613313a1bf1a608b0c709705406b1520bb1c318815b04e1930f21ac0830530c104306819e),
   (52, 0xff0c401d1c41b41a304a0ec11c0af0900b700817e0181861a41b115813802d10112e0fd07b1190221b004a1a213a01302c12e07406d00b0ab18409f00c0940c10131c60b90841a30c117200b00804915015a04a1c012112016507608404102910302a04d02919413f09f1b409910705203607500609416b15b1741020ec02e0fb08c0ee1bb0bb1600070af0051b70e504d19a0ca06c0ae04309c, 0x13f1a910900e0ed0730690d00be02a10412f0350541230bc0ac11000a0281a700f05e0e71580730c21bf0810d71b11b01b40181211b617103215709e06a1ac17d0c11c40b607006d15d0751600ba0590fd0a413515516112608e10901f1b71b701b1240971c50e50e90aa18a1730630ba00101808f1420500e10921660101a41311ae14b14a1320711950e310c1b20821271180471630500550b0073)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked104 : Irreducible (OMA.S_oeis_a002893.g 104) :=
  irreducible_from_certificate 104 457 (by decide) (by norm_num) (by decide)
    (c := data104) (by decide +kernel)

private def data105 : Certificate :=
  [(15, 0x1591210f40eb12d12e0460031620ce04108d09707e07015213100b07210d0c108500008902110f0fe16209103517108102a04d1420be0ac08d03009a0b502f0720e513913706704d0cd0eb15618106107812415a14f1140e10ae0e315a0cd13801318314004c11b04d0aa0bc09d12b1240230b11170af0490c212004901c0ab18205d0c717f1610ad0e710c0460350170ad06f00d07d05a0b4087149, 0x6413812014d12408115514a0dc0d118414e11913d0e71180d81260dc01010413411c18808112918501b0121001180cf15f05116b18516605a0b902f05f0371270ae0790060681490011660de14d15f0be01612b14c1560f307912a03815006905d14502105b13c0ae07f01f0a609a13013e17d0290a20cb0c715806a0030e312d0d508010912a1330320e817d0a116a17e1460c71080780361570d80cc),
   (21, 0x15b0381560831070141640a802208017810c10e15715c16a08609c11c11d0200b90b018905906808505408c13a0c10ef01315f0eb09510710f01210017f0a612405815b15016e07d0340ba03709306217f00917e16c09b08500e08e04418601410107f12f0650ba0b60181331081301140cd0771060480db01d16515809812300e14611118602f07708207b09b1240550680780e210913906c09b16a, 0x1460e10c015410313510b16216c0b112401e0a900e16a0c814214c1630c308c09d09d0780ca02f0400ce06a0b50091740980730d40ad18913c0cd08f0f817504801604911a1250a909310b0820bd06a0f012d0130090df0f918917500000914b11312115903710c03317500104414004201e0610ff00e03c0bf00106512a06b17a04a10211604602b0171530ac0860e70960bd1331560760061790ed0e1),
   (35, 0x1190b40fd0ed12914e03916408c05b13c00c0c100712a0b312017209a18a1480c409a0ad1131290350730e017a13f0550e30ea0040be0e00690ca00e0180ea1650aa0bc1590630761510cd0360be0710b21360c51481571410721241370ac04e0e104601311405302700f0561610100240ed08813c07016414f1630ba0471281010f511710c0ae1790f50f81310bd03e01117d03610c0bc0890e1018, 0xef02606b01e11f1091460f915b0641750510cc16c0ef0410781400d511615703f0820600ee0c90731280b80aa08a1290b80881540d112a0ec08008614e0af05906e0301090c41071000ab0a118b14c15105004f0a706914604910b0260cd0340d609b0b80550ff0351030bd11812f0ac04f1530240cf0e20d00cb01a00d13f01618c1830d21710370da01c09d00a12202700c03018209c0c9053014055)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked105 : Irreducible (OMA.S_oeis_a002893.g 105) :=
  irreducible_from_certificate 105 397 (by decide) (by norm_num) (by decide)
    (c := data105) (by decide +kernel)

private def data106 : Certificate :=
  [(2, 0x20f6bb7343641c51777e35153fd02927667120c64e1b95f505b1142604904f73cc07a4be04a6fe89257b7820808585a301081100b79f80f6617d70695174ce5ed8862383fa15b2c07463376562ed3c378a5741ed3f40e211c0ce66e19e26b7f005a2d54250fc29d1cd2b942741c5c03b834c6b710549b59f36211812d3354e05353f602082c51e05b4365d963b5fb38937318881409155c759413883073, 0x44f32802222a5a67d37140521cc6d67095f14a135b15567570f7e02ac8b65ca74a42659a30566769541a0a466e3604bc41d71d87d85c67a66926d7cb7067224593326b77742b330901f1c77d50eb6c322226b5052948240895a38ac07e23310f02c7c639e0bb1856465c645656061e33933f0c246386e1d262d5c66074693a578c6f33bb3d57a114b09481d4620905675905774f40932ae5d61d82df7628a5),
   (53, 0x40f6e662f55f68589e08f52139803c5551bf5cf3d434773e39862472c53d4955ff7402e13ac1296c83397433514f74fd3ed5293ce0a91030c126907f7974cb2370855ec25801159b49907d10908b4763c04520e205529559b89d66208702760d70c88768d3550680873053ef8433b422913c0bb3665a707f38685e83619b71724e0d21384de7f281a13323565d37f5e90d06472f97bb3f722e6646370b8, 0x7680b210d55900a67d85f5a13125d53190b17752167502886ee53737401833c5b77781a46d477a82434a85e25a88b36f89205b69406845e32754e7e464d15667972d16a84118480c0ce6885280804a130365046012e25473939d4435b17b14873d771d81b15247a6b52f324f1cf30a2f44356107d48467027b66048237c40290b51dc12d73c8422166e07875787e74218591250bd7b94694af7ff161247553)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked106 : Irreducible (OMA.S_oeis_a002893.g 106) :=
  irreducible_from_certificate 106 2237 (by decide) (by norm_num) (by decide)
    (c := data106) (by decide +kernel)

private def data108 : Certificate :=
  [(36, 0x4e07200807608f01501a0410410000680ca06203105c0ba0790550680d60890e80b00530b908a0a404503906d0bc0370d40d800c05e0270bd07602c0000d107c0700c90b60470a30080480830200970880d106c0ce00005c0a004604e0bc08509704506109a0cf06208701a0950630720dc0630cc0670530cf01002a0cf06903f0e406b01e03100708203600c04f0c30770e60c70b501e08c0570d205a01d03e, 0xd10240420ca0470730e70640e10b20490620d706a0a700405c00504202c02c03902001e06108f0dc0970580830600e00300e80e503b01c0860820690460460380390150780450890a10790e10aa09309705f0860b30a809b0090600b308c0db0110a204103503706e04605f0210db01e06f0df0a40d700503a0dc01d02703801002a04305301108b09705c06f0b608c00502808802f0c90300270e807c014030054),
   (54, 0x2c08003c09a0e70c10bb0a00da01d0260a806c0260310cf0360a80dd00f01801f0a70570540060cd0c903809e01407d0600480d80a404d0ba05f08f0df0630b90ce07d0140d508c08803a0e80c70c60930a60a00d700102c0300cb0160060a10df08303c09e0a40330d506a08b0ca0a90910c30af02d0b90260db01a07802d0420700b60ca0010ca01705508c0a903d08404c0b007b0630d705c0510880df016, 0x7d0820d809d0bf04f04f0b90d206e06d0010d00aa07509506f05501405f0250b204105305d0580c005b05a08b03905e04403003704706f07602b0b003f06407c04e0450b906b0580ae0e600d03e0540c90860660ca0250dc0790000400990d40c10920b10e608901c08c08e00b06e0e008c0570110a50050900990b40bc0940d80a509f06c0e006004b01b0710990a00740810980e502601203c03008d09a09900c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked108 : Irreducible (OMA.S_oeis_a002893.g 108) :=
  irreducible_from_certificate 108 233 (by decide) (by norm_num) (by decide)
    (c := data108) (by decide +kernel)

private def data110 : Certificate :=
  [(10, 0x6e28738c465806899a28a7c879e7638e21aa0871e38904756735ea01652b0724161324bc3f90b60463dd3be87996c3d66d209531c67b1223a10675333ed00e11901547f07a6520bf5d80ed2037371533c285e99197a84d6134ae9d72fd63290605a7ab4aa7ae12143e31c6064d382435e01f1df85d31561743d86672d69e1d760d2299c98656b627723951f6d87a631e76206c7b65ed3a602e93e52743e63a2329627d5, 0x49d13224849f60f6d757c47922b9971c94a05ec7d51074b74c67ca32231d3180eb8e478d6ee23f54c6f98f454655b89f79224d06c9346016a39768651a09566d88d271d4f35388a532108869278573755d88808d78739a1f271037144b7e20a02f327c05756c4652610804f99032926ab1cf9931183e726d25a8150512fd3f059d6098fc02371926d91a38804257d92d8135ec9390462be25d65c2ba0bf56e8312977f28ae),
   (22, 0x72b97054f4ca4d33787b12853f84d491415e3a097e9d15408695e85863bb7c418d65c02f17244404d17429c0a819d4a888335398c6ff5011d20542222b49b73d779b77047554b4e86dd0e59801a68271789be6a69462b13e13601714ab2583430a53188e46619dc66d16869e1598b47011ef3b85677b00941774bf23a29a33e8e326f90367e0d139b5367543e337a57e2039b547548009632b61b3cf77c79e6958b4293, 0x59a5c96c80e28de1004ec5797e01bf1c57968e392470e5ba2d23fd08585633098526a6f66e18669c14e57ca5e880a86d36d77052889821066c0880d305357d68a46095f81756c28b06b88d87d9e074f0bc2a32917c956171e89a46899a0af0a38bd8292c21b46596df8e20e25650f122a20f1085b30ad1595ad2126893235fa8cc52119d11e7a78ed5f132d7d995213e7645257986ae1341e257e1037a08904807048f389c),
   (55, 0x11267c4875ea91684f25a3723616005857675e64a88bf5851d754e2f532c37042877019d1767673a088a2747278c48356c52a908595f1ab70293e5f11b35438e824793988875f3201d55585e282c5021c02b08804c268063771d5679192a34c056e83996819e46654b5dc96a13348b03d3947985a86d774e6668ff78c14d4632067b69013e31b19b872d3bb7a505b17c6d26ce6dd8631bf85152449f3b43343bf7fb19a, 0x1480527c973d8ac26e6ae61137d8ae95e75131b74f8ce6160db0a967e5fe37116b7158c67d989120436c29f7346f46bf7bf2b88e072b29319454446248e0343e12c51d26412bc84856784b69a1c035594667b0904f714a2d22fa4dd2473f587024d80466053f61e0712ad4492425063d60266cd31f64498d4861df53162b0412e96a15eb57857f7241dc19f12b9ba5c59d786c07e30751a8e81697372d50ad55e9470da1d3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked110 : Irreducible (OMA.S_oeis_a002893.g 110) :=
  irreducible_from_certificate 110 2531 (by decide) (by norm_num) (by decide)
    (c := data110) (by decide +kernel)

private def data112 : Certificate :=
  [(16, 0x2891052571671580b723218514a1b708a21e03426b21327c1ea0111da0f10120d117717a16127811f0dc1971381a41940311ad0011f518221e28d14d0d925004303604a1a90710a81db25a05019513e05017725c0e01ee02817d17d20a1750b10dd11c07b01912823603b2322381e41760f01d11df1f70f005f17c2060ff13b13000a1350f318605516d25928123c23908305a08319427b2460bc0ca0692481a71c0129186185, 0xa91ff11d08f17203f22d0d024e1401cc1d60d018d00c0830390381450ee1f427518411f11b08b16408625a0871b404900402a0970e31dd1502910f40570ac1672671b51ad0df2530ff0ae2291ec27705b28905b0f506b1a122e1fc10a08e2841e80ac16e10b03f01b0871231df26d0ac1441b117909311c0e511803e04715917922b1e222601f1ca1f709214e1910601d820b25518707e23e24f1a212c16c2200960032330bf07e),
   (56, 0x26e2381841081d60d41a91b91651d30101d904704524c1e91d301f0fe0e51fd20211821420418204317413022e2761b20f71050081c91f125d1a00170e11680fe22f2251c60a51f026c1e01a91c909024413c02c0aa0cc11d2061902131812592342200c81e923a1c711b25e0b616210e0af06e20f0231002831ce0e201c12e1260f91520d41111781e321805427b1c704222207317127f2381592530600581421e503502d110, 0x981bc10125e17a02c2102421e72621ac06a0f90510cd21415d0930130c41e80b40cd0592141a31e911c0b01281b403c11e23002f1c50bb0e407a0f927f2030212061a623d11c18e0de07201422b11d2332271391a127b0ce1a409913224f16f26b0321fd1fa0a40ca23b2921671d921426702c0fa0ab0041fb0ae24204814211112707820e12f13d1381d62180e301819e1081f20340850c600a07d0d128a1be2050d514a25d250)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked112 : Irreducible (OMA.S_oeis_a002893.g 112) :=
  irreducible_from_certificate 112 659 (by decide) (by norm_num) (by decide)
    (c := data112) (by decide +kernel)

private def data114 : Certificate :=
  [(6, 0xa3cb02ac60da4b80bcac9bf184f6d89385418a7de9b96b893fc1290c1895da70e44bdd021a97993b5c6d8077bdbda5caa4da745d52bc829d2a6563b6a04726c37ce93ae23b90c6fc7a0c44121b58c165384886ed74b4f9180a67951b3ec5fcbb86728b3ffa1095e20eb97df24e5a5bd04240bfa3f1749b2a376c035c45bf1d4b47169bb9a31803bfd4598b833217390b0f613cd5f0a33a40b5dd7a14d1d5f632ca8b420b36a8eccd0ad, 0x144aa15ad93b6c07728648a79f24ce0c8be46b43cf2820ca51b0c89a367b00c13200a1f538653537256a27ea763cbd066db606b460571637ea01a82d2769ec94a53b2024674887fca693a249cc7d1d8dd91bc8c2a69887d6745c7d14fdd5c78a1dc20550ca6e9803c936722a790cea3bab7c0added41416755c71fb5e5a8dfa18f64add34132c8c5cbfbc205ecdeb76850220c5522201912b71045969b9135aef7315a326d1229db1d1709),
   (38, 0xac2d85709d2e1ce35a7147a854982bd82a4f84cc68128bebad7ab48efcd774406654a2d4791debbaeb73c81a396f9813c1d8c74664da901a02d6b981cdf6d5a0036708e7de9c4c70a5db3104c8a0896c4b8e8199c2224145556d67d83443f93c4e114a4c59598be0375dc8123f4588857aa0cf02c21ad0cc5086fdd0554d9d03d42ce5a6d2b7f470b88099fab865b35351250179a1fd8d5a7a58bdc53bb718338909b6c7fb708cd90c6, 0xab46d855203cbcf032bca9991d28174cbad396360932e5a7ae592342c65e1d4648b41d4e7e61ddc080dad6e257c992b1d7e2e17206a40549df5db4afc1fcf064686586e02766c1b60c7877690d6dca30bf0cb82d459cdb3671f66dd542ac27c877b383a21b1506882608e08595821c6ab6c29fc99c6c4758302add4fa02b1c10ad0ef17d610190766ac392010d1ab0b15944f94f94497b6d13b6a50b81d8c6d79021c0f2c3920aea7f2954),
   (57, 0xa4ca4f422a71c2346270032b1cf6d84081b090c378287636b0ecf256fc22d72c749a22ca2abb635d0b116bd2f08849cb4c87d10f897921fab3ab76a3cf4013b75dcbc25d28933dbb702550a19b9e079a404a7a5f5b2a8f606cdd48e49891c7f728ea876553914cc2f3d19ceecd9409c984a792d26b92d72f79f50baff5fd1f71e1184ae07cb85463666121f94328525aca5c244a58aa24357875e10b488df1091adf1ee50c89d2bbb93, 0x1de85f3f3c161689b31065f19b21daa39094bfc13dd3730e99f2ac33939e5827889ad7c85bba1a6e47581f3436dc47b92f0532448d491260c88762ed80c8a5afbd2844f1ae8c132455cc5e42512fd7f2345294b388d7f22ec969081a198c5202b40c56c32c0e6a4b7b7d76797cb8b6a08746df57e889ccc8b21aed1d93295b47ee578d95db1028cd062f3ab4b3a05ca55070176335e5b184776ed6fd4be5edb1cde368748a536caac2da38)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked114 : Irreducible (OMA.S_oeis_a002893.g 114) :=
  irreducible_from_certificate 114 3581 (by decide) (by norm_num) (by decide)
    (c := data114) (by decide +kernel)

private def data115 : Certificate :=
  [(5, 0xb00001130221300de1180be03103009f0e113518a09910d14118c0f505506c1841470da15701e06c02414d0fb11b1610e00a50970ea0c30e00a505b04402a1430fc0720450b204404718c0bb1210ee0d317c06d0e51451510300c606603e11216900905216210e0d00d80e207c16a0a00750dd05a03906806b1400df03708415d0960391590ec16c0691310dd0220a817b05f0f717e1490400d90a40ef11e0ba11f13f0f60ec05b0de148, 0x13707b11502f06301d0491691341240ad03b0110f515516a12218304301809003100a0c30020f505e0150600b015c0480570cc06304f0821100d10451200891830ee09e08710e13610504c1460b00260730e603608f0130bb15415608506311e13f0b307d0621830c70cf1341060be17008f0cb0b604a06707a09d0661350550390c011a10c1300070380c911b0e40960be1160850780d416517904308504703814f0f812704d17403516b0c0),
   (23, 0x3a11905814e0ff0330c20200090621780281550e50c701c0e017115416005715c0e40af0fb0a203f17318602d05a17111d1060ea0480b40cc05e16d15200f00217012207707f0c50a00880d81421710af0410580360bb06b0cc0d117d0ce13b16b00418a06f0de04418317406906d17a0530e007e17113b13a0f41431370be16915717514a05306e0180f00cb04005415011a0ef00f09707608b0a615005913c0ea0db00402913d12506c, 0x461261790d109e13e11c14b04d0b30ae16406615c0621620ce12213610113c17915614012a1480de0ef0d306114b02304b0e91130e21050d01710310930a80f509f00110e02807000a0e002d0e818c13307a01a0c700a13a02808712f10315014403808504a00318908d0e20db02c0ea0a31830a10270ff01f11405206409f0961310180251801280860e80ba17113b06306d1360330370960120d70830f006e09b0681070c80eb0cb16411f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked115 : Irreducible (OMA.S_oeis_a002893.g 115) :=
  irreducible_from_certificate 115 397 (by decide) (by norm_num) (by decide)
    (c := data115) (by decide +kernel)

private def data116 : Certificate :=
  [(4, 0x9b0ed0d16643b326660e2fd2b208a55814654622d6db6385b32e526212405342b50d58f4b51035a060e4d51f20841166a24475a227325e1e40892981990316801bd1c341329f1b50b352a0dc5af0d85296d51686de3055a028a3e034a06306a10d3a20440045b25c450468557d3683016486aa3c41662100526e161d6bb4500aa51f5122b80ee0e16116810313fd46c37517047b5b860b4be6ae5d619325a2512eb28e1143021375fa38641c, 0x3fe2e83145184e00442aa6526d255f05d4ae2bc0d20391e62155bb11844012308726617c0900036146cd0226763066d100757027e0822285a70d929f0b004e21b3436462531845c31c428c54512521938e4a35b053b15a3506a944863b20210c5152483cd3c959a0eb4862106663400ff1d404e35c5f23c62c22091ea0370e638a0b92ab2b540425349627c5d063264348a56731c58b32b43725e45b45b5091181490a74770ae1240080df2674b1),
   (58, 0x50263224b2706b83cb0861831806086f63491276c95783445df5de64d0525401e63f85986c64185913983155b807f31e4ef45511a3791f031210f1dc0652b40bd18a0102254ff1df6ec6273430d841c50960f1ae09a24758010a02235f0a66e86ad10131e12918c6ef1bc5923562a00e52653861191f32d022a26e2551ca3a61fd29569c2f83a82e30370810970630fc60315f6e70d40443c357745d5085d960b3383e355653027d46c15851c, 0x5c83995443b401458127943221e2d33d35960d85426ba40758a0f341a1c157c1f53e365e48a2460036b42641b43723b46495fc1145160692ca03344e1033433f856e2e41120f26233071152b23783cd0211b059523f54f2c806806363229b15108b1105c55756840324033da47f5ca13a62612837830014665a24d54439b25e56d04738a46525f1704e81126551a403044c64c6005f25d63ca3786716542fd5fc53413c24731f21b38d65e024144)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked116 : Irreducible (OMA.S_oeis_a002893.g 116) :=
  irreducible_from_certificate 116 1789 (by decide) (by norm_num) (by decide)
    (c := data116) (by decide +kernel)

private def data117 : Certificate :=
  [(9, 0x27e13f12f0010b927510f07919400d2442781d02161a20001981522f81c60f215413600220301f10708502802f2032c82812b01ea07d2f42ab20b1432912c503c13f3031fa0c52ac0ab2bd1ae0741520d40402b50fb1e901301e2411361702df27515d2e92671a01e80f51ff1d110e1861e508415c1ce0201fd2c611c02715d24316e1462051d81b801f2171bc0962ee0070c71fd2020160941040d72791bd1202fb2ed0370c908f10006004d189, 0x18d2082561e01eb0e90e31d61f70482e100212a1431a429b18901503f1310052580af0a015a1411251c31da0e61bb05b18b1e82ca1ab2cf28804c2d313a18c21927e22e29814701a2fb07a08b19d00121b2772822550d21b20451d60eb0a404f0980d00000e123a04d25900818d0c30c62521660ea1aa2d40121ab2190202a611920028e14c06902f0432101e712209f1c30362c30ee23c0081400670272e725a25e19a29716112a2f40c2090210082),
   (39, 0x2b80312610e51d62a12172db24f2f817106a06711b29617b1322ab02f1d92b427001e0bd1af1de1f80b31d419d0cc0ca2a127526a2f20e500e0910d72300d81b70f00df02a00201518e0be04f1f410d22200317708629112d20c07c13719e1e32d21f203a2d005e10f2202d61ac0470240552111ce19c0550a32b31f407f03e0951c804219429a02829413000d0ed1020040551e80f81b02b50dc0281a02a12120a21fd21f1bf0331fd29008226e, 0x8706602402a20e20d0871341d60190c60f613510907a2bc27d16e28a02d2b61ce12f2980fd2d70dd25505b2f105c23d1090a41c629120e0c407b2c60352fb22e1b92ba1d219f05115518413f0f82fa25f16b23b14c0fc2221ab0ce0312ff0001142c60fb0981200052df15f26f0c50192711e911d1ec1902112562031090a72081ba2a11980902302712e01d12b618129f16d12a10d09b0db1db0501bf1eb04317803f0e71a122c00d27c2e51ab102)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked117 : Irreducible (OMA.S_oeis_a002893.g 117) :=
  irreducible_from_certificate 117 773 (by decide) (by norm_num) (by decide)
    (c := data117) (by decide +kernel)

private def data118 : Certificate :=
  [(2, 0x3b93392e60d124528301c0643952780af3742ab31703b0f03b80740af00f3fc11225827d3020480cf03f4261b728932435540f00300807c34f3572901c20821211103454531364510ae2ec14d2811f238330a1551be1a811321236b41d3b21d40320c01032b82ee1d836f2a82500910d33fd29e1a229906d0093cb04728738a3143342470a63cc2c12953021542b81e62ba3d30112b03e320700f20d10e4282fd3811500ca3c12a903f2821440a30e2, 0x2e222a4240f02540fe2b63bd4363aa05043022f1b70f437b03001711117911a29c1bb30c2c127605d3433173a815b0332d104f13418d21026043e2640002610253983703053251c03a81130881591b935905d41d03c4222fc2e23914161b010b19c3fd17a3c41fc06e1e403740417b2bf01e05031708d3b402329a27c0960e62070673220f312e1611424074434014401123e328307e38f2f437e38a1880633c12360d23b637a0f14423e22391bc18d127),
   (59, 0x1201721ad35b4531473591ab13b0343003863932aa27843e4192972ef1843704530743173ac36713100024204e43101624b13e1dc3752dd44e2b01763004332d20c742644a42d08b2de0310f940731624711818107f2060d510e2f00e32d30d61fb0cf3222d70dc3460393a737728e16325411903802c3992910c80390752cd3662744303800b124415a4310b027114a2e33043e236b18a2070462b71bf1ef0532f62901012a434826b0c106041b30c, 0x3b41b73a54410a22ae1d80ec06a0361f31c318a02d2f02233910fc29002b2e82553e534e21e16c3413e62e02dd3762433bd4302942161070f637d16924338f22f1850a32a237807e24918015e33c00820228b16d2722bf05736631f26442b4233ec0530442ff0481e405a0393100a503c32f2d315028e4433df1cf4300e91fa2ad09119301834430302409937b1be3ab42b2d73c30c005e0473993e91a807c1620511a036405f1f91bd22d3ca3034092bb)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked118 : Irreducible (OMA.S_oeis_a002893.g 118) :=
  irreducible_from_certificate 118 1117 (by decide) (by norm_num) (by decide)
    (c := data118) (by decide +kernel)

private def data119 : Certificate :=
  [(7, 0xca02d08207110506f00e08e0d90310700160b307905e12210c0b308a0940a001610a10e0230120870bb01e12d1240dc11407b10f0150e81030d201007e0cd12001a0ea1070b50550880ba0c008900004300706a00003311501111b0f90b00f603111212b0fc1000bd01a0cf06707d0031230b91250df03301003d0ff0e10fd1010a200510f1110a31270181280a20931310b910e12f0280610f509b0220e009a09607001e02200809105606b09705b114, 0x8509509406e0310000690d30e90690da1010ee06f0cb01910e07c0660560cd0320f40d306009a0160e20910b302902f0a00720e307e0640cf0fa02607002a0180bf02b10c1290ca08710312c1030dc01b01c00c0e311800210506102a0ec09211f02511207c0e30e30c00c007d0390a30060aa0f90e40320f20e20cb04510c07500900010f0830890be11b0f011e08f0d904804605800d12b03d1090cd0bf01008f02d08f0f11090ea07212308e00a0810f6),
   (17, 0x6804802211709d0a30a300911f0770930db0cb0a20d00630ff11f0aa0db0340c704402b0eb0aa07102101f0480e910f1080af0d70a207203f11c0250d710508e0150770d71170650c502210b0ea0f007c0f711a0490e00000e602d11f0520c80a90c10de05a00f0020a907f0800b502b0e20800731200300a000e0e40fe03f12904300d05c0890f60cd1320080d90ac11b0d608104a00c0fb0b90050801200d103612d05408e03b0500f30a70160750c6, 0xba0b51000100f701e0d70be10a05d1170a60fa06105e04e03d07710a12b11710d08a0000ad11107210604f0af12a06e0d90dc0cf09101f0bd0760260c90440790780cd1240540500e10d00be0cb1300410e407c08d00801506c0a60370250530a507b1180e90370650d30f606e0d80eb08f0bb0aa04103b08105701a10f0580e90a20de11e0a70fc00d09808b0e90cb05d0361140820330a81160710590220970a20790d210b0f40b70ad0730bb0c403b0b1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked119 : Irreducible (OMA.S_oeis_a002893.g 119) :=
  irreducible_from_certificate 119 307 (by decide) (by norm_num) (by decide)
    (c := data119) (by decide +kernel)

private def data120 : Certificate :=
  [(24, 0x2012a0bc00f0aa04510d0630cf0a60220c30d80dc0080fc1000630520dd08702e04809013006008f0e803c0e807a0dd0b10fa01d07b09204c1190c90220db1070c60820220b712d12301108a0bd1030800c006309807e11a04110e0b103d0da11f01d0210bc0b80e91040150aa03e05304709e02405b0880930780c10430d300e0770da11e0c20e50dc0b600d11108a11a08c0be0b004e12b0400c90ef11c01611202a02607c0820d410404110b0ae09c0c4, 0x1270d006e12f07201d11601506b07a09e0970ff12b0b50650050690050d609c11411806d1120230e40fe0570a005a12d0aa0c20d105d04503403403a0630770f111a0d708b06e0da07c01401112b00e06b0d40fc0980ee0d90d30290331190130df0ef0590bb0f605f1181180ba0ae0ad08002202203c0e50980231020d20fa12e12f09300b0d000d0a80c608b0cc0c70ea13010608c09e0490880020400a20d604902611411906e03608609113013109b0da000),
   (40, 0xd0450a90df0460f10a207d08a0ec00409a07412502e0fa0f110e0aa0580070a503c09905e0070240d506c0bb00107d08e0291030671230220e802606e0a906410809f06607c0ca0c50c204107101e1130a804f08d01c05201f11502e0c60e207c07906205e1140a305a0940fd0c302909d0e70c10980f20f112402a10c0db0330370630a80be1081040cd1300f90cc0230af0130de0a703908b0e01220d400210e0f600401c0ef03101604404a03d0f4115, 0xcd0790fa0f010d11813206e01a08205c00106211e05806f11e05909b0d70f40420ac0a706c01a03112107a0ae0210fb05f03200a0e50a60820250ca0d004001610406401c04b0941300451210b90550bd12100502c10f0970d20bb1230960f51000c40da08e0d20a00e20000f40280c50e702f0c202107404e01d07e0ef0d50820be05d05b09d07d0f607f06c01505a0f60170910ae07400f0e40c70220570d80380f911b0250180200a403c132003062103019),
   (60, 0x470510a50d90af0ec09610a0cb10705d0040690d11200b302801d10807604f00d0390df12504a0b409c06c0c11280af0b10381311130990d009f07700e0b30d406b09e0f40e009e05a0f610611009601403d12c03005d02c0850e901e0c309b0c512001901902d09f00d03604209c0690770bf0d00c11110420730a306c0b10a202004801905601b0fa0d90e201e01801f0b209c0bd0870e206612a0090000cb0550340850600d706e11812710c04605902a, 0x2f1060961020b809208700605c0be0181040260981060be0620b41270840fb0aa08f03e05112c0f30a003208b0f70da0a901a03b03111f0ee0b50330f50370f50a11140cb00006f0010940a51160fd0b105706305b0fc08900f08101f0fa0cd10a0550020e500f05f0b005309e0180930d103b00808e0d61200db0a10f009e0980330b702f04b1150590760f90421190de00c05703a0730df02e0c508211309b03e0d904d06c0d112f10302f0ba00a0cf0c40ec)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked120 : Irreducible (OMA.S_oeis_a002893.g 120) :=
  irreducible_from_certificate 120 307 (by decide) (by norm_num) (by decide)
    (c := data120) (by decide +kernel)

private def data124 : Certificate :=
  [(4, 0xe1c912f1710bb03903a1bc0ff2081a71b80af1fa1df0be23b0da15c0d401a03405d1e01f91bd1ee0f60870a80d215a10b12c05c1f70cb0201120d323b2291d304f20a23501f06d1d81d61bd19220520a0eb22e1450af05b04719d13f08a0ae20019a0ad10606b23811c1900e701b05c15a0362281771c400a16a1cc1d31081771ca11016005b2130f911718719522e09a0070511a01520e510e15810f0360b00a712a23007f05b0a623208d02e0f31950b000921102d01d, 0x1b90431f510013f0581a716e12723503a06e0371261f417d0bb0c40781c521a1891880fd0a500d0541a715f0a11d20871e920f0682380ee1221df0920ea18519d1530ce0be0040f019115b1f205c01e00922302120b08f1ee1551940551a321f1b607801a11910e1780a203d1b022c0770010041352310e319a0c911f1320cd1640c703e08e20716d0ab21b02418e13c11108616619813222d03400303f0aa1b420b1fa0e61da1fb17523218d0511a61450a404c0c00f1025120),
   (62, 0x7803a09404908f10512714607b2191240cb15d0f605816f1bb20c1320e508f1201030900891cb21321907c11306b0990231931731520741eb11e01817318001b1311670c501a00a02402408c0c512312d0b403a04a1821011e504f0261731530e61150cf20d15b0fe0940d915a0aa1c509e0bf0d003f1501a02371d707b0b118f04d0ec23c04a20b12004a1631c41f61210ef14820818008c03120e1430f911f0a801a14d09b03c1942170012241731f812f1fc22b205134, 0xf00b012d11d1020930c721c09c04b1a510b0f117a00e1b20170b91eb2311801700830ea00b14e21c20103504b11c1c51db1721181f203a02c1c915e1b80f80e41e823c0e809a2321661421a306b19c1060840ab0fb0fe06f19a2131e406a23212303d17219917604d07b07c0c419219800303d2330540011d10e40b20e008003f0580421760b718b16300a14f1f50d91060551e10c71b611d0e91aa0fc03106e1990500f003e06c1301a913b17c06d2351c605f09f02001c18e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked124 : Irreducible (OMA.S_oeis_a002893.g 124) :=
  irreducible_from_certificate 124 577 (by decide) (by norm_num) (by decide)
    (c := data124) (by decide +kernel)

private def data126 : Certificate :=
  [(18, 0x1ab09001f1490e20100ef0130420830440a919902300001011d1bf1640211d71ca11906716c1630f909d10410b0b71081d71db0841901f20b310f05410105006016c0d212605a0531a610a0760f70280ab14001a1cd13c09b1d71870f500a12f0c11cd1191140e919c19f06e0c517810805c1cc11b1e90711de0900351ba1000c30a10f20a507b1100e40861b613106c17d0d205308d1010b616318408b04d1a31590280211a216f02c01216e1591ec1c20130331c00f700910c08a, 0x1640941ce0f91a80d906f1380f20ef1120d71b211f1440c406f0df16300405b1761f50281500f91b20f000e1800551f113d02917c00d0d111f0771550e604805217c0781300ac1ce13d11104d08c1931431f407c17f05312a16503e08017f0780fa0330131ca0a90501e418a0421c20521f61dc1d21631900e119d0d902e0e611014a0ab0391d91d50471c419a12d01313910e0ce04510518f0cb1b613609d0351bc0050240510110ba00c06018c0920761ee1d80511be1250990f5111),
   (42, 0x361f61a40b50400b80051431ac0dc0d60f516104a1980a818c0871f41340560a01390ea00016911418f0c505512b17f0650f00031c806417b1771c00321890af07a04515003108a1b804e0e109516414d06a1950230e30be0cd0910810840740700b91490af0bc00419e0ab1560a11981a60ec13d0cf0be0ae0910631571351720aa13c12e19407b1b80000fd16115419b0b91a00d11ab0bb0040dc0211211f11e415c10f1ef0771d30bf0a91c40e61f507c19616e1c00a40bd0aa, 0x14403a0051191b706917416617b13118e1510271611f41c91a71ec1d30ee12e09b05014c0f216a0331671d006a12907f0360a311309210d1391360321e409908203305f1830130bc0500a30d11bd1040d50981191ef1dd03918c0a20641a903f1460580e51b009f09512c0e218106516f0c118509d00116f18804404b10200303d1f40ff0540600c31eb09e1a703613513a08700f09e1550f40150e31101de0e413c1cd1051a41af0341430e30b51c600a15d1850991bc1f10f202f1aa),
   (63, 0x15c05104d17715d16410b1ad1c10ef19718f0110691f615e0c718301417e1610e91840fb16304c0580dc0a918c00406404e1910cd13318b1390e80621c21a61581531751be1971750710840740bb03410a0f511101506518d0a60e905901a17f1bc14c01a12b05215f1b51a20181670f300d1ae0561dc1a819f0ff1c905f06b16c1c21b70d90221c51440b50301bb0781a811c13f1661b202a04707d0d317018d0540b81481c501d0f815e18b13e0bd1b90010d914110b05e0891a0, 0xac0790dc1960871791311360b806210702a17c1da06814406c13210210f1950e81e81ad0260a30e91820300ae1501ce1811690c505e14204314e0541e81971b81161dd0af09218715d0fc0f101c0a914c1a50fc0c601e0641ee1981a902c1b703f14e00301418909c0b41380471430b90d71d90601800271230f70f607317d0e511c1881311ed0411eb0df1b905307502014d0830780e914a0c51bb0910cc0b706010808408c16d0be02d01113e16a1b31af0621d70bf1be1440021d0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked126 : Irreducible (OMA.S_oeis_a002893.g 126) :=
  irreducible_from_certificate 126 503 (by decide) (by norm_num) (by decide)
    (c := data126) (by decide +kernel)

private def data129 : Certificate :=
  [(3, 0x1411d52301430a51bc32f27e3411702172da0ed08003f28903f1b408d06d14328e1720e83460041d905209e2141d90df07a1392aa0e410f14d0201ff0ae3303000ae0091251d21061a93090492251a90100272bd22b09023d05d0d803115516804a1911b63342af02f1af32f09a2581aa15826d1b52f21f916d0a727407c16004e2c02e923c0c51712da0d31ae1d40930930d30a718b0640412e630733a02d11b2990d500d2791ce1020ca0ce2be08601b1831a22110d728522123728b01a2fa, 0x10830e30226113e2ae20307b1b000a2c001928c3072dc0de05e32829c1061d40712e91f11c91aa1582ac1250f805211d11228728b11b26222c2790f41b33331270491c11d50f71dd0770d704f28206f16d18419333e1b525d18508a1fb2982301d615c33a08328a1c10751011ff3452141d92ee04c32a22b0c90b600115633901f22203c2ac1c70512550eb1ac0270ab1621e314d1e82322521632ab06a2a100230a08f2c10be2660e710320d11031d2371b00fb1a50352c723d30506c00a03d2da),
   (43, 0x2402db12819428131815931e1f115a0270b723c1380df26209105d15506e2d31790f50281441d61c725e2c70851302f912428119523202925a3030970f00db05c2d02c708a2a61981bc29c2cd2f813222b3360851eb2131c007b07f07c2332800e91d91f330506a2d32382cb2160d602a2e02fd2920ce3280a52762b70b02763092273150220833333040720e830a2971ee05332903f0f51992c917d14500b09a1810f200c31c2cf1ac19916225202424505206b27931d2e700b22418f0672a1, 0x3360b623c1630581c020d2dd0931912ae0b13241140d81a32ef29a0551282930d407a1311751750af1420ce0e807b16d1c323516f1df24c2a81630212c21ab33426930c11805a0810f721f2e80b619b0ef03120603108a0ae30f1e916c04328e0fb14e14a0142ed33914206b1312f53291650053400291871b532c20409623703f05521401631220117f0e124d07308e1ad0b920210710221d3390651bd21b2fb2f60140a819320112f0b70f81e223d09505d29f1fa07a0b02e13332350080471b4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked129 : Irreducible (OMA.S_oeis_a002893.g 129) :=
  irreducible_from_certificate 129 839 (by decide) (by norm_num) (by decide)
    (c := data129) (by decide +kernel)

private def data130 : Certificate :=
  [(10, 0x11705402c1be20e0df0be02c19914c09715512e1152500c918714c1ba00a1cd21b1540aa0b02251742151dc1f315c1991840e42070ea0301100eb14421e0d11b51690c011419c1691641ab2471bf16e0f924e20e1230880461a20e81f00a122c2422500ad07f05300301c1560d116e21607408e1bd0980f510e0840c302d1b41201721fb0be1092280f60301c21981e021c1011ad1be01a1300cc0fe1b02290490200f406525609a01221218c00007d2490ea0452150ac1791f506e0921e922909f, 0xff20507518116508d15b2050040770162251731f80cf0bb12c07a0861b30e203b22912a1c71290420cc1681950b90e01ad10e18508321d20b0550fc1241710f023d2121b30cf0ac11322900515b1c805519323b13f1960d90ad04c07814716415d14d1fd2400a70ce0b406d0a90821d520818109819116f1ad00f19a24b17b01508d06015c01b2491d402e1e62010221c304f0d91741f41aa14208d10522a1450e82211c812010c13f19904f0102052542161be04517a06710f11304e1ba1e108808f),
   (26, 0xab05413305b0b00930720ea1a521919b06115e0651781d91e615d0700d90ed19c02d09012f1791d414003d16b1321812411ae00f23c1410da1e11a60af1a505c00100b1a21c50f612824b1e01391680eb18c00e0ba0c300025202518d04523316a2520291ad0a500911217a05c0230771d501b0561f11d60541840500701080040bd2572101c50ac17906b0dd0ae0ac1541b316a1681eb1f31ab00107f16612804419211f1760e11ba05301d19e17e02907710c0551422490a72472260a309313a, 0x2271471230e90451af03518d0930231ad00d18204220f14f1b603714912007718d1b50d20092521b102b00016b00a0180a706018718910810822b24718f2000f60b015316f09806c08606e0732010d40041e123d1961741ba07e1c513b00920f0221b702914520b10e07b1ee0d01790ea18e2380f002a02011a21e01503b0ae0f017d07903402014b1641b622b14b1fd1440250aa0ad0280de03a16b2441f803e0ec22117905902d19106805720c0df0cc1240d21a91432142501c413d0041671a4155),
   (65, 0x23410107612f08201813d1db0cf03709a15f0e31450661290121b821d20f22521218c1f31b50010881401752541450911bc04f07b18420e02a07b1e90e323f25402916b19217605612e14a1c604809411c0050c20171550e709c11d1460e11500280ea0571e61810e00131930691060a10912011901511a219b22319708c18409a20f0c20400a212d1e11391100ea16d0782320b012e1881b412a0890e91c70dd13904d00803e16e0030371a01cd2151e21f60d71651380661251661da1fc18e1a6, 0x1bd1fe1ad1480851f103b0c90c51a110c1a521f20b01a20304c13806f0390e60211711b50cf1400c81b90da13418a0d11cb22d1c904e0832331751340e92330de0de0661c222815c0ea15d1f20fd17a01d12103113c2381471752171931670f61361e107301719704819a1ce09d16f0040f20a30ca03c08d0772100de08023201912e0281380551c100d15313b24e0231071562451bd1451430a310319b19b08117504c0a820f1041e70b20bd1ea1130c60742160532290f00ed12906b209232024055)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked130 : Irreducible (OMA.S_oeis_a002893.g 130) :=
  irreducible_from_certificate 130 601 (by decide) (by norm_num) (by decide)
    (c := data130) (by decide +kernel)

private def data132 : Certificate :=
  [(12, 0xd1ec72a89c161c98c41f364b6489b441d2490102bd75a1f1d0584327856f07030f360a58a1e3cc3269b6547d217fbaaa53c1a6633b736cbaf59fc2720f6b32a9554dbf2794d3ea0d516adb2c9d4d730751a1b8be35f11335d1d7c357d25c563a79a5d6907716b75138c58bbb38ea5e733559a9850d90fcbb8595980d957a16b506bc9a0acb75494e974acd60b6af90dca89c1a22c21d0c2b93c2d7da8b9d5c2174ca482434bced51429d1824d02db7a18eb739591518a99544c18fab0f0207209f81bc4ec, 0x8ca8ca0d276d30110489e929b4fcc0a1c46e6de5da4638d3c1f0757bfb5574793805a6a65acc8cbfad625e519da3a4ec4fd63cab77525fd746d855682c41eabb23b4062a04005d33c9cc5d1f947bda1ab27e8be180447dbf47594ae2d75df4607394718382168282a77bb26cb87abe3706e29e3932d97341cc548707913a9369b2279996817a6f75a21a22f20b53da0386e4bb4d7caf8ed319ba48265880c398cbf96422f4d508b98e736a6f0d520aa54e15b91b2385211c013ba8a1dc5f45903bed40234d67),
   (44, 0x2aeabc5bd54ca846a2036c8da04ae72e35189d21efc966373463fd2caa81b8880ed00032467cf25dd6709627f175b1c6b46b277100472ded157ec3222b827d0365049432a67dc6858d33435320331c1a8787dccc2c7810ca87d0864cf8a2dc6f29ab8bbfc6991070c5696440a8e20f957d003a83499ba76b9401d5daed448942831f10cf2f700ec1319c74cb5eaba0888058fcb5a69c6ea90414e7b635f5e07cf75d9ef8a888d46f90a4682bea5e6c0cdba0c8b6026c363f2da55722c63843876a014d925, 0xb8e0e57f00c404baedbb9852d4ad669701a6512a3888a96096873abf7da6a2289bc019275917134548f919a3edcd83053f10c038a2041ad7fa89a85ccc96b56da82ac5ecbfadb52103d59a5bc8aa2eeb0265529a549105003489c8184e3c775ea9f5e3393cabcd891dd57ceed090f85ea487473bce43eba56f7b7953a36fc2740a4ff1818734286e83e1cbc4020b7d418bfb1b501126b7c36ed3a1f0c495c83e5b5733c10ba2883b03a820acbd05785ba2aac851003860d2f61a5685cc9d06b334a615cb2787),
   (66, 0x58ca4aaeecaf7ef0722092d5c976104043fbbd9680bafa2f9fdcb9155a6d2677c7bcbd04a727ff4b10c5c067d46f05266a2bb0cf4ad319ebd34ec25f235ad2a9d7b0a4c7a6b39b427050b25dfa1eb469b50f4ac80f99a39856a804570f8de81f35c868813361a7147faee9242349930aeaf369d6ec71123c7c1a277c49e3a175828fec42a6e63f2a29a10d802b645027a3e945a8b77bcc75b371060022e1c29e52ecc9d18b82fb4fc253188fd435ad82afb5623d3de6cb83776b9c61c9163c013b065982a, 0xd1e39591a741a05b9c1f0ac60f01fcce9c019471573a4abcd2116fbc905da849582b9a8433ea6b4f46811ae9a408a0138b522b55eb4897fb3f78c301c036a237c573c665e8370762ab94fc6cfd84c4797f9e47cd9826092632e283aa95c39a0765c947646d13be43294bc0a732d36907184496136bba718f5a7a02c6cb71325b36ce33c5d80958769372a062e5d0a9b9d716929e1d95cfb7985314005bf2d5677c2aa6acd405a67e6ef3cbb1f74ab566e240ca7c23807019eaab18b5064c602f1fb47075c89d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked132 : Irreducible (OMA.S_oeis_a002893.g 132) :=
  irreducible_from_certificate 132 3511 (by decide) (by norm_num) (by decide)
    (c := data132) (by decide +kernel)

private def data133 : Certificate :=
  [(7, 0x28813c1d817012c1b717e34919d05108c2b533e0531572902b82d535d1b03642bc2c435c3562d41b723c1cb2be1713602951611f21810920c02851fe17f1022bc1a41c22ee21a2b408d04a21536222a1aa19c0a317903405b10e0f624621906d2ef2401d032e07709e03508814c1552ad1b331517032f12331f34827335b2652ca0d424f0640fb0c71e636b3022b705105710a20820819f02d03e2e628c06f2331782933590fd27b05b0571d21da0460971f00501390b620201309604203c2c503029921206f, 0x2383481941fe0931fe1700bb2d71e21be0a90293340c82e810729035630214607213c1c231132b1141fc18911508a0f42830c41dc23609725321c0171aa3301c609515f09b12b06117c17b26f0861ab00d25c18918b0e709426936f03914b13d2e806f23b0a12822832622af3352101a33400a41a71cc16402e20e10027118131b19e1281fe1d02872b90ee3322602432ea11528f02108927104a2c809619312508d2832cf06904623e2aa2f712202d32234d14f0ba35606e15b26c2fa29106e1cd0f104f2d90b8),
   (19, 0x2fc03f15716814b1ac05b1201a836e2dc0be1c52dd1182541dd2040f005c0643070b82ef1f831a2f623e1d009513019b2ce2af2a711f2822cf27c16a36c29919330b02529219122c2850ac0d11af2601f80d016836b02402330c13406923501f33c2b603d1df3141512e124f08213135732233b0451c236f3171190da34527102f0a214809a3333201201ca0801dc3392d607225f06d02d30f11e25a31635c0d01ee25434202514622c0db36f00205516e29f34832f3281d82ce3500470961ab34a3371c92a3, 0x36307703c29f0ad03e2e201c18b22731a0ce2b12e02ee10c25d36e1df0522a20261ef0fc23327627c2f90f12503661760ff0ef17425d28914b15035127f2ed08c29703618828032a11e2840db08034a19a15120518a1252f32cd2d02cf01e19718431f2b70c301e0b60c82691f72d71ca1da10b2800d027c35e2b70ed07f3482ea2631bd1af1163610a826835b22935211c1791000b110420436e32a22d0dc2801e502f3672552df2fe1501eb2f516605214019421736f0af36c1f91bd1cd15820c03e0c80a8026)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked133 : Irreducible (OMA.S_oeis_a002893.g 133) :=
  irreducible_from_certificate 133 881 (by decide) (by norm_num) (by decide)
    (c := data133) (by decide +kernel)

private def data134 : Certificate :=
  [(2, 0x48925f47d0f461e5ca0962c915b4272a85b12855e458433512c3192a519e0a81fd2ea46b2562f636c09c3de44f45503822e62551248434535003d08e11d2ba35b5745403e25082555bf0c04474da23d40b55247930b13a07a43738c15453c2a31b354460b52c3e34784f64c76184054cd47c4e14ac31933b01328f2304e627436c52f12234d0ca2b53b839f1281242a756009137d4bf0143dc3c65164372da5bd3b84552f83e71601d21451710885fb30e05d54b6261aa2b14a429847e58d4b12a20d34a758925c, 0x1de18803e57b0842564084dc5290d45d423c4fb28c0683fa47f2a94f65e819d15b10c37c1a748829e57f01e3862d81295ce07f5fc37f4fd08a5be28d27421c0de0db23f33f60c34e17747a0df2be50217455c23700c33362c4395ae1a415c5b62921d01ba3f01801e209f1a221b4074000604912094144121f84d711d0d74780c45b92cb2c74af3aa62210837c24f1dc28105d0974384ff17a3cc56737a52f2115e90f662262d00c1ed3ce15e3ec4ee12131827014e40821f3d33a013a14617f1303a41713f362d063),
   (67, 0x24f5c12855ac55421e04705327c11940223f06340c20a1bf34d4815f751a0be1dd0df0805332f15fe1db49b1ef0be57d33a3b95f516b1cc25d16132a32e61a3393c520340e34609a2d73ae2fc36b1fa6294364e451d1233ed5d11fd1293dd1c745605d08c34333c23a5a80ae39f3290925fb34c3bc2ab08712137c5da4526032ea37c3d33e356126e20e2301de3634aa3ee41120520740a5f924225c5da18a4991ff1292e301956c1221452da1ce01c2142955a100f0860f438d5ed47a18a4c12bb3b22cd221154, 0x1d42605ee28149f3f50735a216b1604161d43e64ad4a453e0f456b1d03822b417d30a3482204b532a1271f71e24015c126d4b51cd3c81493e83174a60040c31574992160985d95aa1480f63b14812a25ae5f806215f5111ea0314725a94fa5a938815649b20837852a37b20304443259d2530dc3751a75e61e24931f035307540e44c5ac32e56847202626805345b0c855940b40102b11835541f4045ac2290773e85713295721374de4c540e41b32809f5b03392b93ca2182c53e814b3552d71ad16947b3875f85a7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked134 : Irreducible (OMA.S_oeis_a002893.g 134) :=
  irreducible_from_certificate 134 1583 (by decide) (by norm_num) (by decide)
    (c := data134) (by decide +kernel)

private def data135 : Certificate :=
  [(27, 0xc1870181711ea3743ac11f2752c929b1381260de0741d01090412a40630c82e82c212f0ac35a3082e21971c819b3621e41560eb1fb1c32980f63d031f2043112eb3b218d34d2c83d422a0522851c224410d29215c30306305b28e3e90712551f71650e612c0942da39837b2a23bd30303a01705e17a14a1e90613502113b00ca18321618a2c92a01a11c832f3ab39f11611b27f14f16b0083ca1fd23f26118725c12b03328405232c1ad30f0262db0ea3ee16737e3fb2df14b2602b31583ba2391c52f70322580ed, 0x2b04b4043af0062d50a535439407b2632b801f3a314e3271c728f33f20407c3151bb0b409217034f0781691750120462d72bf18b3d21c130f3ad1a61be2c62f20680951fb14b2e429110319820f3ab3c52ad3060a004b1470370101ec1ef24537d3e00501ef2ef12831938f39108438b37208200a0e53fe05805a06b17d3e50390753e81500801392562c83a025e15a0842490360501522052491ab06e34f2961a20e438b23a1560a417c1441a71e118325e3b502f0e608a1f91470650d22042fa1282c405810a2b1331),
   (45, 0x2801af30e1790f40a11cc2c20bb2870ce1a82c41c01ed18c0c02493ee4060dc29435531f3b92fd01c24e2433ae1dd2f619226e25832501b3da3662e512b3ac2230670400c32a213c26f16d2e33791283fa2172e73363510d93ad1f216e0ba1963b42262593b02772080692ee3871b33f737326e29c1372002672621bb18233618523a0ed3563f90ee1fc0f71d338c3f70f224612329704f4082fd0743f80db2f322b1233cc0950f52262fd3342830673b603c4053b22d300c0483d13431390be1a02ce05d36a3e1082, 0x8b0cc1cd23f12839c0000b01e035f16113728b1de00d39a05a1551540b00a229838611e1001ca2da3e912b3d31bb3870772c83161713711f40002673e915d28025e2b73873d22ce3e336720029f40a06608726d32627d2bd1010541e91b704c1b21770050060bb36f01b2602d91871580082942142f232c02b39a23d3e40532910f13e33b730a3a414e1dd2483ac10602f0c011521620301727a2c70120ce1690ca0d115430c29107a37a2d12ee03e1c82e714a14a25005f1f614b35f2520740cc19b1231641413123a8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked135 : Irreducible (OMA.S_oeis_a002893.g 135) :=
  irreducible_from_certificate 135 1039 (by decide) (by norm_num) (by decide)
    (c := data135) (by decide +kernel)

private def data136 : Certificate :=
  [(8, 0x35957e4774d922e3662d604d4f73a716e19121a0fb5e348370c3b534d21b0ce69c5670083cf4862fb15d1530de33049551872d0ad1012ad45934200220e1dc0f45113df5e07260b92f65c83f238049d0106466004f83f962b4055111374e002d44d4493ba0be0ec46b5895d067d54b7334f80f706d69a14059e64a2a42e46a542c0dc4955ca5a273e2b772239c24142523b1873e15a907a0bc0da4483313fa62c6443c735806c7015266ba2fe4d54e44b86546584f209a3ec60d1a213b36f37165b53447d6fe34a5b80ca, 0x5966b358355e0da3043b73e121d47111857d18f6103890bc38a3586a061c2e513240108919519d46c55a18538b0136bb46719832b6a22196993be55c1456fe4495cb51b29c2ca0144a94472101a946a06702037762d48a5710b746a4032a327945142a23f2b955810e2d517a23d15645b4e95b43e35ce47f5b169a6264be7217391d90e83754291106485010461a06172bb08d3ed3794ad14c19740b1c84666dd4142012e45a058c6470fc17d69508f0da0e92e06513964e724b7010687162f103448d6382b631c4f55135f9),
   (68, 0x6ab1ef40e0b24320925df54c2354433896152753d00ee6f352f74e23902b0cd4df52b0711812410c448b5970a50035d502565759e3fc49c5da5a31230e309f0fc59b45e3800ef0b22536372673901750784e41174ce3590de2392c425951716024739e08b2ad00762348118d41334d00335e73802000d43a73600b4e44864412670162ae1846226d14ba2f61f827326f7131753503fe4bc0353280de47d04e09405f49526c59459224d51f26e5c60683bf31412f0c055870818704a15773231c51815d05f1021120130cf, 0x3a306717d2db4ef44e6b40d022b04e6df28b3b02010a52b025951238e2676154344395ea2c45f83650fe24c60a14f23f57a2ef4ed6865f62b86dd0014094b05681f55b955b45f74b70b47022048e17b68d73d4a656971604a44b17369b2e202f4516f172936464602221501647e4fd31c07a15b45347a50e57815c6c54bd62247520302c0870f219b23f12a3244822641e91084b54221ab25c2300a769840a6395ce6dd3b135d40c4665ad5485b060425151a5a425c1da44b1960ae2cc65207413732d2516503bd1ee20c647)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked136 : Irreducible (OMA.S_oeis_a002893.g 136) :=
  irreducible_from_certificate 136 1873 (by decide) (by norm_num) (by decide)
    (c := data136) (by decide +kernel)

private def data138 : Certificate :=
  [(6, 0x15f0d30e804123606628a3510963681341ab18b0cc1590c90652fd2da3673572432560fe27421122921320624816a0de0a23161021b02240bc0f03691ea0e72310b71930e915328f0f836c2802100fd30913c1290f70500722560a828005b13a09432a2860492ed32734e13a1230233451b11752f32c830a0311f426e1680940df2f416d07d24635617f0d123d0af0de0ce06706311a0aa2903010a32841b22ba1562221e119c0fa01d10b10c23e36b0e22fb0a50d929032416129b2fc0b00362d10ae2e23682d212f1ce161205, 0x27c13b2ef2022fc1c318b3770580bf08812512734839124318431928f0122d92201ec0893942b920007d1d61c52982462d60722f438434729f20118f0f428e29f0e525d1ce2201090692fd2b62ce14d19619311c33e27f1792d91660cb0bf04b0360ce0d42ef0901460bd34e20c1f50ef2302fc0c42bd31d0b302e3120572c926908b3961872bf10b2cd0eb0021d01a90170152a427c18e1f41471a50402420cf2011cd16622c11632f1d22b512a27f0761ee1731360d80cd2e817637702f01331e09533b2592a730a1c51991b3388),
   (46, 0xb3840a910136121b3322cf3112da2be1a71c03641281df24d2f61610400ca2ce2992701fc25a1702361c800730d0660733673143310c203b0b620314a0af1b30cc0162e10080de0b10342a33302d52c637f26731a03c0d707e0713512261b308c34b0423471d205e21912924705510221907f17e2dd3002ca35a1e724b1443811ba1c304b1fb11b28e3640e01f01b319b2a728814a0a431625637212d15a0942b609e34024004f11400d2e014f0373953392c228b11f0b70192a711d0430a434c29023517e3873000e60c9363, 0x300cd2d205321b0321be2df0091aa1121340e804234e18b2640f301112318d28b2f006f3910621f030b26336b08912e34f2e214a20a12d2be01d13716a1e033236c1072802910ce24e09a09e0b508b03704e1ec37b30f0912ef07a1470dc1b915923d0ee37313e1d931c1e52c52cc21c13d3850e72132410ef12d21f28d02b0051ff0b81b424610d29f01a1441942bd35905719408e36b07e3702b827e36c15303f3140ea28d3432b807c08a1e430915b2b621f05f25416b07f28b0771f727809001202f0b904136418b140217201),
   (69, 0x2b40260ac1202ec21013b0430980a81de0012991bc0eb08016739606e1970bb28010530a03c25f19308527f1d032a28b04031135c1da1cc3600902ff1f013102838a1ef37312602f0d32e916926126a16a3940ed30c28e23f32b0840942ca1ea19331024329713c1d110b2fb00a29207634e25a2a101f2ac2c31a718d33e0af32e33b2d81a226021208f2292f419b0991a211125d1372910ae1381f101c20322817a11d2a62a80302820b32c10e71d31d41cc15724b0a835f2492d92492080fa12d2fd14716104119732900014a, 0x1dd2ef28509b07e15508803d1cd1a92d031f0cf0791172cc02c0140350ec30406028c07a05720b2dc1620b41280af14a3903573231870a910a11011811a15b1663322c214e1861b42202b03091d10c430f2413570dc19a1420ff37a00f0241670a60ef01c2ff1c713529526a1c42460d011b1a634c30b1be0460d909e2031bc02d1fc1a420021a31832b01434006c31101f09a08f01b1f30972cd0fb38534a2a937f35307a03637232b11f2b61ce12a0413363271be2622db28c27f16836a1ca0a91ba1a41a60b921730b30418f1b1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked138 : Irreducible (OMA.S_oeis_a002893.g 138) :=
  irreducible_from_certificate 138 919 (by decide) (by norm_num) (by decide)
    (c := data138) (by decide +kernel)

private def data140 : Certificate :=
  [(20, 0x70762a7b06542105774c74cf2bf61856c5db56601e0062f81274f10444553ab6294487033a00f73b67c30091d45c104a6f15f703237c6a97cc3c320a2b502b32e3ba0a65fc0de2e621d0f65877002d10d854850c0e344b31117320204f3a107a27b6fa12805b6e12af12e70268a33057f4943e05a95c935d3003226764182306976cc41a4f36761e705554b01915c7925d11973e05f839952841069047f6a475d31527e40d0911035406a54e862a1a609176169545c14614b2f91c00646765d748f2d43f473556c0cc71c06016846c5ed, 0x35f25445f66f18a3c25121b13d90484d660c2b94de1682623642461ea01d67347f44d3ab1476c21900894f200f1b40ba3fd74c55648f3677d869f27e5217d33dd0fd5745fa43a39613a04b3163e07ac71244e4e86a51790bb70125e0981d71c971a5d83bf6171cc0ee3341591da3970bb45a60144e09359236340651c2847d844954d1075f55792ec37d1d63ec6bf0e746e54f7cf01261e39c0cd15912d53325d6e557c1cc74d6f94f00df38f4713c46792f517c3df4d57c50cf0d21dd1af02a3f95fd40b4454085f90012707956cd6217b3),
   (28, 0x26f6ff41276c59526005a4343dd4dd0b31fb08b68c03027207447b1ad18637776c65302265b1ee0aa31671a1944ca1b802571a1ef49f0a853d6d94255cb66b0410e47a751c01d4982841487556ff2070a650e63b3ee79e4754940c53662012fb4b132638616354819b56017738a56876a72249d72617a3aa37723919854763e20d76a13174b7580267567937c32ce3b11046a903c0870a733f6fa57e0db1f747875e3332e33fa04d61c45a08f59410b1a370f06936127240c1ee3367902e63064b25447054a03077ce6a15442ad3fb07e, 0x28123c6df23c36509e6f44ed79d6755f94f66dd4de7257326d04707777415584077d651a39c62e7d14054af4c06794d345e5095e73511a06423fc44774b3664df6c455958d6012c122876c76506053278f35a1477ac0020876ad4863823f125c0f478248f0e443c35c6326072c81e96c97be2d63465fc40d58258767244b7a531914e5036770e86f340949b1441d225e50a77778d0631097af4191f64506c85e61c05663ff0a03a261644a0853d05fd3df07625e2ad3a45bf56458c7b036406947e1f81d83240594270531702314ad56578a),
   (70, 0x3f4333d75c807003b44d30361278a3d56802bd14647f4e76db1f73264b709b6026214f50400170b538f60d4f074c37d4c92c279d6405c01453b362d47c53871a0907231cb56e6a666958e70b0d408272938a7764c150a2265596276b32e00935312c57bf3e45d00aa3cf1f702461527c3184b60aa6304513c804e73374e2cc75a78e0790353f735b1130596f23573122a023b7055993ea6330dd0de0453c24b940d3e248c2ad46f37b2b82663216814171bc1563cb51267f13a2da2980d96eb48114b7677663d173745410805c05b2eb, 0x7430a2350bf2415252396dc4153a14f033a3ac27179355432e2906a87bb0fd1984ca5674dc34178147413a0347356de61234f5851bc5c96d65011543b96e600c2fd08621700231914134708d2dd3540f83472405496461d039a2c47cb1645000902c52f24dd2cf0ee6c25f40c076a0f952c47e5ef25448f3867827465f063075874158e7733ce2bc5f12dc1b82ad60b2560b569a2b27a022062b0f65302fe3cf14f0335717be6e470017b2533975ba4673c34b61736bf3b001225932c2253de1865383eb0dc4b41550303280870f903c41b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked140 : Irreducible (OMA.S_oeis_a002893.g 140) :=
  irreducible_from_certificate 140 2011 (by decide) (by norm_num) (by decide)
    (c := data140) (by decide +kernel)

private def data141 : Certificate :=
  [(3, 0x24726b27d1262a405b0271670220002312e418228f3312781232761da27b24d2cc1b609a27233b35526f1e10e70833091ab1920b11232ed1f317b25021c1262db20403134025837126936a15a2cf1f81211451781f00cb02126a00b0a22561020f025a2160a31451da17b03c21a35b1860a531133b34f0710a510719e0ce2c22743292f713b1a926500c0820fe27e1b613407135436a22925121121f2cb02714c1ec04b3563000c23570a52d73691e40ad1e62a01e72360af0ed0670873352d414016a0762fa0611892bf08b2cb0331f4342, 0x20bf0db1d733120e34f1251882f42cf3632df2a90d80e722c2c636d16f14726507105913333d1da0d01a228f08e06d1691283671662ef0701cd2cf1f22d320908e00b1c829a1421530be2a82041cd26314c2fe0da0b824f2a216621335a2ec2a51f41e225819831f01c34d2381691611022d90cc0bd0a11a532e24e1c510e0b621615116319b30302a0ba0d10aa1292340681aa1d12372061a71942e43422a91c232f2c819c1ac20435b20311d0b60fd25d2020e11ae2fb11d26f07327414a0af2383580d82b808d0512852292322801e10d7),
   (47, 0x18a04b33b36d3320272bd30102d1282f028a27733634625a15531f2d53112b100e3651a636a2e816c35133a1400951142a01491c703730734c3543373412210613012f92b60663522302420283611312e520f0d61da0e80872a82e01522fc2a40370d425034336a27914401e1440072610d41ba2461a71a617308d0012d62cb2191ed1a40182441ef36431c1c71a22dc35900c0eb0471c10d409e2632e226a2ab08109c35716623d23428b1c736224726a1170081181091682d004f29f0910a403001b22e0e826d0c01c616d0dd2bc04f2ff, 0xd827f01b30729a2a52870672d332829336e1da2050c31de07822c17824a06515311e20507d07e26136a25f2971a92b122b1f01a306b13a2052952910640d609615729d0c504d2402bd19b3210d91421060b827e03c1bd2ee24709e1e60320901520d63002692481a415e1ce32f29422d3352ea1a230120030e30900c0a432b06a2622431850852072a718606a0f51a33470ed28e0252a91583462cd36e24231d2930d42d21132b820415a2d51640d200128819b2a21cb23d24a0b41751d41710cf30d3421a510400b2f908b1782251ee29f1ce)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked141 : Irreducible (OMA.S_oeis_a002893.g 141) :=
  irreducible_from_certificate 141 883 (by decide) (by norm_num) (by decide)
    (c := data141) (by decide +kernel)

private def data142 : Certificate :=
  [(2, 0x89e57924519f17c35b8b43c039d7d21d15ae2f38ca7304b204c5243cb5f20fc32002b3436b158b12e2298a10650f026624619e0398951e543c78271559b0582920ad0c50954645a801a30625c07730f3d089d53f6a66df3872e65145fe44769c6653c546372462404e5ab12d5a14c11dd35c1bd5865ef70c8ab5d649265b6e94280d334746d4c25258568d77bb23d6cd1bb68a6f571d2a367d37e3b26e71c068c0a85c64b616185c6d747818d68f8700b15bf4ee86556c88f44241814d13918c2a933a15b5140f83c11522468871463a75db24e, 0x7b5d014118c2fd8361852060da8653ad52952b2ef8162e65a177480c32823e3f05dc38967b3fe1df16b4ac56120c58f59f1a237711d4792c764a71a5df2121548873ce24e08b66d2902fd01321a6387bb62a4906e80597fa0b68e70b34886f18d310d2164ee8b26ad1334de14a7fb38113510d7e987d4f54e105508c1d63ae1a20475e85ca02e61b0984524148941b65b644a3480de7701b266525d2572f28033772514060a307703c7044023d07287d97ca2824547107dd7be76e5ff64b2b152e87044f0112301d615a57e8c445a6064a91af237),
   (71, 0x26f69441b87d09d67c7e87db16a1895032882d66fa50d1987150877183690b34cc8216ef1545bd50c4ab8850386d62176d470366c0033dd3476b36a10f28d07cc09f4983ea32575d66460215b7038c48341fc5943ab3f123a4187c981b86454e6f526a3dd1220c03d815002387f80f04b6dc2e60526740035c513e68489977f0d53da3ed00d7713dd6fc7b933415483231982c12166c18d7283883af1dd47d73a4068d58cd8a413d3643637d78481763703221590b985c1a93e14496197781103500c82144387c505861147f61e5288b10cd6d0, 0x1f484c00b1cc2dd6f204e2116c687b2e01f937b3cf68e7f943574b1f31e000b1563f24765d70497e65458d91d001f3318fa2682354a73743ba4353818b362935c6ed3c82207e708601148261b4326627243e610c8110c10852800f47851c770e1795bc25c10a6b67326f47cc8df4fb01b4dc6852658531eb0bd0394117ed19714429763d1e67c37ce44355c7ce1ce6762cd86669e77453985104145356f8a88624cd5c255220a7212e975f1760233555f01587f834d50e6f643b18b2b734106a4ce6f90925b58d15771181904560fa5ce2fa750171)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked142 : Irreducible (OMA.S_oeis_a002893.g 142) :=
  irreducible_from_certificate 142 2309 (by decide) (by norm_num) (by decide)
    (c := data142) (by decide +kernel)

private def data143 : Certificate :=
  [(11, 0x16d1240ed22d1ca1f10ac2591780a701525a1571230b810101600d1ae03605e04e1fc0a22602640a20d60081411ba21310005a07d10200a0121bc1c309b1a01252210241c81970501450c51360a207d14a1620c90c02811981e60300e213e1460dc0811ea0540c10da01804d1521db0860491b42121880d62560d00ff0050a622d24b1f50f50782260ca1751b717a06e03c1e80f020f23e06b11213626a11a11c0461e221e1f908f0a706105013d19f0b51ab02f02c17d1252681200482121d70ca24c05212009011117d0d92641601330cc14202a, 0x21a09b1cf0980520632152212301b916c0722811360560490970da1d52052111ab1dc1f62191c314f1291030bc11d17126f15201b1ce24f24b2331aa02c10a05605927728224d04709d16917a0471a801b0182230e021e21a0a10781680ba11f01a05c2181ec1ca1740ac04001e0940fc2061ab09b0330b318609f0a20190ff1fd01c10418b20a1c01171af1c40ac16a00c0c417727c1f40d021810c12a0e31411061941331b925624e22a1a22311402061880e60c60840191b01b60f820c12703224a0250dd13d20f0e716c0dc1f021c23c09e0f50f3),
   (13, 0x21f25814b00f0b415f2701b120000502104d2380b01a409617b11522b2651c306304b07f1b61860990a814405a0010c207a18c0e703e1f60f20ef0ba1d523c07508113308718315f18821019327604923b28225928020f0f20cb0fc1a826a0470621fd23d06e1d520d0ab03311523a01b12408718718802316018002d1420f624917a1061220e00c11101bd1ad03c1d520503926317b24127026a1eb21a22903a26404c1520fb0c516c1e92161be1dc1e70db08a1c115f0ac0a014c0452161010da16b0d20d710e27224b09714e05600d0f9047198, 0x1c71a007a07305a1e312a01220a1e91cc2661ff1a914826025e2270f712725d04000b0c926b1071090a810d1b70a21bc1dc1061db26f2180cf00c19b2351c00ad16426a04e1ac1fe04d0991ac1b717e1db0850dd1e70c815107401920706b1a111023607515615e1da0f61e30c10401b10de0ce21600d25e1141a42200fd18a0580061d90070700d00700db1320682340190c41922061b92591a721a05f1d223502d04f27a16d1b50be1ec04115607e21f01400a0840bb0671e20f815624b08e1010ef20110709915411211d12121b00d2110f014b054)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked143 : Irreducible (OMA.S_oeis_a002893.g 143) :=
  irreducible_from_certificate 143 643 (by decide) (by norm_num) (by decide)
    (c := data143) (by decide +kernel)

private def data144 : Certificate :=
  [(48, 0x2463770a00e439f1eb4863100972f14e82fe2ac23854707b2520e315f0823e731152f1c63992344a23ee3c424105225a3e845633327840623c2081c414d0f13aa08d4422df26d4e454f28a4b60f80963284901853d02691204502b515c2773834ce0b33b406701818c42330e03853834924d1194340002be0e22c91302d50f70611b20ed48612e26b43e2390f60c60444af2510420c316841b21348626e1e13682b445f04e0ab3423b54d93b82e325505c1c111827400145550b2ce2bf35735f36d30139429247601e2380b11a00bb3db3940e01e43c2, 0x3c61930ea42b3982822342572d653e12e4730992c331337a29652916d2a608017226c3424890ad0d118a16922e29504f4e849615137a15c2da29231220d13a2a103931c1c92e250d2d852d20736f3a72604363774844eb4201203ce13a40f40809b3d50f11522b72dd3bf1361884364374612303c826e00d50054125347a14d27a0fd40632a4de2ec3182731ad35e3e73764e204021307e5493ec1b04fc0da16424d0b73c82eb42e4af4c143209e3411fb0ed4090d20be03255531933c1af3351730ff3ff23b2040bf3530ed1b218634102916f1ea0f053b),
   (72, 0x4121283962b64cf2a417c5102112ff03a24a50d14933219e27f38323532019d2b432c0eb54c1c847707a3390de15013f3011f52430410ab0d438636243822831c4df0d50c14f74c91d34f92450415042c419b0245380114df4b529f2f01ce15d03932b3b90b81dd3785181691430fe36328a4ff4052154c51564955162141561943e41da14c2e24a61e013f0533ae1482b60572a104d1c32f30172c70c41512ea4d951a0fc2161b84dc25a06e3c305c2601b522b30a19104117a1683b90af31b2a31932ea09c4263a62e744c46a4e327f07b43543f041, 0x4a508e0d62951e030625a4ab29a1464d44ed3141a83ed2254424bc16129a17a13907a43e0bb09622a1304f41f441929e0d60a748c0cd41e15b39d24f1974323bc1092042e31e90954a644554335d1883b640c05e2f349155100f3984c908b11f0ec20a52a13954015a0df0310bf0ca3032324cb39f2a622704001951c0de30b30843d1db4822811cc0da41352d1b300c3f74ac3824594943d700051b1c01d92be3b107117d36f17d2c204b53532746838319c38b3c635b3433260da05409e4e240513a29f07a4131d82580093a651016814c2984be3e32b8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked144 : Irreducible (OMA.S_oeis_a002893.g 144) :=
  irreducible_from_certificate 144 1367 (by decide) (by norm_num) (by decide)
    (c := data144) (by decide +kernel)

private def data145 : Certificate :=
  [(5, 0x1d1561580ff09315d1210511070f30bb0ff11b0bd08f13d1710300e00b712a02f0ed01b01b00809615f0581390be10c08c0840f40180310881630fc0480fc05a0e308e0df17308c04a08608306611a15e0831110ee03e0cb0ef0a50740b006515415b12207017214a00807e16c0be00412401d0e60c90080a014017214f0100200181311370851740b514103509b06706f05009a14516706f02d0210000210c708506016b02601211a1520ea1140d20281640d015e00d0de07c02e16f02403c05b13d0ae16900116110d1390660041010a316805807c, 0xe814313100315c1350cc16a0520950100d409501f0460c91051700de0670bd0c60fb0fa0f90ad1280630f405a0db14d1660e212808a12d0b004816305200a16010a1350050530c70df0d010e10d0090e508613014e06f02514200f08a1091741670d30a516d06203c05f02d0a10c40240160da0751390e71060880a314c16013611f0d403701210b0d30ca16b0310eb0eb0ec15f0a20100f20fa0d70c209812c16d00910910504e03701102413201d0cf10a1020ef11f0bb0750390f40f50990e31390f704f00e10913d0be12a04e15a07610a0b9081158019),
   (29, 0x761450fb00001b12c13602d12b1670a50a904413213513f14b0b20760fd1210e811707716a11501a0e30d30f202108b0f315c0390610f908300f11c05509307f12a12105c0040211490d40bd06402610608106c11310a12f0e711c09d0bb1581120790df05802907a0fe0e707705f0dd05a0d90ac07005402b03207310f15a0e207d04e16209f15407707a02916f06307c0a111904b1690530c802a14d01b07d0f211a13700805d06907405c1720b80c215d05701109314b0f306b1150c215d1210640670701530760500d80fb0f512e0c01630f1154124, 0x60c006a01002704b17101314616d01900902d0100710b817207c01d08d0410ab04f0fc08107812b0850691040eb10316d1660c60181090ba0a403715c0ec00709a07704e0cf07609e07409c0b30c512515f14d1420b40b90f71400dd17306403a03403e12502212b0710e001714b10307401a14d15801209000d0a20360fd05e05a02006c0800550b702701d01410e0f40f70e008813a09a0770b213800e05b16605606610e13612513613211b12a13904a0750330150bc0be10a0f711015016006e07312f0fb12e16310d10f11a0a207e08f07502d111010)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked145 : Irreducible (OMA.S_oeis_a002893.g 145) :=
  irreducible_from_certificate 145 373 (by decide) (by norm_num) (by decide)
    (c := data145) (by decide +kernel)

private def data146 : Certificate :=
  [(2, 0x20b13c0ab0d610c0e813d1c623c2d81951021a82071e80080452800ef17610b1a62fd18e0402ce15834b25306317d0891f030d10727c2ba14522313e26a22132616d24a1480082d333a25211006106a05c0420a42932232dd0a926c10403209232b10a1610fd0051f921813a1ef2d32b10f210013105f2e906231a15a14c0e92a51a12822850e503315c0e215e20417123129921a1631de0aa1033111300d62761ad06c0e62a003828918c30d2f10b61d918b1a417c2c02492390a32910c00621440fd12528432c22a0e114b2a212725c2340590d00452b90c9, 0x21310333522d08d2781212921711990530ee2530b73430ef26d24c06b19e3230dd2890ef1c62de05a29626529b13715126932417e0e21fc3472040673261183401642830031f22bb10435003b32b0700b403a02d1eb0df30008c08022d2113100ff1870ce0ba0bf0dc1741951950c704e25a25917e0671ff0922b203314823b13e1dc2b220f3212ad18d1d70ba0d01690c43070502cf2c80512780fe1fb2fb02e0482ac0441af0b21df1032630c334800128009a0911de33d14f3130802b22931c30e506a24b00a3542640ef10c2961213081d61381a62360eb148),
   (73, 0x963432b723626d32e2fc0f801d2b62331080de23905d2861362570552eb2cf2d22a313722c22d07c15731f2b917013f0a40ee27e1a711c24f0ff2cb1a60ff1b621514c30f1d32670693290a607b09709806308025f2bf2c109404228928a26f17b04a32210023b07930a1ff29c11a0721ca24c31b1c93171aa2cd2ce25a23018d04d16704826427427e2f612f1b421e34434a1db3001d21ee2290dd35133819124421609e0f70143523150dc23707e2d615331302c17a28d08f1241420452011e42fe0620a827c2d82de2442482c11782431180fd0dc00332f, 0x2be0ef2ed17521d07e3460102d42ce03c2ea1701251890680db0280bf0410882b603c06a00d1f90cd24b2582f219904602c25122c03809532b1e53513271c619e32308221e35208330b03826d2992411642e50f02e31f209f0891fe23712124b2fb0120f62ac16c04907f2050970401ab11808630713f1412091fb0111f22602e62db1151600172142830a90c12c825626a1610f72782142502e33202b313d19c03a3480ef04c1840af12011e1332680f10b600e0730b91f822119c1110962e12472f00ff0a20c32b50e22e427c0a428c1440da2bd0c8227002336)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked146 : Irreducible (OMA.S_oeis_a002893.g 146) :=
  irreducible_from_certificate 146 853 (by decide) (by norm_num) (by decide)
    (c := data146) (by decide +kernel)

private def data147 : Certificate :=
  [(21, 0x49d4711791d83064a00451ab13d2dc45125c4d929d1a41661cb13914d33246734224b3393643a839c0cd1f70360ac33c36d08646406309d1ed3131ef3e319c44514e3bc4980300573001922b005242f3fa12d3c733011440213e22739510101905a29d2b238a14528316148e44b0644b306726828032a1ce3652e22cc4d44ba4383d805c4104cc0cd1c835346321e3202ef36c0e93ea46f16e23f0fa20240140d08828525b21d4413904dc0894cb04c0b728b2b204114634d3a44bd31e3b70e91571bd3442991470142e90a71e220e2a10a838531904a2670ba104, 0x3db0721c332b40140729730f3cc01836d2ce11b1964801a02f345c15b3b82244100b214d1010763e03ba25d31126338830725249846739f0f809f4d41db4de4b920539916d25a32241734819b4521ab4443163604674af0421480bc33b2be22933a1871a03b50ab2c42653f54dd07c4742be3fe1483dd45d42d0f53ef0561224410043f319f4a706c2cc3a14494b331f44d3de21d39d1dc2383c308f3332dc2d64b42a944707726739e07940d3fb44b2e04bf2841df1a22063691fc25d0fa1f10e72e14c840a11a42941509e2460d64272954d847432a324027367242),
   (49, 0x2ba34b2d23240711d21e500914a06d0644252f01b51100093824ad0d741135049d0ea3914cf48f3812dc1011b32814df3a136538c1c82f02fe4c94963a24be1050054474421570cb3e20b000733e44421927410817314d4401672281290482b41013b64b244b14623727017f13d44f26e3b90f74380053db14011127f1b82d919a2ac2df1542da25730508336f1242c900b4893ff14618c31d4d204412a06d4db29b4dc20b31a26d0a00ff1100ac3052853892ff2d51b122d23b1b428d40a4770062ed0b72e93b14bc03018208533026b0bb2ef48b30f32b370199, 0x3e36116e49309f3a60ea1441122dd44b2d10cd2411892301cb4ba4de2391bb1b40be2761381782a70031ad34d2e73bc45605c2a947807825105d36c35149101439c1481a049f1722c53450b41b82d82e31ef1a848d0df3714c00904282fa3ee23a0ff1df1e34291df23209904d4954af1e317d05838240918c15e11b1493b90472ef4d84090752274df25732b26739015b1a149b04407533347e35c23a1d51b51c537d35f1ce1232c52340c10c72a320934f15541b44929210e19516a23541e22204e2794d243e35626d2fc3d810314723908d0ab36c2d923a14628f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked147 : Irreducible (OMA.S_oeis_a002893.g 147) :=
  irreducible_from_certificate 147 1249 (by decide) (by norm_num) (by decide)
    (c := data147) (by decide +kernel)

private def data148 : Certificate :=
  [(4, 0x1bb15a1951c01b10eb1c01781cb14a0ad0fa1c21a419b0df0d302f16e10303e06e16513f0a901d19f10e07c03e1890c600a03d1c51f213d0971ee1eb17701415008c1e010405202302508704d0790f515112511c0ed02c1e90870fb1360b21210e60241da1290a009517d0a415a0cb1bf02417d17d03e08f00e1bd10d1841140300da17714309f1691951220a702209219e0c414a1c30781c41de03011d0a61221070e31c80e116d1911520ba04305a13101d0360ae1850d017f0f413007d0fa1eb1e007415c0040bb01906c0140021bc17119506b0c415706f113003, 0x19213c0711b315514803007d0aa06e03a1c10831b91a91be01115c1500ca0c219c1b41551170310f00870cb08414219a19f19c0fb1860b20cf10a1400f60481b518b0150b91bb1ab1641be15911711511c0d71a80171a206104f14803b0690c70351680cb11a1c10c21890461941b013105d02b0ae00f1971d51491f21d00400ce1670201eb1421a605504a0990c805e05419119f0f80161ae1c70f80a703011a1860311b20461a710d0cb11807819b0bf0e011e19607a15802d0c71491a71d810b02605a10a04b1621a314b10105018b0501681ce0d71d41370fe03a1d5),
   (74, 0xe301c10c1960850540d703b1d50e51220cd1281e914b0f60250b51711691d40861a41d106c0c20dd1781b909b03a06d0351661da1581010700c605c0831570840e40ea0660aa0d11b918a11c12717911315b01c15a02c1c91691590f70b21d50011a90cf0a314b0ab1ae19408d0fd1e405703406806111e0fd16818c09a1930180871eb1cc0e205817c1290a00e90c91a60311621320940f41280040f202f1ab0e608c1c01881c80c204707008e14a1910000a50060380cf03f0980d806603005f0181d11310f60ee1b20551de02f07c05812603c1280e50f91c0188, 0x781f21e91561e207b1520190b41af0861b10361cc1b10771be1621060c010007016e02d0150371b91f201618a1ca12f0371b016b0d113104d11e10a15805617e0f806c14f18500402b0e717007c0f813f0b506406e0730a91e20ac15b01309816c0d70570231df04602a1eb0c902018505603f0520111dc00d02f1461690f31f201303408a05c07d15710800c07d1320060ce05209701f12302f0681461be19e06f0e318801216f18d12e0e20ac0ef1800f118514519015201609d02c14a1dc13d14e12404306116213813a05c18913a0f00df1430b81190f91d401f085)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked148 : Irreducible (OMA.S_oeis_a002893.g 148) :=
  irreducible_from_certificate 148 499 (by decide) (by norm_num) (by decide)
    (c := data148) (by decide +kernel)

private def data150 : Certificate :=
  [(30, 0x2592753b62dc3fd2df1bc19e3fd2480431b359c28c2ec11338755909c31d51c1173cf20514558331b2374ea3cb4990f350f1c01662c20db0a63c438e1060d64d41d40b200c34a39f3bb32e3e13e60561a65040b91a14553c85544502f650c23613a11f31a48201326549a1b50cc1092a52364e11464c54aa4422493a33a11f13ce43c3b934c5684942470b933e45933a0fe34938a26a4e94cd4274fa2ec2e43d90f80cd55a0e553243f4801a343440f10449855a04c4283394200cb29402456c3c821054153b01f5714a542d5692c208214846a1c806340739802207d387530, 0x1563ad1382d60625822ac35d3841f01a43d52780de57f44a43c11b53458a2ee39124f1b62801a72984161882e65342b810c1ea17524b18a23b33b37812e10811f2f63d94fa1be3df1c11fb0db30424c18b4473950e95383d15360413bc4341a25781fb1dc2284942df1dd2032623d117e2b700e1c912715348f1cf5062c644744a2501a03054b92d735b0e64253e715b25b0753bd48f25b2074102fd24d1833d837b04b4dc04214711b21244f13b45420259343e07854d4a537d48f10b2684e63944072cf0e300752404a09310737243906d1544df35953453e50b3822381a6018),
   (50, 0x54e0ac32e1e331a0c73c00002ad12459d56f22914c1e045a3dc07f1a52eb53b0cd2e04f24960b50641982f44c15964f24b13301a15282d641e5242ab2440c926939045d4754831b223451d50214a38b06a1e62554214903a30252470231011f15134f65793161515674392232294973df3b814c25b1740df3e112b2a13625161c013e3550b63d03564701f54220212e14b326530640f1b00ba0884c31a80d82f11cc10b16307d2d01100762840793ab2714264c22630444f73800d62b601619e3f51f70192b02e40273482a70b14984d72e70ef57b37a3e91553dc3332d617d, 0x2693400041482c52e40b62af3253b00602dd3412d900c40e28439731806a23006a23d1462974c01551ed0372d11e216234f50c5785651eb37f4580f43141c74b92d53775061ef0ab1c94e118c1794ca1d20ad0393b61893be3c808b30910d4c41ab35e31b2fe47a1645782ae37b02d3602242253792d82dd0561350313161d410e05a5232e14264501e90324e911f36f4200c94d840537541f59b44b46d4295085850e22a610b0074d40bd4521ec07543b2a620540e36256b48c06d0cb2fd29338a22d3463e725120a3402b00ba4d14d346239507a5634d34c71f73b948b1ae1aa),
   (75, 0x4ce33334a16e45143f0de0cd2ab0453bd2ca16f2ec3b14ee0dc2aa28718f56530738d44628d19b1e544033814b3923b33eb42540f3cd0654cc26b52b07c02331f34548d1e855f3e84a50ee3211401000334f132a56e23f38f4893cf4c30f14683d959139209d4db0a811a1ab0d632e1740b039138e4bd1373844b23f10981d15340b535c56d03601d1c408047e46d5644204622242d019a27229b1583693d82e611e28a08f2c64d60041722163b22fd20a5914672270265440fb2604c426039b11322a3060cf27e4635074c12a614139d53229c2541952d50cb59951931204f, 0x51524c3e64354b611625f1ec24645819f2f10bd42930536f3c65123e716012e3822f716004440651a49839e41f53d3a401335804f3892bb54b4184bf5560072cd4ed20d1f43fb2ef4732b31a100506b24154f30f0f437f2232e225551953e1cd0f12ab2611aa27f4984fc34e21048316814c33f4720f91532e30403b43f709a0802b43aa2530521643711c34233ab4c74821750de43121d06429c21e0bf57a39e3da0153d23a60e949044b4a920f2270523c40aa2bf51c4a226610f05a2ba57510c4633cc0790e626c05b04111d2360b03422b73a453a1ab0d83e030d0c252e1eb)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked150 : Irreducible (OMA.S_oeis_a002893.g 150) :=
  irreducible_from_certificate 150 1439 (by decide) (by norm_num) (by decide)
    (c := data150) (by decide +kernel)


private theorem sq61 : ¬ IsSquare (10 : ZMod 61) := by decide

private theorem fermat61 : ¬ 6 ^ (61 - 1) ≡ 1 [MOD 61 ^ 2] := by
  unfold Nat.ModEq
  norm_num

end SunFinite

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn hbound hprimePower hdouble hlist
  interval_cases n
  · exact (hprimePower 101 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked102
  · exact (hprimePower 103 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked104
  · exact SunFinite.checked105
  · exact SunFinite.checked106
  · exact (hprimePower 107 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked108
  · exact (hprimePower 109 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked110
  · exact (hlist (by decide)).elim
  · exact SunFinite.checked112
  · exact (hprimePower 113 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked114
  · exact SunFinite.checked115
  · exact SunFinite.checked116
  · exact SunFinite.checked117
  · exact SunFinite.checked118
  · exact SunFinite.checked119
  · exact SunFinite.checked120
  · exact (hprimePower 11 1 (by norm_num) (by norm_num)).elim
  · exact (hdouble 61 0 (by norm_num) (by norm_num) SunFinite.sq61 SunFinite.fermat61 (by norm_num)).elim
  · exact (hlist (by decide)).elim
  · exact SunFinite.checked124
  · exact (hprimePower 5 2 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked126
  · exact (hprimePower 127 0 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 2 6 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked129
  · exact SunFinite.checked130
  · exact (hprimePower 131 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked132
  · exact SunFinite.checked133
  · exact SunFinite.checked134
  · exact SunFinite.checked135
  · exact SunFinite.checked136
  · exact (hprimePower 137 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked138
  · exact (hprimePower 139 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked140
  · exact SunFinite.checked141
  · exact SunFinite.checked142
  · exact SunFinite.checked143
  · exact SunFinite.checked144
  · exact SunFinite.checked145
  · exact SunFinite.checked146
  · exact SunFinite.checked147
  · exact SunFinite.checked148
  · exact (hprimePower 149 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked150
