import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H2_R1

-- Degrees 306..313 of Sun's g_n by mod-p Rabin irreducibility certificates.
-- The certificate checker is copied from proofs/oeis-a002893.R1.H2.R1.H1.lean;
-- certificates are produced by the method of proofs/oeis-a002893.R1.H2.R1.H2.R1.H1.R1.H1.lean.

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

private def data306 : Certificate :=
  [(18, 0xb63362a52df0d71303cc27625308111f1b90651e52bb1621600953560c21512e73bb0f13382093b62d627f1f60cc2c12fd22400a3262fc08438f13909038528708b2be31e20e1da01f0452810642290dd31718f3410c70220592cc1a023d07a0c512900902136406312d1af3152d40123130bf1273c11641172a51a611829837403d34d1dc04538507139002d3c737011f25837f3490ad2572d006a0883582902a908a09e10608e1f617f1ef0fa1191c825c2520d214508802430917b0ca1a202622f1ed24e17b13c21b15c01d12d25229c21b0451a623836c0971060df1b63302330963b622f33505a1673cd1a72c406319e35220b33f2bb0b80c11d306d36405720228f3a913c1843553b32c501a00717038b0bd11d3c51a21d50c83bd05b12b36d1043b133b21b21e0c234726312c11402c03c3040811e13911ec0e338f1972cb28a2322620a520c00917931727c1bd3373310653b43a526512f16232804c1f419923f2fe22b25a1ed16f3b82dd1931890942d72ed2582810a02e00651b309928f3682b90a729d12d3a42d71ef02701d37a0083672111021ae3c91fd1bd3aa06c2512cc0ea3681163730c036607725f2cf23424d35b23222217a1100b606d10b30016329c390113, 0x1be17b1551b039030317f0622eb3ca3c927e1952553ae0c535d10b2a83ca17732f10010e2401540ce04229b17322b03514d2b82fc2883980b90b114624801806204b1970cc34a0fe1922891e91160621b83011722a51ec3c539532206318922d11c20018636a28c3c20222911df1e713729d27933d1b80ed0ed35e14d1e20602733722ea0ea0483180cd0091431e720c2653c60d211f03526609302309004a2381aa18f0ce0b12fb0d42c625c07a1c82a02a23c33bd0d00220c43071c213508701231a06933a03d35a3701141ee0181281cb2ef3a42190320e90770a618605b29420c21837a12630a2b40fe3c33632c930a2fc0820a905a1980b10b005d00429917902c30123c1fd1df28d2b83750752ab0931b12cc33c2950bd2362a138b1600001f132e22d2ad1e824a3050dc08630b11404a0652d815c31338b3841192852733ad2ff1d71d919f35b06e18e2563732c61090d728b1651760320962d933227d32439329a3320312510e539b0e60f43831c33a120523a03e1e61e31ed0361f13102e73bc26e29a2310c92a11c10e20382162301310080822382851560893401e83661970091d013f05725405c20f33621936f0b11193270d016a0fb1f93742432e624907f10e3861bf287),
   (102, 0x14516e1230092bc28a23a0622232da3903412362310942500572dd2080790530ed3ce3652a701d3911ce23e3642442ec2a10dd0cb0a636e26c08c32c01a2592e62783023491832bf14c24f0232682ad24f03839828707208834426523303e3a114b3342213a22f80f22a524c2d02182f00bb38f17610c0b81a60140ba27707c15c0371b813e1f11382d42021212f027c3223ad1720d239f0ff0eb2510c00511743010ba26308d23f2761c324e1ab32908c24a1d51d01ee0942902d031702c22526f20509e03537d15228c16f29d1a237600c2ce25528f3791c50112240e13560350852352ca37322f0792193271900d60a015f35101d38b2f128c22b39830d1f920e19f2262df2a43c20d23be2a21dd0961e82be0981f71ce06e2170a538900d0bc0170da0500d23222ff0950d82d727412c09223116530b1d32460da25c3841cd3d016c33911108a22a00d0103330ee36f3992d50220240a72732841af1951a506639720a0ad0551db15939f11e3a218a08a2ee2183741dc2511f13aa37a0f92732b834f0441931f821835811223e3c83061902ac21b10a10c30b13c2963670aa0b70e317831505e0891b40280e40720931fa32c05a01f24e0761e51cd3a50c51541472091d2096036, 0x2ad1a72c812509f22b06813739336715204d0bc21c0c60890572fe00b08832203134312d0170d10971f618c06d2053bb1a32452c92ca0121ce18e0af05403225038d03426722f1101ac1340d539d37b39a2601990f822f0212d83a824f17728d17007035a14e1a32e50ad20c3601870973ac24e3331350972a514a0e704d29f2152451840260ad2151ad1a82d50aa1471ed11b0632a213e1020291df35034a0321c70c53b62521542963851620552a009136f2c80422ae2d12bb16b1c112504727031e25d1162d03382b53b304c1d01052200a02311760783bb3c11c61792872ec3bc11a3050a30df0fb1942071ed1d60942410310dd1080d115c0322b33b30e81fe0af1c62262a920f0602fc09b0f106607d25302d0753342831df36716208d1fb3612430b431d3c034f0bd2b80613ac1a62c62c40b00ed3710d439c1d20a103418a2e210e1cf3061080d52001c22a32882c206b1d835e3842e41dc3c82332411d40ac0630bb03c3271d133734221514c33a29011c3a12a82e321836e1863043a82ff1e738c09a08c2322bd1d50033c239d28f2d90921e936530d0b73670d706f3142310db02a11617b0b107b14817331215b3571843220971c23ca0b120f01605101231522f0220251e6),
   (153, 0x5532c18a2032410c71852e431605d07402318e30413209c0b933015f1300ce1c219f3073001e625533f0d728139c17709d2fc0963490810342cb0d339f0303b82af07a0442c30531170a30952f11bf0f42a23c034d1bd1571121a126029b36637b0b71aa24806812836831105e0b121d2b123027f08b30d15339b2ea0c93202a409518a2a31e50ff3842540670a017e19c28b1e027b01535114c2fe3bb2b237604218237719e2681940653ae17f14f35400a2973760540883112bf1462860530f514731a1043c60d710c01e1e408203c28f3be1d205d06b10009a0fb1501320ea00e0ee02f0cd2483bc34e0841e30af1b52530cf3cb1c30a70b43860e010e34f3d00152a90ab15927632b3a615e19b30f0183ba1f32f40cb3423470031c01a52023b80cc1d220f1e309c3891ff0a91981f91442691ca1fa27b08c27d1842d125f0de1530a137a0420973a51d10ed0101f014439d0800f008a3ac1ae11c31e37e3962491950db17e1e226838a05b02500037739321d2e12b53c41152ff2d21b61de12700c1e22e22000b73522c315531625119b11d1662a20821f10a62e10bb1402d434a11838423d2173762c115b05326826c0ea1553473973181da0a52460fc0f001b2be2a229937e, 0x1dc3612fe27a1d60bf04f2762643c232d2590872b235d10e18a2fc36b0442192293c821c11f0023a92c91072d732e24e3271de2881942cc17110330a00c1081e92cb2952b22543bb0ca16a1672883800852352430021ce2b13a71742fa23f22a33905b05b26a3ac09733323109228e3051f13bf38c1ec2de2322c40cf0a122201b28703a00804614e3073431b43270ae06500113d1b824d0b313c0100261872090bf3b00221741031d900b28e0e81e22781f12f33ad2902e41440a722238c3691f81ae0111402b52b61463330ee25518321c1b61e01752af1fa38e18e1e80b52a731c0871e717527d02c2fe01b27f0f00241961d03333030053ac31b2091bf1282d60e43221be14a3ad39c3550e91d527d1f73633673970461d52b305e17736f0480a633819b32b18038e2e52851620263752d72c10b52362f22d011f3601f508e2b90842ce09f16f15b15e1af1fd1590862252f02b408837130005a0780bf1620bc0103a902711d2861b226b30e2073630113b43b422004f2b52fa2e41260ea1571e025339303a03a3720120630da2102a10d908e2dd21f00e0461f13742e62b221210412d01703f3bc3821811ee2a32be19c1a20fc0412a41311f30b324426210b3a735e2bb2af241205)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked306 : Irreducible (OMA.S_oeis_a002893.g 306) :=
  irreducible_from_certificate 306 977 (by decide) (by norm_num) (by decide)
    (c := data306) (by decide +kernel)

private def data308 : Certificate :=
  [(28, 0x2862c21ec14911114815c2640001730a42052371fe1ac0fd0722421e40af1701191c504115a0bc1f61ae29207719c28c05f2991b716620f06303c13e00315d1f10da24529325a0861e028b1c804c21c16917a01e1dd1fe1870f729b18021a26b03f2f00a21240960b817919e2250df17d1290c021b0411441bf14b1711a224b12b0310550e41960592821ad03c02321a0ce20e1282eb0f71b11141ad1022330841d420003b1fa1cf2cd20e1e521f1480481a528a2720d509129306327b08a15205f00b1361bf2d00e211b08a20e2e91b80290ba08f0c32d72292cd0fe1cf1c513024c1d50af26410412e0d81ca22510a1242f11a40af2100672e31772221c62b623f0ea27601a27f29c26e18e02a1dc1f526009d14b0382402df16622309b0ce2342c71e80b409323d0b816118106f00312c1411a72ad07415010101418f00a0332372b924f1f60af07e14819f24006d13d00021b2d623621d22c1160352360a113116c1ec23c23b22b1eb0420de00d0cd1562621fb22e1b704d1532be2da2070ab06613510820626100b20817a06507408c1fd2b72291800ca21820a2200081e22600b21211c223928622009c01f02a2290cd1040412da1111522870aa1a213c1292041230350c20321d2288, 0x1fb2d80541eb12e27f2ec1af0fa12c24a0eb17d1ef15d0b90142790ba19e2531092232bd28c0592e61fc0bb0100d607a08b28a1d916f1ec0830f401518e19717f00c0cf06811d1f419e0d52f607d1be0731510132b91900482b20091422780711192832d31b102c2a421e09f01d0460fc2df0d623617c13a2a118008a15207122018f0901411e41cb25802f03a10f1190e42cb22913e1311b215d19a0e41b50e62290791251d717f2440c01e01511480cd0d60670da29d0cb2810440eb1541321bb2d82991200ac19019e05d06902400f0911fe23e0f52ec2252a82f707b24c04b1e30b70e21320a709b29a0772811172d81122c70d728f18f1c310c1ad05c2342f00d106b2c317f0292ec10c1670b423815f00c1a71b301f17a0ad0ea00c0831611ef1ea0cd18629a04d09d0ba2611be2931b41b92e514c03909e0692920e125d28119008222d20b1ee1d901525c2eb1081ea02c0c114409d1ab29f08724d0842190862b91002db05c08a16206315017409517129006822b1dd0420780071720c61821901321080081b62512d324c1060ae2b01692cc24f2810e509108a18203d18f0231441871ce08b0710120551ea2971702cb1c911f27509c1fe28d1541472091d010902212a2c81800d416b),
   (44, 0x22728c0872dd17c23a0170900d011503414d02728c1bb2910dc25b2181d50e12e516824205a24215422f2c224c1501351f41e12d209817929410513518104503119c00008727325c18e0b21d61b61ca2901f101f27c1301e901a15e1cb0981501d004727910114327100d2ae1811fb1bd1eb0021472a71580372eb0f409d1ad1712462502e02761e51c30da2bb04501806e2691741b10a911f10e1c21e61b618e15c0c10322f12e22d301d1cb0190952621161380471902292ed22c1512f701d1af1f20d21790af2f40d71a227c1f72de0b512d0190f60631b825720e16801021503e1531961fc2261a61cf0fa21d05b27e02c2670831a115b21b29323105c0d61a717409004b0d001c0ee1c22df2bb21a03512c2c20ff1860e41d20110711fb2df03e2f424c1271b51071c20c90d21ba06b1691ad0bd0161332be0690852032bf1b027918b1122322800840192d02652a50560892be2302cd0af0d12622aa0901502e41ac0f21c126f17d25028e08f28b2c70870f315e18a22f00f22b0af2810c11ab2452641f503a1e113b11009d1fd0d21bd1ea24523514226f1881e11e70f60d603e0581fb1b71d727716b1db1af2d823b0b71c619d0a80431270e91802a81352ed17107a1070822f4023, 0x2b223a0e214b2780491b50df0a22492f81e20ef06a1241d626c0c328c1e81822a70dd2bc0081610792ae0a821e2ba28a02b06008310d22307209805929a2cc16617419524809800008d2dd0bb1842c800e1ae2c41ea24d1dd2902d61cc2a12a52a12191412771352b812a1090890942d71c80781142790f30b10b72220c90531112a40fd2542c30d601a2692ae0a31aa0ce2b62301c81db2a12051ba2c82aa1931bc23a2f21d507e2822ed0d00670ce0cf10a0b12ea1302de2352802131982c20a62980a914b0502322ce15b1ff1702ea0741ad28c0b608e2d429d19806120812213613418807b0c512f2560d712313f1721692032d522d0550811bd1761c907c11e2a61b925e1fe0ed24110a2df2ce0642672c020e23b12b24c23d14007b03819a0592281832240311f81cf2d91510a925f0061870fb23a2b71d609515c2292f614f00207829412e20a1d308f1d41dd29c1e10eb2391390f51830790e70a30190792f012028c2661042d811309b19f0931e113e14c0f00e408f1812db19313e29d2ee28a15706d20f1d21f502d2252f22112531c20f819d2211f11dd0420552cb1e710a1232f423c2e22761312101811eb29a0550ef1a902325c2ba2c307c0c22a527a15909f2ee25f1bf2962e9),
   (154, 0x7017814229d2530812002ea1e82131840e82131f610a2451da0741b12e20730f11282070e80fc2731f82d327f13d29917d1d522e03a10f0cd2b30751bd1a119416c1360842450330e801604c13c0ea15c2f52882a30982b50d82670ae20d0862a720d2c20db2661b719c15f0aa2751e80a91fa1ed28c19922e2720171be08c1a10e22b21530051101481981bd1122f72902992091d811628104925714519213427c2262912642d21921df18523b18228628e07a05015902513f12a0790fd17a2980a805301612e07d0af2462a42e121e2cf14a27a15a2a716c2150640f301c1f31992841062d52cb24f20f1062181b506b16500121c0fd15315f10020c1b62d81b00941601d61ba1e800c12911e01a15010212e0a31dd19a1ce24324a19703d2e123b1f10cb1952ae0250a301425c2a700d0f927b1141460671b11340162492302031f20eb16d19707b24f0f80c21001b21a12372a50790220a92882e412220a1c101a12423124d1f10cd0840be29e21c11112f05e03320612118c29a25d2da09c05412902d17a0a62960981b624721c2e52311e921c04f1cd29e04e2ca24918902111511c08f1f71fc08520b1d10f90892e12921cc23d1690e71902992f226a19822d17f0ec1482050de10e, 0x1542200ee1721030c81f61b606d1770631d51dd1fb16307f2192aa2082e11d01671b823e2151631a31382cd2691be2ec08d14e1af1d90260a71d90f824d0811321441a12402a228a0962e027f1750232752322d005b1f52ab1402492131b42b91a419505b0982e32820ae0360df0c00c62c62f805a1c829b2271d20462e80d913309c0721761c01df1c025818500528f0af20211e20d1e40182631e014b1ce0df1681b40511961662aa0fa1bc14211c1f01a42db13b14d16427819f16108f1b101620c1ff16806a03300401f2740320a91420c826d14e1592ab09614f25f1e30f51842810de27424b03a07326f25a09805a09916f1d70fe1d52bb2ce14322d2470e11ec23407203214801c1d52ea12f16f2ba2dd1d50261050a10fe1ad2031e41392e92e328c1372e30c51752de0ca20222f21b0e52c10dc2250c71b80cc0ee0ad0971e11fd2662242741d42af17b2aa17f03f07d1002b201022e0910bd1ad0ce0702710b427d2962f21b52f00d41df24d19d1131ad2822a62100480fb0561130a202e0ca1422c52a80e628825a0f41d119507606b1f618801e19217f08822314a29814029d0712ae2411d616722213a0cd0f425f1aa2832f504417517a00c2711710642461f80bd16724f1cd178)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked308 : Irreducible (OMA.S_oeis_a002893.g 308) :=
  irreducible_from_certificate 308 761 (by decide) (by norm_num) (by decide)
    (c := data308) (by decide +kernel)

private def data310 : Certificate :=
  [(10, 0x1a61b91cc0183ce2981931b519b4982452ec3b31bf4332c01ab0c51782e63cc4942ce3cf0ff39f0c70ae4863e708137d3e44371a61383291100f934910c09e26f35a0e80ee3960fe10443511e0e822e39a2541020fa1f92582341611d104706b04449438107f21d2352f738004505428d0cb48d46639e3370c438b36b38a37510412529522c2242c20aa2dd2c61a93cb0514303f33111a13ac3c40a743c2f102900233c45415445205a0960ef01f1b931e42a3e53a140343212a0c44572dd0d92272ce15944d3fe2c24134992291b623022013f07f2443b010a27339b16326c0520a32d932f2180200431d501a12e38947e07d36842433c4442b43511882330b12c414226b01529115b3b94643503fa25f1853c70574342bc4602c901328118348d3e631147f29f3662ec0954073fe0db1d91aa26f41904b25c13425c14f08a27e28f38910c3dc2273af10515308e4502b604d32237c1b141f10703c1cf09c05327608428817105b3ba34d49d05f2ee0360ee15703146a25345027544b01449a23d16834d23901538713637f0e209e3984002ab11f00201514b3e00db1f03d110c19a22548c05005431715047003917a3c547320d41217d2781c72650b416245613f46519218d0d33424303ce3b135e, 0x3804113cb2420313483e30790d530a2980261c601126e0f31ee1ba28e3892c32b53bb30f12116f27c15641d1d342c3031e53dd3191ea41411f07f0ff03329d1eb1873db2dd2e437635003032b1c43202740ff38544b0c225a17f2b319d0d93ec0900011a734a4532571f90813bf02a20342f34234c3571ea08003d25d35a1f13173221421752bf27b0e715f2bb12706f1e72ca02f16e0ea15807330640730909e3f719d3a71133bc2090d40552430aa05329610d2d32942610194911af0f20c744a36404011e48c2031460e83f22f727508135924f4642482ba2452dc35d25e1a92561753652da0db4421d13e333037e1903c33004240ac3b72e738129019f08c2e21db2fd0ab2070ca3690064552e425c0ee19917d2de3e14522fe3c500031836c1422df46202d22d17138e00537b0f51e32491f80f605d2e633e3dc0a535510121620842e4301c12121f515f31b3010281222340662fa12d34225b1140f92b006028a09d1c01154404023e601c0a42230960b137d00d0923631571963ab09c4100c81303d23c817314b3fe0581a32640041b52540060f34740cf48a20b1da27333612420437f21838d0232d60f703f2fb43d29823b47e07249101c02e16600e23d0d800627107d20334a08544d3a9031),
   (62, 0x13922e0cd02d1094a22b30a143821b2f434a31d1e63f31172af3e031f10c0c61982e942009345716828e1e032217a44323613d12e0a50f61bd1723b10be43947925145c35a29e06201509f03a17407b06126626225927a20b2d22a00292132900464264770c91fa09429f0951f71eb4334481981560b11a73d22b43b925e3920d100341e0232b525d0334043a90f446d17e0a72b519529c0df4262141840ad13a38631b26e3410d218b15d1781fa07104e0420713db04d0b524a00c07639914028307040128c2a139605f22a0a441142f08745f3b20924361104542200223eb0a90080671f225f0cf2d72df0b42be05f39e34431b0592b143a1e93f03fa1db44517e02312f1a33fa37d11603e3970071f533e4552232eb2d434640026f0190862492ba42210325b0e625627a4294843080330e945202930809d1110e225b0a843c00445229115632228e2a30014250a80d00940ea40017f20e42d0940ab2e435923a06c3d802437f0c013d2b40b027d1a90780b90163a549520c2e53fb13a22f46428a3394104912d02ae2a43a43642ef38b25d0c84192ea46311526201f1fd46e0fb2b830b3dc29b24b02032621637b0510120232151dc3b00a519e2b72c70b831629515f0f034111248c3ce1ba15f, 0x16603501c42d01e40f38944b18c0b339e2280d929e2b221e1f52c327419e0eb1e42e52b410c41a4600101da2a52d42533883393713750f73fb36136527a08943c0ee0291972682b721c3953d342032c3970502f02090463123b11420861cc16c18306708a0bc2764292d61fd47610f0cb28f1ad08318a16749322722116538c1474762790771de3bf04f14a46d1dc13d02428a42244e0a215723f2b01ac27336428b00502f2ce1c62c52830b343934d3c200046413a03c29d41a0560f500c4500c716429216342640c3bc0761731c11cd12734541c26a24f2381e815628a1571dd3cf14332734d3d13db36129d1c129526d1a12363654950903c53d606c3b605e2360ea31739a1430bd0c947005016a2212b916d27d0bf18c18939807d28317d16f3b406602b36c2551de3151ea2153bc25436f1c12fd38910718f1b408e07f0cd26125511a23e2a90ae3b63810d446030d0a922538e23e0580791901692682910081ef18838c49c1a63a22691e218437732a4672cc14d0a12263f20a24890c81cd1f30ad1972fe03b39a0970e43a201a27b33744f22023d19626704a21120918647e3f54243e92494992021f916b0fd2ab3d11b402c4a22f912f20a0fd0fd2cf4513bc1c103020331a25d17140241f02d),
   (155, 0x4412ba17d2440330b415f2463233d247c2994791f42ea2bc45849c3cb28921d13904b1bb2b70303af2b22d31c53853672541bd3343bd24d21134c20100438909b17822640215238202023c30018939149f42f3bf36509007505e2d93bf2a21d944635407845a41d14d3f801717d45507f32d4870ac1eb2b803f39a2ba1c730334011d21b1050d21d80af3534110d54660d130c48304d3820773a948a09a14d0fe4262bd3104652fc1922c748e35811a2e114d29e15f29f2b44193ce1b20941420ba1d44a146f08538e39936334e28c2890f433204238f28814d1f83ba09f3fd14c0bf31d4701911bc17e49731c1a20f607b3ae3a632f29d2ff2a33c40ef3313093113d53af2aa27f06a35b16824f3cd39f3c23ac2b72e443336c15c3cc4062a40f92801241f005f1e01640281571a109d3ac32024c30a47c45f0ca1d43a10141db3be32f28626f0630c537b1bb10a2c526939c10509f4731ec19b3c438d0b82de1672781df06e16c3270ee0202ee40436d13a44d2e815d1282d842a31309c08040129911d2fd0f11253b52e732c2f148032a3483e92ef3d43751161cc4862ed0603763f12261cb3531822b72222d52f131b1ee25d0cd1d00071763ae0541182011303c93a62b326b3ac2380d8285025, 0x43107e24118f3a32be1290d73aa0e32113290111a00c12b60f91992ce3454760421bd36023600b1d62321f50523de0032b930a3110f73ce1323fa33e0e02f246d1b431207215f4964570772383dd4551d90e712f16508a3a630734e1f346b3bb1913c14622233da42403c44213516826d1bb3bc1832174431d531e4911474a00de38732b15502d2bc3aa44f4422c736c19a2a71811981cd2640794143dd15736d1910e947a27e4681863a20620590b929d3e13c43fc2643503590dd08239c10b07609a1a900203a1880ea43a3a30cd10741422c1fb19f0071093a92b10660a011813b1340f803c3f528e07e2c10ec2d416f18f1c643f3711e520a3fa45a0bd3fc2f117416627442a32912e26520d40e19546509605a0051b626c2852a141a0d02c54860802ec22549310b3f90283ae04146710141a4051ae27624126e23d0a71d02ec08d3d113b2872a242b2513b11d828d1c936c38c0791ff43e42333710e41a4520380493fd1a046908e07d2d038d38d14120d4844870620730a53f507c0a00fc3c21d90e23c716d25747904822903d27d25d3502a920926d2472600f30681281ef36708943703a1c340209506028439a07d0082fa29d11749509f3390fc00a2af16c0783aa1f924245c3ea0d433643f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked310 : Irreducible (OMA.S_oeis_a002893.g 310) :=
  irreducible_from_certificate 310 1187 (by decide) (by norm_num) (by decide)
    (c := data310) (by decide +kernel)

private def data312 : Certificate :=
  [(24, 0x2e62b928d07120f2540f44451551d11a838f09e3d81c43e52514102ae05e30e17711b3443a00972ee35508943c17e20642f3153ad2ad28e47334b09d2bb05e2c01d625730a11f1bc2bc37e12f45c11f1e01291fc0752342bd24b08521f1041682301001e80501012b61883d015c4210071e036b12f0700963b53191610f201903b4243b63d80233b62040951320d63690d82a04182e31e133942e0472a622f43a3431aa2542132720941c62fd2493923bf0dd3c528f4841433e30951662480c641346a2e51020981cd2fa1950493fb3b13a515f0a91882af2b423005407729121305706500633e1f80b609c34d2c33670d23d11801f32c00f801c32041e46329e3650800a50532a12070cd2750ef15e1d528a3924871861922653873fc02d20919640a4820f710d3c24662b53f546e0a81143564391d538303206d2281a018d42743010812732d25924b05d2872804443c722b3b21f31b216402f0e414e1ed30f36042312f4790362dc0c70f04381951c131b2d947337046809b27b2a53373410ce0ff3463d93bb2233451293ac3162b928a3f641c4920502a01f433f14523d1e600c0cb2772fc16325c3fe0a60140053081fe2881a43a01eb2380691234522e228f2270442443d418210e2fd1311d81b1, 0x1642f41cc10429031144440f1f73250960063913eb0b429c1620da2be1ca4014683f12b03060de0e530c4380961c60f93741ff43c10109527542c2ed22031a47c1930a53a53ec25b2e213f19336235331031622d02e14e35441f2c42883ea0251fe2d732e45a3e330100d2172f907c3d92300a10b147a47d29d46746602a20f3c534301415b44216f42f42e39a02e0143e332814e39d3273114820f600b3c710700711f0e306f36d28a14224f0d607831c00a0e13f247d11d27a47a3f63ac1332110761f73611b71be2b434608a20e45e22c44d2de24c25842439e09f1e10dc06a3e30103b908f1941f11fc39638327900e3a43fd10a22b2632713b21701c61de1c12613700783ee43d3770673e91892f41a70b242f3d63f735e1e112a35f3553b412911f2ed2153fc03727721545015e2de4702e20d909c1be2180bd0dd1580ea0da2eb4232571db45c0f519d23b02718a43d2a006203e4181e240426242a3661731f10062194583e81df0d30ce1590e747f2f648d1342b22963b636e3df2322130d60164632a93dc1181310140031c83bf1510e005337c1ae3981063534980a04390503740cd0a634942630141f0c814e20547903542012638b0bd36e49023e1a329e0253f00691b42f84112450ec23d143),
   (104, 0x3e71973af2d837817822d3b91ce3612153702870e53353e613f3cf11f1a140d32147722435c28b3f31fc41a06121c04e36d35105439141f2c226c1963c92e02fa2ca0922bf1ad2812fd0451842230663b819f1c618c0943bf3e145a35040e38824d37d00b12404d28b22e24c20137033612715730931b43627b00c42b3592f80153e63922133d73314510be3413760f40f81f13f12613a117c02b19414d48d33024e06512b14e1844894304831032572b82042a503e2d34594040cc2331fe2d92bc1641c308437838336530b18502006f0bf43210b2ea36a06a13e28924b1961cd1832a40211e80e719134946f21414937335d3e21731b100347b3300141c30cd1f42a71da46b0131c94262d525b2f414929044f2e81cc1820872dd1d819e30d2791213591d221b25408b37c1120ac14530b3993e53fd0a50bc18e04d49b30b0b01f61941fd3442293ee0ec2e926817d02a47c2b93b62c518121628740518b0943df49624d15232705e46a4174560c111c22f48d1273ad3033633c53ef1d82c70c33a748b3b11b01d434048047d13f31d1db03e4501ab3272e00fd10d0c823e31c44a01e04b35a0603e51700b10614933ff3132220b92270a441106304b2384463c62012550a214e1ea3761173f8436050248, 0x3202af23b15524519833329d35a09a2a922837d43a23f1e13751a51562b62c13353fe3fe2083e818f4381df4631393e50b93a129d19e1a72e721d16303f33217c4760e60424144640020be1673cd28a45828b2800a72421bb31b2152ea20c23940104520d2941ad1e82b60b127e40a2f72492930aa3d23fe1ee09f24c33b40b2980801cf02e1a61021b51f542d25c1462c73a80a44493471f11dc31b29f2a715e3114040f515a4692043da2b300220319a21a47c17c33347338a3e12e619e1963bb3f21833562722dd0843d223436d1c03ee3f123a3ed0f53d636c1b938c2f20f015d2fb19036d1e546d2b64121300d94514672ac44743741b46631103f2c938b14520b43c3c122a1e828735b0b24191c70aa4042b406a07330f44811f23d0f345f3713493bb0d33b640d33f25b3eb2ae1902f11a30940b41f51ae0a70bd2041fb22809030a0e937717e22e46a33245445a03e48405e1361901163a82813940e806323848535712a43437f2371dd3290990180dd25a4713f121608933c2301f92a53fc1ad37f14327342f0184993092bd07838832118127b1182f108d1073fa2aa08539308c3ed37a3001ce19900810a36404c2973822e10120c642913538c1043ba11345c3c51943140c03993e52b50f50852df),
   (156, 0x39011145f25d12c0830e33dc09e31d35c07a1d440806d2c31861a136821d2850271401322d829020e48c34431511731847403d2b50c612e2fd2d33990fb2b635f3c91250533343073ca2022d30323a43670b517b0ea30a3292a116704f36915425a46603e3b23ff2641fb36c0640bc28047643a13b0df4902f50003403ba19f4990630fe3d51624120e61a43304082592c91e930728317c3723071cf1692f02051890250b91d841118d1f50c143938b2c936207033f40b2d338c05006734314e23e0770d41bb20245a3751550d90f632d17d06a39144508c05633c01f20711311e0e435017d24210a0963151374370eb30e16010e3e42603a326445c45f43b2d83d33a92124201233923350d93ac44a31412326814426b00a22e08937421c3123f342c43c3a124d3b300e06e2674624363c83101553a23c53ed45e27e3b00450cb25022735b2e31dd0550ce0f42923203b23031a70860e306b01b4452611314594201353d903a29931933535b2b632a0e136932b1621633c404b46020f3112032512ba1b441114b2b92b70c117126d1974313f311c2883e31b64343c746501722e36f13b2be3b60993e64072b82ce40d1730ab05b1f400237942f1e511e2bc3ab3ee30133d0ea0b527e17634320745f278355, 0xc41ce16c33039405a26a02f04d00a39b26c3660df0560723091a924a1be25308626f1040c30271064373c010c2cc43726d05846f3470d21411de2d428219c0712663c50bb39f4853b424d18945f2d02181fb1bb3ff0c04304840bd1e30dc17606533f1fd0522ee16319e05028a35a28d17939e07819622948d3f33c00161c924036f0540d60ed46d1082d01c309e1144543841731772ae0c42542723033f346c0734501ff47221247348a13426b0f00fb20438a08420c0201b313028a0d424f1e333e4423bf39a2fd10d1190791ba33f1244691b632439932f0580f442430e40647b35b0f70d43b92291e41d225820121b3bc1180a53ff4242733582651ff0a42563bc1bd0f02541940d82b744a3e83594771910321c120529532715430033a35a46712216319c30e4593273623f527e3574192b14502702ae3f538e2322d71e713a1b61a42762a908009c1594370e711611716532110c2be1a901d43735247c22640f0e32d50bb47d16438403c0961c404038a00f0e63dd2a446222916345034f2183c222d4332123b63c24564203e231c3c73c609703136140b26e3002c62f93d83d40b342c37a0f330f1a423721430927c21d1322850371270b136806a40102a2182ce0222530c62be0f61ff18011d01a028)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked312 : Irreducible (OMA.S_oeis_a002893.g 312) :=
  irreducible_from_certificate 312 1181 (by decide) (by norm_num) (by decide)
    (c := data312) (by decide +kernel)

end SunFinite

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hbound hprimePower hdouble hlist
  interval_cases n
  · exact SunFinite.checked306
  · exact (hprimePower 307 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked308
  · exact (hlist (by decide)).elim
  · exact SunFinite.checked310
  · exact (hprimePower 311 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked312
  · exact (hprimePower 313 0 (by norm_num) (by norm_num)).elim
