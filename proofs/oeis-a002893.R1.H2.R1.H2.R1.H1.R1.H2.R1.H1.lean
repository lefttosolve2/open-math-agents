import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Degrees 159..176 of Sun's g_n by mod-p Rabin irreducibility certificates.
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

private def data159 : Certificate :=
  [(3, 0x1560ca17e0d00d901013a1290221970360841b40f90540dd0b80231850331990d20c619d12600c0bf0e70f318d0481910fa1541910d601e0260351470cd1091761690810801a31a50de02500508a0ae07205f14f0cf0f805310b0690e90530f21251170bf03a01007a0030a815301a1b817c1b802d1170601a50a01380071b413f04f0d51431bb0150c80b301103317d0720d30f800300e0dd0861ae12712b0ef0b70ce1221bd19209614004511f0a107013b1311261371b113404418d03411d16d19504604c0f60af0fc17d0200c10c01b407b1370750f316c1670fc17514612a15a07c11d06a08105115708d, 0x1440ed16512b0b217f1af0fc1a806d00b1730a101f0bd13a17f1b517a0630a50ea1241201160d401f1461570b718512f0ee18f05113508b0ad1ad1070000210bb1ae1110460d910010b1a30300831310430d517a0c201a0dc0db15719809612207716c00219e1be0951a305817706809b1710d00950db09e06d1280c31bd19b0ba18c13806905b0281691710c21331870ec0f017d17b1241a009803400c18e01c15118715d0e512d0070280e509b10e02617315d14c11c0f808509918e12c0af1720c703119a0620000281b40da17e17012a10a0021401121270ed1be05e0b714315f16d0cb1a606c0ee05505911c),
   (53, 0x2304618f0f205a0680f510e0b502d0fe18f12417a00a03e01e13d19a0010cc0ed1601b20501801151bc1210fe10a0b31af17e00d06215c01812e11014f08300412e04809c0c71740b913b12913f04f0ea04205b05719617a09217a0bd06701111609a02d1990350eb1c01701280651600840f90c218a0311471b014b1b313c13501a17701204f01e02a13f03613516e15d05207513806b0670870a31ac0f10d51b60881391ac01f10104b06c0420ed1500d21b80250c00930fe18f1410a30b40db1bd07d18e0a41500cc1040ca0c416203111d0130b502d11d0a20141a11410de03019c0920b30e500410c124, 0xf61311591b603f1b90a407d18d0c10721bf0e41100b20300c90380c912d1730420001330e70e609c19408f0040461010b317900d1a405514e06d0610eb02618813a02e05c0650c81ac13b0460501360fb18116a0070f60f50f316c04c0ac1800570ed09615f16c14a0780a512f10d0f916d0b60c812c1870a21bb12d1b10b110d0190d21670871be16513d0811bb0eb1b30b30400851320fe04d0630ff1790881bf0ee1b60bb1491ac0dc11516514710316808f1af1850030250a80f60c61a50b101006e0c805101f0d103104708b19207d14403d15f0630b205f05708e05d0e11730e517719b0371c006c14a041)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked159 : Irreducible (OMA.S_oeis_a002893.g 159) :=
  irreducible_from_certificate 159 449 (by decide) (by norm_num) (by decide)
    (c := data159) (by decide +kernel)

private def data160 : Certificate :=
  [(32, 0x45033a3ff0b23ee05b0f51660dc0c113210226c00b15110405704404608311426107215c2591bd0c32ce2cf1a324519a07539918a2c21383d21f40d32a72cb3f414006c2bb13516704a28202c03f00934d3643680b22e73c70c52792fe37c31d3302231ee3220ad40100138313a3370bf39e10215b2062cd2991c201c04726a0d329729a3410f32101bb3392d026341b44b36c07f08705837244b4072a420c1e337010c1b50573881913d731331c42f2b90db1872c444c2be40323a3572eb0410053b52bd2d70c543115b09125b24712327736730232542f21305a3ab3b72163232c42cf28730b1001781943e10da, 0x6e2ad2ea1a83db3a70293770252701010ee13143324912040b2003b92043922090d805441528a2bb36325c23141a2ed25c2a917c0da07320a2ce1722ac33500228f0771e424a2790ee4140df38a1fb4350872a33a12e71ed3b23930150ab1a424325407a0fc34a44d44d1e22c006a32b29f3cd1f22311f01f91cd1ae2b325638811c1e83e800c33c02a3a93c736b1322193ba04b31903b10a01613c18503a3c319e0851322d10232021591d81f412b2ff3582d33881cf0b614002e4181411b902c21a1492ba20123403522b11b3a83aa20208802206133029c39731705a2cb15b28911220b2333370dc1c415d296439),
   (80, 0x19b1ce3f906e15a08f3c338a0c71b310128735405e3993c93a50ae37b4400ed1c32e22971172c825a1592dd18822e0472c503b2f71e50e43c32722073af25b39b18c06b1c940608b02d2733ac1da1120d835013412c2241591aa2e60a829711c39e21b2bf0e40592fb0382f040a4150160b209b3903b04241a32423ee41f08f3a83aa1851172480b226f2363851530f10f50953003b83d844941a2172dc0560d53de3a02e52561d832243603b03012c1eb0ff1f10141b40da0413630283a12542fb26a23239912035d0832bf12e0cc3200e41cd2722cc33f1f800d3bf0db10724a0e93443e00dc23d04528e2f83f5, 0x1425d0e22490810440ad44e2eb0a33fc3bd1ab3341c60db3f13d71b632b3ad13c0563b00e510540f0742cc40b1073493a21d101f32d4412280393672023200fb4133941270fd2113681dd3a303402b1b63893981bf1b63640682c30ea2360572220900960a61a03b61dd26f0322a232303231914f34510443739d1c82e93a44421774393520eb14a23614e0521b21220b73dd0673053253f22254280430e914c16c36730a3ee32e20e2a73802761ea3c424b23512b2fa0e034a21143b3273a11f23af01217d2d71973a70f323916e39e3421f840c3f93ce2d30943ee30d2371ee0af4272071913210a20c02ac3da3ee)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked160 : Irreducible (OMA.S_oeis_a002893.g 160) :=
  irreducible_from_certificate 160 1109 (by decide) (by norm_num) (by decide)
    (c := data160) (by decide +kernel)

private def data161 : Certificate :=
  [(7, 0x49a2552412cf2d143d41123e2d54012642aa1f92821a513b2fd0c50c940d43618b3570fd2a53da42725308748e24020520232415928131c3350ab0d740706e12420e1343393c540a4c14163e225827842f3244581ab0c43113b54c01a51fe0ee0b825d1351074a745921107c3952651774072b42fe2151d521904b17e4563271090ae08846f2d24c30d110f3111e93a335b3863ab1f122a4234010d74512fe1d83660612880ab0150ea32d13412c0d746846e49847b2b828d1aa30504a00937312445d3404bd0db0873c705e2471dd32b4252a700224a23f3681414a50be40a2c228a2291a70a240e15121718333b3cc, 0x22811d2d24240040522120b44673211384c12773723254290292373fd3dd1c826134940f13d10612326c31f22c20d21207445540d13d3a53f33d339015421a1fc2d03b23342923b610619f4bd45d25602d0ba1003522cc08c3d625002046a1711fd28c0a548141f0ec15a4434870d338b0a342533c0921b025c2803a62252b53b205a0a936f38e1d72512c40362cf2892413a529a2213080fc1a01f20c31aa02b06b4ab3ea31045b3db18d4a328a37001b4170ab3233ec32b0a72024203ea0f22cf37807737d07037749b0ad22d11221c24430d4b23631ac1f02e939d1c514b3081be17a02a0500aa0090e31213c92924c1),
   (23, 0x43a2ed1191fe1ec16e41e20447e25438941943635613c2a22963ae14d0a700126635a0723560274424a344134e3ce3c93104451383e605f4004051ca4682042002844ca31a0fb1e42df0e23041e22471dc32e33634810b1343a30ff4c80b30792cc26028042b08148916b2923af4000cb05943d3a62922b21091563982751a201849d2860270fe30e29c35b20920d0492eb09e0762be2af0da12727b34122e30833013018a0f921b0e82aa38337c0e202d1d945926f2f028901b07b3fb25e2b213f4611aa0fa1273fe3350e80242e24c61132f947420b3e20c41650a347f15337428e36b4194892384c442f17e20718a, 0x38d4ab4261534c31441e615f31b13507101e0c128e4541cc4261fa1670aa21f32a3b811f10928d2fc1b125b24f17e47737309a17448f2df2de26821926d2431ad2a839e36f0b149c3463f840725d2a803b4702741c61a141d47f0bb0da38b12918c20836f3fe0930162053e42ec4b017c3fd0081d019f3e349419928c2890cc4b71314511f50a830e1a503a43c0a21d80563a411b24d0bc24020b4773273af05410e1503321f61d20b62a20ab3c032722e42a28425a1f54931733cb0b502f3ca0631b80d40d33d81df45d4632640f01591d30c524d2914880053fb35236b3230800b22c119613907c09109333908a0d838a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked161 : Irreducible (OMA.S_oeis_a002893.g 161) :=
  irreducible_from_certificate 161 1231 (by decide) (by norm_num) (by decide)
    (c := data161) (by decide +kernel)

private def data162 : Certificate :=
  [(54, 0x2b08704522a2662cf1bc37920718e27b1523470bc1991ed2ad10f2ff4b328540713735807925f4a90e70423791090950f530835824f4ed4200714e13e811e00452a4214d91085071185042e72043a03f251b1bf19d40624d0720c53763383991e22cc1184f824917a3272d94ac3e41573680931a92252db36228049c3751144a040437f1eb3955160ca51b50a1c03a731f0442e04334421ac0f803430b4ee3620d748b1f73955234d000736f1422210fa21b45011f54938d2452152b629e0641d033023c40718d33b2c40d839f28b05438c45125642b14c1a62d00c803641d32300b27e0cb30d4b32583421352de3fe360, 0x16923c51a07512508910022d4aa2b231a2882071ae43b1393a704732c40d3b30eb5180381e442e28c24925820a16c0f10bd2a13195442a11874a901f1bb3224b70ca0d51fa3c43673e010637806749546a13a21f1534553e60981ff45931c09955217221a51c4c60812c50121140d52ef5154853ed1d72304004d03aa48752f4b826b1e91632491424e948b3e95283c60443fe45423a22d2c82ca2404f533d22f14f4661d439e2ea4cd1111fa4a54212ce20542b4c91c14f43b937d4b64fe1833463b10502a445608f3c24b104b1c70a41c233a1813bf01639f4103120914fe4ee17340025101121414524638a25940829f0a3),
   (81, 0x34d1c74a04093b123e02314217b1bf3a940402d06925e1a82672c81c80100734c93824a50b023312d11252a4a23ba4e12ae5454934a15253165123140f914718207522222e4002bf0af54525d10704a34c3104a31a63de5141a33a525f28d3961730aa21f3c03841b616346a4892653ed0a44e429620933e37815d1242364781cb1384b025454417a3b23c13af24d3d616a1bb26441e10b25e06651f35822a50a23f3425344e715943f3864573b34ac50930d1944433903ba1423ab01e3e63e43f03f24f31361184362060044793ff4140af3fa5040515100210220c23261163811f515e20a26e0a13d91d12f43954682c8, 0x20600313617642947f1b82710aa1780d21c32721385170312d44f431b2160a81872cc22e1e83c12ca45b32a27a26146c2da0890f83e23ad09f0b73852653bc31033734029741716f23217439340945807006e3ca5143be01f21746106f0e615b21702a5190c323e2772d136907b3ff37a3a64ee0ea32233e0493ef07b1b836f07a53f0ec13b2f223b1b731801c1de3ee53b0af0370eb05a4ca04907d4ba18208b3242880013933ca2ab5590684a709537b1292212d530116436126300f22a4813635333883694862783ac3d041c0da1ae38e50400406c3521210a81d203c22c06d00f2013a50e323939120110a4934c342525f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked162 : Irreducible (OMA.S_oeis_a002893.g 162) :=
  irreducible_from_certificate 162 1373 (by decide) (by norm_num) (by decide)
    (c := data162) (by decide +kernel)

private def data164 : Certificate :=
  [(4, 0x90d53348586e50b2a358a32f5d115e21f6416eaaaea461e95418c91a23f88214650a50591b544f1681aa5008ce3273637bc75f274365460554ab4063a545d83c0a388254048929dc80f48c5d282e2b59743489b652c4b445680a1ef1fd43fa3573b519ac8917aa472ba5522e1f33ec73f9df87e3403177661680100dd8fc71f5081260c42df99b9bc03f7094829ce6a25d55f80a8a814ce305803848036a0d1042a27d26c28869e49034636939f23f66c263d3073d4a1035561b5f1a8975e1579ef0f05c771282b18e68825814026b98550f9af8be71c27da6a22405a119295558867a3123ba0285f35c21569e1d10ed732199a4e, 0x94478a3435ee9f63279b761d4fa54e6fe58b41275140a33a9a4602ab49c9a20517a735ef07b4d0084144a3452914e49074603f2200a66793695b52056af7b44de90b11a4d52a79f73d22577cf6ad9fa4931c8a583e88bf9779cb03c0c93462914a972883c7c913d5ba3993589082f19891d041d36299a69d00d6397828b04c944517355d4a7a894e03740621c94fa1c10628ac3267569688f33e64b272976c60ca5b84403a93964d5a8acc4b1847883a6e59b6bc66a0a171382b42a7752018e0620abd48f68a63865284b7db4034972fe1ef74e17a3761b51cc2337305ce9bd12107601fa0c2e12d774f5380a774e74f08720f134041),
   (82, 0x3cf14034873531873201490a1a75407ea5848f85a240a93518b77f97c7447bf49e39a2d304243771b2bb12119b8c593c2a52655a01b939850d170665a9e6dc7a950e9ba05562380736309e22a5a42282b51bb6d63576218bd40308b79441a0997b94819b53f061252ba6497c9cc6bc51199ea417e26c0568ab736a67f38c98377e72b24f4a46945c92e380e41884a975a5d6847479c87ea76d6241a463436e1d318c5c66fe4cc04a1fb97b9798204ada2b11a3b8a3ca1f1216990d351dabc8370611c46ca2672aa8ca99f57c18940393a5c83802b40366b750355102b4bf6ed32415443858b0246e062d0578385dc0e542594e1ff, 0x8c060a05e24c4790348943ab2e470b2cb4878bf5270464a23ddaaa46939a47e9393f93d841405ca833b93d88017d3a8812436671307327d5e61d621a31845910427d3e9a0d42818f5d894d9326de5584067542a97865ca7b409f31f27ea218eba517855733fea0736638e7745af8a983e23363992f0527e25d49d31032a344b1192b66cb90b1fb1f01771be96847c7ce4cc6b91b28a96b42fd81077ba296eda3fa76a073065dc96ca478b33bb2cf82e30a6c91a663790d65a0ec16f4a65dc9d92ec2620ac6b3a962d546a3cf49f8382bc7f89a75e580d7e73feabc36e0725642e88c14ef2196cc8152328b7a207550b13b67d84fa125)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked164 : Irreducible (OMA.S_oeis_a002893.g 164) :=
  irreducible_from_certificate 164 2767 (by decide) (by norm_num) (by decide)
    (c := data164) (by decide +kernel)

private def data165 : Certificate :=
  [(15, 0x2970271db3fb2d07fe1920df24a6d981625b0ce7225914a91b66be4af4bc3f34992f21af36b3706403e86753cd15a7687c27fb7ee6f157c52927d0f53561e648223a70302066018e15e5204c76443133fd4ea0e67ac7fe42f2ca4b85e11c11b279814252b28659d5693b35c80e21e76890132b61b56385046096f475f70238061e0b142b0978220767af0ef0265317b42fb14962611851c80b73d66a7f63ad6e318b3aa0c71b600a2232ce0e362e0591662dd57c4ad0bf7c15fc4876e63a815b45317944d3b968053f17016450115b4b70290d805b6184ef58f1d30877921093f95463dd3e051015b4d50241eb1f773427808518109a, 0x7d44ad17304534e8116fd11506452f0b382615f6666903514f08386117714d83aa5f31023be12529345025357502a3090e21924bd57d8054386f96a100f6bc20563075239301d00f57701938c42429c1626142481683bb1de1e75196e105d1fa28b67b68f2ec04e29c5146dd2cb4cb4bd0422eb45415637266224b6092b169850c00518d28e2e805b83435731c2e33225905ca5fb0886ca6451900e333d3a83d36b20533227465f64537408287f96601d862131a17631b4b844318f1cb3ef4cc8352e36ed7783ed21e0ef48820d5b842b65f76e38927851f4ec0a568e5540ff3ea47a3a035a27d5796ca67775427d6ab699786333505081),
   (33, 0x6c95ad1753954663631813dd82016147d3ad6671290f80d36535a02745ef07182c0267e175700f69c0753bb4776f473e7eb80333f08982d51767d77a32b33a3c868752a1e84122300548264453625cb56046d5b56bf3b45050267a24bc66850f2f41fb4636763d766156b3426987b973075f6f96bd7ef57e4e900652504c3724ca1312c853579d5d746a64a5914f868803d45f13f6917011350680733ee1f33d07d01172fb3f919b38c0d337353a24356620e7e00bc40257f2944676a46d74775567c70516b052e50a08c7e681936a65f14b4932d72fc40c7b64e956434e6e255821416b1a931d53f06b6570a18006d055c1f601d26e, 0x40e76867d3771c507e4f35bd43449c5ca1dd2605e41cb0d16487ef2af53e6a458f74665719b7d37756c32f97797d71c03b231400f2586e817566f2a51d58067370515d76aa78560c72406c30061258b1945770ad2b367e1554624ad57422200b24775467668e4910952f34750c020378336f1005c43e42de3e74e03733717453496db12426b00a7fa10f0f64217c424a4b12cf7887a80063d564e0d02e857634d3874243364e876619b36311207a42446c4d97010a03e45443dd5d46407517432b51287b667311b52f41d44c4b70143717e312f5861ac76a1904b939c15d4dd45f1da5ad4995f80f151b0d36de14914a41d7b212d640024),
   (55, 0x1995345423de3557d638c0cb26f6b346c3c54511376f644e5d65587d45451535d96442371e53e53ab6b82046526fa1e35286b01cb70e47040d5134590c26c51941140ff6195902fe17e3c913f39d41621f82e4bb22b1e143e56f41436374022d5d623d3351607075365013f006d0252ca43f52639217048a5417ee5873132492040760922080d61905425400893691f26597144ef28517916312c16d5df7543c01220687c47f06157bf3f44db2f11a51a91b67fc0170131741373cd61f78753d4fa2ea4e42a611e00a49f4882054224474c447d19b0ab07d5d032750542528e3430908060064234887a853812c21f5bf2155d129a5c5, 0x43878c3bc29524501f4b014c3e96fa18f7702e12333133f67547b31c12607b582f28344c5041624e734720f35462917613776a35c06f1744aa08c14e32c5fe3f256f59438216d0e059069b7f24e06b106369a7416603e94600b50fa22661c2e08133d21c065875c66e1945ee61e28b81a71731a4de4be05c3e53957503072ca5cd29b31a39626e7ab70244343b0146344494ea24a5e40106e66f27c21ff46975a15275704648b3c75070bb5a14080ba6082a410f6eb0d43716c44a959e66a4ac7a92aa2422315ad70267d1ec56122313b15d7021cf50679b76b4a407d42c5ae19f40053231719e3fb36015f0e263e47b0f607835254c50d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked165 : Irreducible (OMA.S_oeis_a002893.g 165) :=
  irreducible_from_certificate 165 2113 (by decide) (by norm_num) (by decide)
    (c := data165) (by decide +kernel)

private def data166 : Certificate :=
  [(2, 0x48518a14137834b1af0d81353fe0dc25c18d20c0fa41032502f12c29e46643d4923050ee32529324923a4192c932404d3d416c4962610533c417d28819b0d725a1ab34421c31215f2894932212aa0ed09038d08112042a3b50b80be2f936536d17002b2d01624212fd1e225f10047c19e31b2ef48b37d0eb0a645524a1103433100c31332b72521ef0fd4a242d2bc33a0104370ef4a70614800ad30b2021fe3440800d03ef3ff27910e1ff0fe39b46e1903a51e507518d1352df19916a29006c1be1aa42a01c2c207b21949c05315d0591d743c1b719941b29506538a4792492093764213c72b72311150640e605304c2f60f618b068126, 0xb43da1ed43038b42d1c90e60dc0c546122a27b3552792ef1ac35b1254582a11c63f94972be0d746d44320a1072ee1060c73063140bc2b14160480101f20b40d92061b220d0533842fe1050d34670b710e38117b0cd0e313149c35f48a1822e10751273ca2670770970da2e61593473711e61d10250264a10c53761350830bb2b407640346b46d4411fe28d12f3e600117e2800234080b10490671ad3262470b93830ff0ba46407e11317a2ef32f4160ea1651d53801d50a23720c61933fd20231536330749e2733a70514701f341105b42434f2bb4093251a530b1ab2a937a26f1311d51f930d49007520128c4622d84272412c80c442f17a),
   (83, 0x4643cd1cb32930611744142a3183af3c70503383571f72c44230064641510192d709e15a15010f39b11e01f4912c91470d33ab26b2a30391731621b921341029e24029813307944747207343f3f11d641a43326609e47b29a3ee18319108c00548d42b10e42841c4712a52a625032f0b741b0f71e62192c52543a342d14c1bb32643839843c45b0e336f3a933e3711860320d43dd1481f224e47d0df3d02753952a63552cc05d48c3772752ae33c2a718221e1a90f24783b22df2a10a81621a63361ba06e40d45d1d224449b2e93fb43222b13927a28d23a3bb1a01701a639828335945a0db2a13830742140062571eb03314d0d01b1193, 0x3903b111b2ef22b1702c84553180c53f048b2843670032fc0d848e3254041fa04808d0ca1ff35328020234724a0c21d439c3422670902df3d328d2564811cc1ad1ea1034953a72dc3eb3da1ab3e01610ad3df32415847b07229223b12f23300412a02d2c02062452950f617f3bf17f16827c1b21c54913063e048e34119943002c2e61442673db36a31a1694303720861f50152223b142d01849901a21c1f12b701c4144752ff2b82081881c010435402a22b1042ac33a14921620340844537c45318f0db0331b213b31f3f42ed4660203e53b313f2fa35a3281ac45e0003191b449029201305030726b1842b13130172541ca2e61cf296362)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked166 : Irreducible (OMA.S_oeis_a002893.g 166) :=
  irreducible_from_certificate 166 1193 (by decide) (by norm_num) (by decide)
    (c := data166) (by decide +kernel)

private def data168 : Certificate :=
  [(24, 0x951580ef14d02619711d07e12d0661a610b01f18101010a12f10d08111d17c1a807b0010451901400c31020b00cc13e0430e717a13911211a1780460e015514a0690821ab04616e0100890d01190ab0fb0200eb04712402f0fe0841510c409e1810e600c0561890431a20e11821821871301090bc13c0a104319a17716c16f0191af03b03c1a40c001b15a1a51741480cf0e40750f60b70ff1431bc04a0970d718818214f14212f0470d31750c410d05008714a1980331821620861990c815300205000a1161960c306e1691260aa11518909f14311016309d03e0e80a60510fa11e0ab1370310cc06a1150e903b1520d919217a0121930db075, 0x3e12c0b21bd17003e0dc0ef13b1941b60f511f04c0f811115717906709001612511e1a806104c0500670e10211b900106f01603302b15701e00d0e80d50fd10713c0c002e08f0a91190331231b112119b1ba16104b17e02f0d00de1880e70d503e0c50641270fe0f10601380eb1420ba0d215a0c50b016d09e1b310c08509e15a09814800d0e615816709a0831931030c90bd0e117712700a06e1650970ec07b01115e18118e0020a304a0310200090df0c510f1031511681721bd0e40d20f00c807305804d1b90be0af1050de0c70251841730de02a1be10b0bf01d15103f13812f1a41450aa02012706305609101102f14411d1b71540ea07317b),
   (56, 0x1b011a0690c607f19604f1b514f12705313d1480f719a1881920000930640e210e1ad04e07712a0690180820af1350f610f00a18b1a91690cb0dc08913000213118114a03313713b0b805a05316b0c716514a17a0f418709d16f0bb0b702005d0da12212303017007e09314f15f17c1a112c0480f30fb0e21bc1480f01381180221810300ad13818d07e0950990130b011f05707a07b1a802d0e20b20ef12907005c1180be0d108110319b0fb1350ab1570ce0801b901e04c19f05416306119e15e1430eb0e81ab1841aa1531441800911720ea0460a413112301917b0f817e03017009514a0f60d40f318900e0090380fe0c70211b905200c05a, 0xa116e11602713b0e20b817108111f11a13112313310d00e0170eb04815b1a205401a09f12e1421a51ac1aa06a05e04014804318b08a08417f1a202f13f12000b1711b404b1a901916c1240c406215806105809d1540c515a08a1360680330800cf1ab0750cb1270461980b308e14c0d41b715516a0260fa03b1a219419b04500b07702e1ab10519c05d10602c0e50b30c40bb14e07217e1be1af0ba18004f17617109012f1840f30c80e91ba0530dc00e15e1a810d17112300804d00119812209f04a1250cf0ab09f0f716a1060070881c01910800bc1201811440780b20761260f30610620ae04b1260460700f11800ec0e70130600e90010360c4),
   (84, 0x13d0ba0331371340ce02b02511d1ad0420f701e14e06213a0e501e0cc1480ba01016f12313a0bf1671711101121800f012316b0ab0ca15802204d1b302713a03507e0f70300191321a309b0e101e17b00413e1bb1ae03b1370b217d0551ba0a20fc1690ae08d00e04c0821230c21140c616411d08f08f0231451b70fc06c0a81ac0a416a0191770cf19005b0f307f18c1160110cb04d0051a604704809c07915f0030730e118d05a13a0c20730600471390ba14e12f1050c21b200406115508c0ea1a915d0331b10160000dc1831870370c615212605c0170171bf1a400b03d17019e0bc0a91b200e05013314311a02a05f05c0d00be043170194, 0x951890a813f1af1b608000714400302a0111970d91060b60de1890b30b81520760e516414d1ad0491111960870cc0c318319210c19b17416100a0c81791bf1a00da11808e07007408914d19d0c209311b04a1ab1800ab0a710115a01d03b05d19f0e301b11004203510c15a07918b00a0281850631031bf0e70280171b315a02213803b1990ce0cd0051851a012903305215b04f10a03f1500530b11b204a09d03b1100400aa12806913b1ab0cf13514c0100dc1680450140ff1851530060ac1b809413300b0010120210df16d02d17f06200c05510719611b0830a319019311318916e0ba02c18102814519e0381320701590ce0a00e4152018187)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked168 : Irreducible (OMA.S_oeis_a002893.g 168) :=
  irreducible_from_certificate 168 449 (by decide) (by norm_num) (by decide)
    (c := data168) (by decide +kernel)

private def data170 : Certificate :=
  [(10, 0xcc9a1b0e361d13b2348c32b55ff6f7c41b2e10223baa647634f370d63e520e1a653303b910d904a037822c261b7d5bf5a499ef348d6cb2bda76e558e035e363c162ce3d9104276679c8c1e2df6eca697947be048d0e5e8591c7e62259a8f37911e704a23a7973a8795e51715636a4553b9650903e3479c54d85cc6b8bb7990834cda22d26da4dca36356cdf4bbc81356a009389de55c1c860f5e6a1c15f15053708d2fbb184bf74c9192f4bf8ca438cab3c07ace39d0d35063be0c4dd93cd1e96cb67a484c68cac40b045855038dab7860e566d570927855598aff930201e1047a74f17d3044377f2dfd0b52b687ecdce228780c6d5e9bd5c892b347b86, 0x6d036f52b3a326150262094a59a2dd27dabe57b6f2b49cfcd2469ec0973ea088d0910d4d7e47916dc603bf1b7d5702e8bc88259ffacfb9b1982281fca842b2735775c1863208b3c30cfdd99b8a8d9b6774492e546868e2e2bacab6b24a8d952ca9d18b8e36901ee92a5b6ce77e76cfc5e1997c9581595c4a1c5c8ab272083d4b3e451008e185b9dbc2d087ce57c062d217449523c7845191c2dc3bf37f36cad4d995b40a36a525cfb1f27500c80620a60945320f5074a7677b745a2c6c7f2e4d4b0d85660800d3d084b8d6d40a5b0645e4d8b2018ce440fb873603c9a8250332d07fa59b8183f2486c19d9c9cd608365aee3c96ef1b413a6571c0148bd29b0),
   (34, 0x8b1af7231b6b64b9951d28109e373c5d7391466acea5a3becd08710d15e455eca76585f217299d2ee4319484bf3c49ee32657095a2a08067169da9cde1c6b98c19ed5c435f6b8986580a02b5a3823d80bc7abdcf725c137266c94a49ea77784ec6faf022b8a718cbff446a0a26870e3b9539e0fab2b4c360e40c9889b320a96cc367f54937458be0a95d3dfd62dc0cc12a44d4994cb24c23196d34adda8a1436ecf87f4bfa4cbac86326a31828c9cd98c8397cf4972271afba487b4dace4bdc3247cd9ba46cf5014d45ef7ce6f27eb2a81213ec9e017fd05285bd13c62ba80dd09b5e9322028231a5d8f137a464f96c6a37774dda2e7483547d5faded38, 0x3c40814721d580369518945d0d4cdfbed9d404e55a6af6ea513c691bb26baa279e3ee6c54b4a72c2a5b352679ebebbf957516a811d5c7b2cf32416efb085db9ab49f78a199d2d7be1d2d5b0c06fe51783c242a020750388027f3198a1c80ec1361913e90024f1d8a603eaa11b2e7f114157e40bb161ef606a3db0fa0467919578fc47aab3b969a6417f0397506cdf49549b9b8c423104228f847ed7a491a9a00a66a6f629617c756003b819304ae02399d4cf740c76d4c1a7c243e8c213134d5125030cd9bb98c69e9bd88dde294228ce09d7416c81dd8df90028fc4d9046d51887950e1a5735b3958a7c2499b48eac4a148a889836fd9377d25e629bbf84c),
   (85, 0xc4648c3abadb9f648636f9357f82b717ad1072719cc2ad6f9a89277efa33852da50c137ec47214622d2bc1a2c3c94dbcadbd44c4873cbe53a6640868c2c0ad5e324c1814080bd4791841662451d146482323a7c15cd4578ecc990ff2cc2cc18b2464087f3867bcee5624dde130d953adfbed35d0033d65386726a534f88091d83a5b2ccc2109c36b37d96eb1dd1d9b0688d9690be91d99f35044ac2b94e29957139cd16531324e3c19b0bcb7b1587dd090e46a05624aade189a2c1a9441f500cd0ec46e1fb6d4dc99cae3609ab43eedacc7bcde4c7dc89fde2c05fccd25370336068e2871134c25803b1caee2cd50750cce6c9a7e7d17026882d1702c7f, 0xc0543e442e550379754dcceab3fa6e5f950a8af43dbb48910464e0b23993251c46c21de7daf9b820b3fb53d8b36888fe3fd2de791ccf857b8f319170130bdaceb56f13c51b5b47c89017b1bb850e4d7cc0286540c42d28a56e26c83cc7c4894aae9ba0363d7b70502bc5e8f67b15376e2144b018bdd16ca5029c788d52dfa69d219fa902aca402cdc2c5bcb213b0d7e32b4aa1b3a5c1d77c14aa63ab1d38e268de2246831a02260f64a05113fbec285419277a2670692594b349138d07dd7dd435be2283a65569f5734975e2a4aa9660a9c4b4c11785cc3e4c17d469066f5ab2c5b9a6a62642a3b7b405a4971ba1fcc95599057d67e47252b53544f237e01c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked170 : Irreducible (OMA.S_oeis_a002893.g 170) :=
  irreducible_from_certificate 170 3673 (by decide) (by norm_num) (by decide)
    (c := data170) (by decide +kernel)

private def data171 : Certificate :=
  [(9, 0x23920d3833b61483792cb34c04436f1222051662fc05d0251540b800a00c18935814630d1961141540f626e01a2d32c139a1d30e70331082bf2282e402204711633b16f28700110724039329413e2603112161ff1241fb21f1511431271c031926f03339233324913d05032e3b436312403f3bc0890781912271c72cb22624e2f815a07e09d39b16d23a04328805d13829a2e328e06f3330eb17e25a36621728d03602038a23025233b11539916239424518f21603e17a15939a2bb2ce0e71091d70591912861010bb3a53281b73b01b13951f330e34c1d034d3782493c02ba0ba0cd16317d03600915c27239135d0362e92983253ce3aa0e615737623824c, 0xe52f534304500b03520609e0a80d51ba1621641ef1531f517117e0b70a91eb05637804803c2052ab19a3432e41a322e2d718f3a32ce0f31f10912dc37a0a70ff0d828e1560f31882eb1682af38a2b81081fe0fd3c22e62bc2d71292462ce0a63260e81ac12f0ae3052761a325a0ed08e14024c37325136019b0640630aa00538c2fd22411a1940193c10653aa02e3471d22012a815d3b41aa0e63a626a11608509235006416d0d039137506e04b10a3ae00629a2b60f42dc09b1443a71b32c33a10e524e05e16838f0253002363192e81e01571241b516414325f0640c22720c21c111c07a1a53bf1d211c0b91b62e332d31700b0c119004d02a2db32c28713f),
   (57, 0x14333b06b2bf16f31e37b30a24d0b70920dd2f622f34f08d19c33328c06916600225004531d1b317e2cd3c32be2ae11333d18d30e01d0132142cb0be23034719331e0831af38630e22701711332c22c3b113a1f93373811b93383341810ae0dd09917e1e206c2fb2781a901138a1372443110101a43a31ac35f03b25530c32304b17810b1071f20a838125909e1c336108b1b302e05f35a1101ac3553771eb0cb0ac08a31d1c62ed26b10018230832e2220132683b524b1631b302736500628a2890a61a33111811f13a008c0d02f62300eb26d2ed3a332c03d2c614129c1be23d16f25b14526e10f0e123a22a0c619f07826514e1ff2263891112dd0f1000, 0x12c2c30d22031b12982e83b13553b80903321f11f90ad2331ad08c3a634e18403d0ca2170d732513d0e72572d10151912f037233e2012140800413843623572a500a36033607804c0511fe13139c1370051b91860a13cc0770491a716638134316605a0900890d82230751f52b50fe0f223a2ee0a22250c617a1f71422a20f20fc15c35f2bf2262c52e10c121c1e02f63c739f16e14d27f0c70810d221912d26417d1681700270183123a812104911b11e21e0ba3100ff2693cf15404e1a70cf32b36012523831217f24e1c237b2d210e0821352f105622101b09d34926e0103531c337524e0272ce07c28704619618d1d70d10da23c2b109c20916b0b92c8190)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked171 : Irreducible (OMA.S_oeis_a002893.g 171) :=
  irreducible_from_certificate 171 977 (by decide) (by norm_num) (by decide)
    (c := data171) (by decide +kernel)

private def data172 : Certificate :=
  [(4, 0x5c33555b3cd5ba3365ce2e624039c2f249b3c02454dd1084494240d102b3ca2ff2a03f33ee65c44554741144b4c50cd39751157a5a30754ac07b57748d6b53242e30af0ce21c5e810654e64e1ed65765d5cc1c141e6d160939e2ad65f6a72a101848f6ce6595782301f92d32971952e504a3474db56154d1141d261d02f5734112ed4d228c53969a44d20832117445843001f17544900336a08a6c819026d6bf49c0aa25700b6562326a407616b42334821e6272090730845083a650227a0c03605c92ed50456827d2215240b005c0330a16544153532d23152e925738d34b50e6283983881f61cd2944073ab0e627736257e49c6e34ce55561707d4b92fa5ef, 0x47564c10146e5235ea59a2b33592221f16516de4530f04745e362e4144d55e424448f17124a5343af1c652a3c90334151313965b75d11ef1c43a249d06f6615ae5734395b64eb62c6d71cc29847352655068f54c5dc1096740e227445a4e22642bf4c75dc27017444e5921f521818044d3875795634e947d57022d33d4495b54f961426a4f24704dc64e3d729146864b6d126a2a46912ad36a66111206603b3483423aa5b71264ce08e07d57958b12c6540a831301955a05e4490652fb37e4f70de4b54144e13af2364130c10d254d29d62713f6405155d35b163b4745fe0f32683551cf1d056010115820d4544163bb17c3bb23012436f40a0ca0dd25f4f249b57d),
   (86, 0x410145d36d341569501237a5840321211b322e41e46452028b0e611d0d71680526802532e02153a65992c00ba51b53e5335c542713950d6f53580424130481730831383855944d301e1514a06ad1af4da6376a855d2c66b24c123735266b13c1c02180f156a6dc3ef46341a3e30695216c74eb45b1b214e52a62238e6de67a1283a526c5275b033d0da1873f309c6cc3835a734210a13d40c1c06683df09e4350802d14604162764821d31112e92dd2ba5b223302a41463b21933d12f6bb1e76824383581240890f208e44832e3aa6b841a54d5174e11882d345f32e4953090656b96986a321f38651a5a94e96d43f91d659622549229f0f33584ce5442d2579, 0x69205d11231f04e05b2c06ef1f032202b20b1b11041b61d53b01c81251160df3a95c646f69e4f945343b0be69d3382ca5991356d11661396d44772832ae21b3375f81692e71de6623844ae2285bb4a001467c1d91643054ca54f19d4bb03962446f39f1913bf6f62105ad14e0391d816c2b003d0585f50482ff6d30c80660cc40251961025c30141d54a0be65d5bc5121ba1c11a63f568a01500121c4d21e347a61e3ac40d16c6915e75c728d1a952d5914831e557a10a51c1e23bc1063230e914e62a56b5155032ac20740f5c239e2ad60467530d0bb3cc21a6da53511845300c1f41ef10739d15e15633f5aa1d34ba20e5333d26744e41f6292014199597629108)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked172 : Irreducible (OMA.S_oeis_a002893.g 172) :=
  irreducible_from_certificate 172 1783 (by decide) (by norm_num) (by decide)
    (c := data172) (by decide +kernel)

private def data174 : Certificate :=
  [(6, 0x21c21a1b61610191eb1c505b0bf0e21c00be23d0560f51e709d0cf0851691cd0a01161ca1a31e81ff05716d1d018b0f00dd0220fc14001924c2150761300970bc18c2340f70af1ac05903d1b308c1981440c51ed13213d0241e21f20b91800db1a01de22f0bd17f0b10500d82200750f30fd0f51a724004d04b1440841510250c709b1cb02f0e20100af1ea0390960ee0ba02f09f1d40f315613801e22501c09b0f00bf0ba09c04d1f302c12007c06a0d211523f15a1d00f01590110b520f1191551611810732500601d513c1f11220ed0f10f30e71eb1e40b311e12916f20901924f0c604e17521b06f2211390d20491ba03100c15f09a11b1ef13c1300e60041f518f, 0x620ca12e0620640ef00815700120320316a08c0ad1fb20420e18a0b910207c1c82201431b22291672440cd10d20a21520613402d02904c0831c402706703709a14520a20422f01e1d812209b0c90fb15100b18a1661a420308900615e22b02019600918121a20a1b116c1810da01623621b1db0610071df19400314b05f2390c222815b09406d03f0d819d14309f1a408a24b0111421d41a22490c71a908c08a09313c0750fb0310de05b0a71f615b0df1990021870fe1e61d219806523a0791470e404119a1611d523a17c1f117a03b13307113a1a411e1bb1d50140320f90531850e20290cf01d20a0a608f07100414221d15715b0e202022024e0e003411f1981fb24d),
   (58, 0x1500af1610001731c81900770771991f80d700705d1250410f62401cb07e13121413f0b00841d30931f107f0f01190700ed0a61c02271b712217206607d05b24f17505c1951f021b03810310f19715c13116b07f21018411108c1441370612421ab0e01b60890951d10362180e600519717611f0181920c91f609202d1630de1e20c61480320d510813c02f1340831d32100b41fc13f0751e107920e1810890530d301f1140a318702f0bb03806f1e81ac0c619f1e91211360c911f1bd14f0460101ba05909824e19b15111312004b0ff1120590cf2460430c51db1c706310809d23c12206403824514b07811f1d200323109616a08503c22b15d1fd1bd16f1b414607b, 0x22d15307d0f51630910fc23b1e014f16d1ab0a00c10840ab1091de0dd1bb1940991211ac2321f422f05b1b90e511a1db1701b700b0e31ab09c0761921e610f12e13924d14c18e1080e014c17f03a2351d415311f0f003e06f1320612180c81320010511dd2041a80fd0fe0e502403711b1252010a821e2381151dd1531ae0c720f2451650e31671160071d70b30d70130791cb0e804509f24b0ed1621f51620940ba0841e311311d0ea20e22914819919008e1891f41e114316f03517507b04903d2311111c20ec0610400380a81451f82331061ac01d1d922602d11208415801e00107a2241c01e00471471211ea1f304d04021c04311d1711541cd2090c61320d71f21b6),
   (87, 0x12b18a04c07c1d205c0f315a0680410d817717911b0ba07115215b2190b30d10b500d1c808f22513115008707f0df1a609d19421f1030130d32320690731030a710900403424e1fb1cd0a60db0850260f205e1dc18b13323a0161552220261a400814409b05c02a21d0e60750c315d0530e41c118b0011960450ef09616d1c603823d17000a14604e0860710720c324b15f0ad1ae01823002d06d1811a317d15d07022411013b17e0b00621870e01481fe0ca17c0a31ae0b02340450ca1ac0b21020701510e002e16415d17823918216c15e0ce00120213a15805d23a1a00591bb10d19e0fd1010380ca1f013618c0b10131ae0e20370d51e80a10391281391ff1b11c8, 0x18f0e60521ce1a615400b15619a1571432390c301d01720a0fd1df14214a1731d81ce1da06a0e218207810f03b10504b2451c02501330440de10a18a04c2161e311d1b52421390d405117805108806d1cf19a24e0b216a17c1171ef1f61061a505c0a41e81281b50b90571c02391362421211c11100ac19303e0d717306b07423f1170830e11b30f11e71531d916b0570cf1de1402380802322280522162080851dd1a818b19e07a0422132011d113406b0562261761071f51fd18316722901b1662431aa1fd0421421770c102f21603221800b1760a00e22350311b91931160e80680211b403b0170750e819415d09f1d715724112819608907b11c1c619817e0331c4018)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked174 : Irreducible (OMA.S_oeis_a002893.g 174) :=
  irreducible_from_certificate 174 593 (by decide) (by norm_num) (by decide)
    (c := data174) (by decide +kernel)

private def data175 : Certificate :=
  [(25, 0xc71c30330410ee1e40740c30be0b60680df0840300910e01bc0201161c02101a81ab04d0341621331981e404214819b02c0a00fd0840d60b508e0e20081c915f01f0e80610ab05f03e19015b2170ce1a01720590f31b50161e304b00f15f06f0841490c115f03f07b21112617c1831291b91990c01e20910600891c71a204108c09015d1a310818f1fc1a104e1ee1fb0e817d14617c1eb0be0780e608c1b807910215a19814507705307b1401af1880da05610616408e0a71a41ba1a617116e1fb03821718d1832112000e91991b51001f510c12e1cf0bc21c03e10706e13c12d1b503e0821fb0d115606007e1362190fe00f02c0e910d04105d1a51a81ea1601081ed045, 0x660c51c01f602e1321871bc0541d914313e04911307f0ce16e06f1e304f1f318c0872071f20ef12e0411e304e1290ec19215005e0090381d20c51e70f515c20d0bb06c05200f1771dd1990431870a30e52041b61cc1bd02704c1ad1851251921171ec16d1e90391a21aa1e617720116514f0b60971200d51e20ed10915f18d08d14a1da20017d20a1d418e0751160331701db0ee02f16418c11412c1a311a0681531621c80431ea2030611b508a2071811720420fc0d61000c90da14b09804907702018e1011cf0f520000607a03411505d11602c1661720d80871ca03b04f1ae17e0090e60462151830020810820c621410402a14f1180af1181521a915604002902514216a),
   (35, 0xa21031420fc1620a71750620cb17d1660051700840230ea11e1001b103a1e42011690f21a601015e04c1180c31dc1010102080d90c60921a01eb0c908206b1330f719e19307f09307304218a1440811dd10504f0ce05215c21c1ce1490f910a0d62020ac17c16a0740891ab0cb18c0ff02821612008806d1bc0070fc08f0e516705a1ce14d1650240982061690a00af1891ce05e12421407514102a03b01217815b0ae1661fe0f10ad1680e00f31561780f51cc0d909907f1de0f81d405113d0d01e418e1480f10e010e14b0750440451151fd1b621b0950c61e309900610111c1c30e51f00d506e1560510b61f22191e81410970ee09f08208908d1f90d00091550871c9, 0x3b0601a511b0151210c006f09110010409e0ba08519906b0dc12f04911f1852160fa0c00790d42170f80961bf1a900100c15c01e06c10e0b101d0650e90ec18b01f0260281df0e416801e1100111100ad0b11e014c1230f817e2010ca0f315a0c00be0aa07a0471c00a40cf1a20021960260001ab0fb21c1f10d20801a30d40d71aa0860271100a301b1b91ae14e03812303203f16e1ab1c81230d60791930521441001590231ab06e0681eb08c0ca11613617a0051241cb0e212a03b0f120d0502171ee01f0a109f09d11b0fe1f807508a0511311db1900460250e711804b1020e10d503a08d1500aa14911603f1391121f81491eb05d1912171621b21ee13d11a01416a20e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked175 : Irreducible (OMA.S_oeis_a002893.g 175) :=
  irreducible_from_certificate 175 541 (by decide) (by norm_num) (by decide)
    (c := data175) (by decide +kernel)

private def data176 : Certificate :=
  [(16, 0xa3354d3c800ee0bae134a5cdc7f2331c450bd6521d6563d633ac309b2ab809eba44bc3af23f2876487d420f2b2d5e2c2dd7df5bf51ad3dc17a372ed6c90334d378d7eacd5ed7c480bcf00a1e5281f107159d6d8740c24835f396b6c8d136333215ec1c3d334193adb81ebb886636f28a4bf25bb22324743d6d0527adaf2e532c253fc29cee60cca449c0807980c3b74e6ad63887666ec2d8fe559eedf2c3f27e372a421af676e442053bd8613bf68e9680dc1a3584114dc1239c82317467086ad05925e33923220796798d59a0acbb6179db3cd206839a4eb31e4bbd4a0e7e0a137c93c431ad92661df77f97f065d6ced2ccaf3d0dc720a745b0115de9232ad8cd9d400835b4d, 0xbf3cfab7e5e0a5f59a8fb1bce8ac3d55fd8a72279716e60312fdb79d5c82b3b318c6725e395b9ac63cd154bce16dc9163d95505dd68d373546d1209fb48d895f3d44c422cb776c97144150b0a3826be2e7d2b9f01389034cf765f064ad29dada5a68d6052273a86aba365a817b065e0396ecc511158bc3a9000db1b67b35f1a6bf206c289b46c3ddc2fb1e33365b5764ea121d913a259cb712c8d88c3c57638fd47a6bfe2b4bf2718992b8ad014c6c11a37e63759ff37547b932b1856e14e9b07f75fdcb2cc4005b75aed86229047b71f2c1ce420dddc441f0df2a214d3195fe2bc5dda3687d5aebeb2d039a0fbfe46da561a437be40b766395962ffedd9de53b337957c2880a611),
   (88, 0x95f124928345ebc83242e484151e275d863880e04fe8723d1fe45c17e41c8c5e7121b133cd39fc5ac4f1003592e794498e8d9a85002730a88d4631bc7b12db3c262f1a46292412460b60c5b592d51d516f931a1c6004ba29488ae9fd6e4db1a51e87fc05ea69aa9e3604b8bc359cde85463a14adfdd46c710ba319eb174bd76dc223fb4511f8da7e03ad60f555cf4be2c570bfaf3ed2a2255e233d1c8e8eae242a59adf150033cd14b16a4cc8a5640f31ac5338ef11e8b71549bbdf072b7ae22263ec62f7b12545f4093b3bced0b7d2a8c0074aa124575f06dde587a793642fb0b51557634ba0c59ec3bda4766c727bf5ff09fdf1c9ebc90852f5a210ff74a59de4f29e7263d1, 0x5223f9a11e5e9ff394eefae1ae943acd75ea89fb3249b50ce9d6697aa4d846788f8d0d770fd4f87759c0a3d5bb703a6460912e9a6a507c81373950072efe4bf1a08321a6703f55c46332c5ed3c64cad63bba292558b4a92ffb38188ebde3f6321d26ba48e105f018db2a9cbf0f2a2b7cbaf78521dff1e98185233fec52ef2e51638b02f9172f086ae24abca87e1c3a0f94edb1a781419e2d33e5ac5943c6c42ce2ab1724d83cec036428382898cc05b9fb553467519431950317d9aa2bc87ed94a52941027482f5c13ea8c23f089acb18b79c2e47833ca33e3deb61cac8463403e1fb2d6965a5aab1cabd2ed9a60629e0cddbf1596d933c89d5846838db93d84d43108d9df37ae06)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked176 : Irreducible (OMA.S_oeis_a002893.g 176) :=
  irreducible_from_certificate 176 3911 (by decide) (by norm_num) (by decide)
    (c := data176) (by decide +kernel)

end SunFinite

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn hbound hprimePower hdouble hlist
  interval_cases n
  · exact SunFinite.checked159
  · exact SunFinite.checked160
  · exact SunFinite.checked161
  · exact SunFinite.checked162
  · exact (hprimePower 163 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked164
  · exact SunFinite.checked165
  · exact SunFinite.checked166
  · exact (hprimePower 167 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked168
  · exact (hprimePower 13 1 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked170
  · exact SunFinite.checked171
  · exact SunFinite.checked172
  · exact (hprimePower 173 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked174
  · exact SunFinite.checked175
  · exact SunFinite.checked176
