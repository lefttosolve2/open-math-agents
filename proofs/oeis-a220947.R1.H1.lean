import OMAReductions.R_oeis_a220947_R1

-- Credit: @magnusbjorklof. Prime witnesses from OEIS A220947.
-- Uses the Fibonacci recurrence and sparse identity by @AssamTx.
-- uses note #906555




namespace DensePolynomial
open Polynomial

noncomputable def poly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | a :: as => C (a : ZMod p) + X * poly p as

def add (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)%p :: add p as bs

def scale (p c : ℕ) (as : List ℕ) : List ℕ :=
  as.map (fun a => (c*a)%p)

theorem poly_add (p : ℕ) (as bs : List ℕ) :
    poly p (add p as bs) = poly p as + poly p bs := by
  induction as generalizing bs with
  | nil => simp [add,poly]
  | cons a as ih =>
    cases bs with
    | nil => simp [add,poly]
    | cons b bs => simp [add,poly,ZMod.natCast_mod,ih,mul_add]; ring

theorem poly_scale (p c : ℕ) (as : List ℕ) :
    poly p (scale p c as) = C (c : ZMod p) * poly p as := by
  induction as with
  | nil => simp [scale,poly]
  | cons a as ih =>
    change C (((c*a)%p : ℕ) : ZMod p) + X * poly p (scale p c as) = _
    rw [ZMod.natCast_mod, ih]
    simp only [Nat.cast_mul, map_mul, poly]
    ring

theorem poly_append (p : ℕ) (as bs : List ℕ) :
    poly p (as ++ bs) = poly p as + X ^ as.length * poly p bs := by
  induction as with
  | nil => simp [poly]
  | cons a as ih => simp only [List.cons_append,poly,List.length_cons,ih,pow_succ]; ring

theorem add_length (p : ℕ) (as bs : List ℕ) :
    (add p as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [add]
  | cons a as ih => cases bs <;> simp [add,ih,Nat.succ_max_succ]

theorem poly_zeros (p n : ℕ) : poly p (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,poly,ih]

/-- Multiply by X, reducing the leading coefficient via X^n = poly(rel). -/
def shift (p : ℕ) (rel a : List ℕ) : List ℕ :=
  add p (0 :: a.dropLast) (scale p (a.getLastD 0) rel)

theorem shift_length (p : ℕ) (rel a : List ℕ) (h : a.length = rel.length)
    (hn : 0 < rel.length) : (shift p rel a).length = rel.length := by
  simp only [shift,add_length,List.length_cons,List.length_dropLast,scale,List.length_map,h]
  omega

theorem shift_sound (p : ℕ) (f : (ZMod p)[X]) (rel a : List ℕ)
    (h : a.length = rel.length) (hn : 0 < rel.length)
    (hr : AdjoinRoot.mk f (X ^ rel.length) = AdjoinRoot.mk f (poly p rel)) :
    AdjoinRoot.mk f (poly p (shift p rel a)) =
      AdjoinRoot.mk f (X * poly p a) := by
  have ha : a ≠ [] := by rintro rfl; simp at h; omega
  have e := List.dropLast_concat_getLast ha
  have hd : a.dropLast.length + 1 = rel.length := by rw [List.length_dropLast,h]; omega
  let c := a.getLast ha
  have ec : a.getLastD 0 = c := by
    calc
      a.getLastD 0 = (a.dropLast ++ [a.getLast ha]).getLastD 0 :=
        congrArg (fun l : List ℕ => l.getLastD 0) e.symm
      _ = c := List.getLastD_concat
  have hp : poly p a = poly p a.dropLast + X ^ a.dropLast.length * C (c : ZMod p) := by
    conv_lhs => rw [← e]
    simp [poly_append,poly,c]
  rw [shift,poly_add,poly_scale,ec,hp]
  simp only [poly, Nat.cast_zero, map_zero, zero_add]
  rw [mul_add, ← mul_assoc, ← pow_succ', hd]
  simp only [map_add, map_mul]
  rw [← hr]
  ring

def mul (p : ℕ) (rel a b : List ℕ) : List ℕ :=
  a.foldr (fun c acc => add p (scale p c b) (shift p rel acc))
    (List.replicate rel.length 0)

theorem mul_sound (p : ℕ) (f : (ZMod p)[X]) (rel a b : List ℕ)
    (hb : b.length = rel.length) (hn : 0 < rel.length)
    (hr : AdjoinRoot.mk f (X ^ rel.length) = AdjoinRoot.mk f (poly p rel)) :
    (mul p rel a b).length = rel.length ∧
    AdjoinRoot.mk f (poly p (mul p rel a b)) =
      AdjoinRoot.mk f (poly p a * poly p b) := by
  induction a with
  | nil => simp [mul,poly,poly_zeros]
  | cons c cs ih =>
    change (add p (scale p c b) (shift p rel (mul p rel cs b))).length = _ ∧ _
    constructor
    · simp [add_length,scale,hb,shift_length p rel _ ih.1 hn]
    · change AdjoinRoot.mk f (poly p (add p (scale p c b) (shift p rel (mul p rel cs b)))) = _
      rw [poly_add,poly_scale,map_add,shift_sound p f rel _ ih.1 hn hr]
      simp only [poly, map_add, map_mul] at ih ⊢
      rw [ih.2]
      ring


def one (n : ℕ) : List ℕ := 1 :: List.replicate (n-1) 0

def bitValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2 * bitValue bs + (if b then 1 else 0)

def pow (p : ℕ) (rel a : List ℕ) : List Bool → List ℕ
  | [] => one rel.length
  | b::bs =>
    let t := pow p rel a bs
    let sq := mul p rel t t
    if b then mul p rel sq a else sq

theorem pow_sound (p : ℕ) (f : (ZMod p)[X]) (rel a : List ℕ)
    (ha : a.length = rel.length) (hn : 0 < rel.length)
    (hr : AdjoinRoot.mk f (X ^ rel.length) = AdjoinRoot.mk f (poly p rel))
    (bits : List Bool) :
    (pow p rel a bits).length = rel.length ∧
    AdjoinRoot.mk f (poly p (pow p rel a bits)) = (AdjoinRoot.mk f (poly p a)) ^ bitValue bits := by
  induction bits with
  | nil =>
    constructor
    · simp [pow,one]; omega
    · simp [pow,one,poly,poly_zeros,bitValue]
  | cons b bs ih =>
    have sq := mul_sound p f rel (pow p rel a bs) (pow p rel a bs) ih.1 hn hr
    rw [map_mul,ih.2,← pow_add] at sq
    cases b with
    | false =>
      simpa only [pow,Bool.false_eq_true,if_false,bitValue,Nat.add_zero,two_mul] using sq
    | true =>
      have t := mul_sound p f rel (mul p rel (pow p rel a bs) (pow p rel a bs)) a ha hn hr
      rw [map_mul,sq.2] at t
      simpa only [pow,if_true,bitValue,two_mul,pow_succ] using t

theorem coprime_of_inverse (p : ℕ) (f g v : (ZMod p)[X])
    (h : AdjoinRoot.mk f g * AdjoinRoot.mk f v = 1) : IsCoprime f g := by
  have he : AdjoinRoot.mk f (g*v) = AdjoinRoot.mk f 1 := by simpa only [map_mul,map_one] using h
  obtain ⟨k,hk⟩ := AdjoinRoot.mk_eq_mk.mp he
  exact ⟨-k,v,by linear_combination hk⟩

end DensePolynomial

namespace FiniteFieldCertificate

open Polynomial

/-- A monic polynomial dividing the full Frobenius difference is irreducible
if all Frobenius differences for proper positive divisor degrees are coprime to it. -/
theorem irreducible_of_frobenius {K : Type*} [Field K] [Finite K]
    (f : K[X]) (hf : f.Monic) (hn : 0 < f.natDegree)
    (full : f ∣ X ^ (Nat.card K) ^ f.natDegree - X)
    (separate : ∀ d : ℕ, 0 < d → d ∣ f.natDegree → d < f.natDegree →
      IsCoprime f (X ^ (Nat.card K) ^ d - X)) : Irreducible f := by
  have hnonunit : ¬ IsUnit f := fun h => (Nat.ne_of_gt hn) (natDegree_eq_zero_of_isUnit h)
  obtain ⟨g, hmonic, hirr, hd⟩ := f.exists_monic_irreducible_factor hnonunit
  have hdeg := hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (hd.trans full)
  have heq : f.natDegree ≤ g.natDegree := by
    by_contra! hproper
    have hc := separate g.natDegree (Irreducible.natDegree_pos hirr) hdeg hproper
    exact hirr.not_isUnit (hc.isUnit_of_dvd' hd
      (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)))
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonic hf hd heq) ▸ hirr

end FiniteFieldCertificate
namespace FibonacciCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220947

-- Recurrence after @AssamTx, parent board note #906555.
theorem fib_succ (p n : ℕ) :
    f p (n+1) = f p n * X + C (Nat.fib (n+2) : ZMod p) := by
  unfold f
  rw [Finset.sum_range_succ, Finset.sum_mul]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : n+1-j = n-j+1 := by have := Finset.mem_range.mp hj; omega
  rw [h,pow_succ,mul_assoc]

theorem fib_monic_degree (p n : ℕ) [Fact p.Prime] :
    (f p n).Monic ∧ (f p n).natDegree = n := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [fib_succ]
    have hpos : 0 < (f p n * X).natDegree := by rw [natDegree_mul_X ih.1.ne_zero]; omega
    constructor
    · apply (ih.1.mul monic_X).add_of_left
      exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hpos)
    · rw [natDegree_add_C,natDegree_mul_X ih.1.ne_zero,ih.2]

def negCoeff (p a : ℕ) := p - a%p

theorem cast_negCoeff {p : ℕ} (hp : 0 < p) (a : ℕ) :
    ((negCoeff p a : ℕ) : ZMod p) = -(a : ZMod p) := by
  rw [negCoeff,Nat.cast_sub (Nat.mod_lt _ hp).le,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

def relation (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => negCoeff p (Nat.fib (n+2)) :: relation p n

theorem relation_length (p n : ℕ) : (relation p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [relation,ih]

theorem fib_relation (p n : ℕ) [Fact p.Prime] :
    f p n + poly p (relation p n) = X^n := by
  induction n with
  | zero => simp [f,relation,poly]
  | succ n ih =>
    rw [fib_succ,relation,poly,cast_negCoeff (Fact.out : p.Prime).pos,map_neg,pow_succ,← ih]
    ring

theorem relation_sound (p n : ℕ) [Fact p.Prime] :
    AdjoinRoot.mk (f p n) (X^(relation p n).length) =
      AdjoinRoot.mk (f p n) (poly p (relation p n)) := by
  rw [relation_length,← fib_relation,map_add,AdjoinRoot.mk_self,zero_add]

def xVec (n : ℕ) := 0 :: 1 :: List.replicate (n-2) 0

def minusX (p n : ℕ) := 0 :: negCoeff p 1 :: List.replicate (n-2) 0

theorem xVec_length (n : ℕ) (hn : 2 ≤ n) : (xVec n).length = n := by simp [xVec]; omega

theorem minusX_length (p n : ℕ) (hn : 2 ≤ n) : (minusX p n).length = n := by simp [minusX]; omega

theorem poly_xVec (p n : ℕ) : poly p (xVec n) = X := by simp [xVec,poly,poly_zeros]

theorem poly_minusX (p n : ℕ) [Fact p.Prime] : poly p (minusX p n) = -X := by
  simp [minusX,poly,poly_zeros,cast_negCoeff (Fact.out : p.Prime).pos]

def orbit (p n : ℕ) (bits : List Bool) : ℕ → List ℕ
  | 0 => xVec n
  | d+1 => DensePolynomial.pow p (relation p n) (orbit p n bits d) bits

theorem orbit_sound {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (bits : List Bool) (hb : bitValue bits = p) (d : ℕ) :
    (orbit p n bits d).length = n ∧
    AdjoinRoot.mk (f p n) (poly p (orbit p n bits d)) =
      AdjoinRoot.mk (f p n) (X^p^d) := by
  induction d with
  | zero => simp [orbit,poly_xVec,xVec_length n hn]
  | succ d ih =>
    have hlen := relation_length p n
    have sound := pow_sound p (f p n) (relation p n) _ (ih.1.trans hlen.symm)
      (by omega) (relation_sound p n) bits
    rw [hlen,ih.2,hb,← map_pow,← pow_mul,← pow_succ] at sound
    exact sound

end FibonacciCertificate

namespace PackedConvolution
open Polynomial Finset

def pack (p base : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a%p + base * pack p base as

def unpack (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, z => z%base :: unpack base n (z/base)

noncomputable def npoly : List ℕ → ℕ[X]
  | [] => 0
  | a::as => C a + X*npoly as

def norm (p : ℕ) (as : List ℕ) := as.map (fun a => a%p)

theorem eval_norm (p b : ℕ) (as : List ℕ) :
    (npoly (norm p as)).eval b = pack p b as := by
  induction as with
  | nil => simp [norm,npoly,pack]
  | cons a as ih =>
    change (C (a%p) + X*npoly (norm p as)).eval b = _
    simp [ih,pack]

theorem coeff_bounds (p : ℕ) (hp : 0 < p) (as : List ℕ) (i : ℕ) :
    (npoly (norm p as)).coeff i ≤ p ∧ (as.length ≤ i → (npoly (norm p as)).coeff i = 0) := by
  induction as generalizing i with
  | nil => simp [norm,npoly]
  | cons a as ih =>
    change (C (a%p) + X*npoly (norm p as)).coeff i ≤ p ∧ _
    cases i with
    | zero => simp [norm,npoly]; exact (Nat.mod_lt _ hp).le
    | succ i =>
      simpa [norm,npoly,coeff_X_mul] using ih i

theorem unpack_spec (base n : ℕ) (f : ℕ[X]) (hb : 0 < base)
    (bounds : ∀ i, f.coeff i < base) (vanish : ∀ i, n ≤ i → f.coeff i = 0) :
    npoly (unpack base n (f.eval base)) = f := by
  induction n generalizing f with
  | zero =>
    have e : f = 0 := by ext i; simp [vanish]
    simp [e,unpack,npoly]
  | succ n ih =>
    let g := f.divX
    have splitf : C (f.coeff 0) + X*g = f := by rw [add_comm]; exact X_mul_divX_add f
    have ev := congrArg (fun h : ℕ[X] => h.eval base) splitf
    simp only [eval_add,eval_C,eval_mul,eval_X] at ev
    have remn : f.eval base % base = f.coeff 0 := by
      rw [← ev,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bounds _)]
    have quot : f.eval base / base = g.eval base := by
      rw [← ev,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (bounds _),zero_add]
    have hg : npoly (unpack base n (g.eval base)) = g := by
      apply ih
      · intro i; simpa only [g,coeff_divX] using bounds (i+1)
      · intro i hi; simpa only [g,coeff_divX] using vanish (i+1) (by omega)
    rw [unpack,remn,quot,npoly,hg]
    exact splitf

def convolution (p : ℕ) (as bs : List ℕ) : List ℕ :=
  let n := as.length + bs.length - 1
  let base := (n+1)*(p*p)+1
  unpack base n (pack p base as * pack p base bs)

theorem convolution_spec (p : ℕ) (hp : 0 < p) (as bs : List ℕ) :
    npoly (convolution p as bs) = npoly (norm p as) * npoly (norm p bs) := by
  let n := as.length + bs.length - 1
  let base := (n+1)*(p*p)+1
  let a := npoly (norm p as)
  let b := npoly (norm p bs)
  have tailzero (i : ℕ) (hi : n ≤ i) : (a*b).coeff i = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hn' : as.length ≤ ab.1 ∨ bs.length ≤ ab.2 := by dsimp [n] at hi; omega
    rcases hn' with h | h
    · simp [a,(coeff_bounds p hp as _).2 h]
    · simp [b,(coeff_bounds p hp bs _).2 h]
  have bound (i : ℕ) : (a*b).coeff i < base := by
    by_cases hi : n ≤ i
    · rw [tailzero i hi]; exact Nat.succ_pos _
    · rw [coeff_mul]
      have hsum : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i, a.coeff ab.1 * b.coeff ab.2 ≤
          ∑ _ab ∈ Finset.HasAntidiagonal.antidiagonal i, p*p :=
        Finset.sum_le_sum (fun ab _ => Nat.mul_le_mul (coeff_bounds p hp as _).1 (coeff_bounds p hp bs _).1)
      have hh : ∑ _ab ∈ Finset.HasAntidiagonal.antidiagonal i, p*p = (i+1)*(p*p) := by simp
      rw [hh] at hsum
      exact Nat.lt_succ_of_le (hsum.trans (Nat.mul_le_mul_right _ (by omega : i+1 ≤ n+1)))
  change npoly (unpack base n (pack p base as * pack p base bs)) = a*b
  have he : (a*b).eval base = pack p base as * pack p base bs := by simp [a,b,eval_norm]
  rw [← he]
  exact unpack_spec base n _ (Nat.succ_pos _) bound tailzero

end PackedConvolution
namespace FibonacciCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220947 PackedConvolution

theorem poly_fromNat (p : ℕ) (as : List ℕ) :
    (npoly as).map (Nat.castRingHom (ZMod p)) = poly p as := by
  induction as with
  | nil => simp [npoly,poly]
  | cons a as ih => simp [npoly,poly,ih]

theorem poly_norm (p : ℕ) (as : List ℕ) : poly p (norm p as) = poly p as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change C (((a%p : ℕ)) : ZMod p) + X * poly p (norm p as) = _
    rw [ZMod.natCast_mod,ih,poly]

theorem poly_convolution (p : ℕ) (hp : 0 < p) (a b : List ℕ) :
    poly p (convolution p a b) = poly p a * poly p b := by
  rw [← poly_fromNat, convolution_spec p hp,Polynomial.map_mul,poly_fromNat,poly_fromNat,
    poly_norm,poly_norm]

theorem unpack_length (base n z : ℕ) : (unpack base n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

/-- Multiplication modulo X^m-u*X-v, using just two scaled additions after convolution. -/
def sparseMul (p m u v : ℕ) (a b : List ℕ) : List ℕ :=
  let ab := convolution p a b
  let hi := ab.drop m
  add p (ab.take m) (add p (scale p v hi) (0::scale p u hi))

theorem sparseMul_sound {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (m u v : ℕ)
    (hm : 1 ≤ m) (a b : List ℕ) (ha : a.length = m) (hb : b.length = m)
    (hs : AdjoinRoot.mk f (X^m) = AdjoinRoot.mk f (C (v : ZMod p)+X*C (u : ZMod p))) :
    (sparseMul p m u v a b).length = m ∧
      AdjoinRoot.mk f (poly p (sparseMul p m u v a b)) = AdjoinRoot.mk f (poly p a * poly p b) := by
  let ab := convolution p a b
  have lab : ab.length = m+m-1 := by simp [ab,convolution,unpack_length,ha,hb]
  have low : (ab.take m).length = m := by rw [List.length_take,lab]; omega
  have high : (ab.drop m).length = m-1 := by rw [List.length_drop,lab]; omega
  constructor
  · change (add p (ab.take m) (add p (scale p v (ab.drop m)) (0::scale p u (ab.drop m)))).length = m
    simp only [add_length,scale,List.length_cons,List.length_map,low,high]
    omega
  · have e := poly_append p (ab.take m) (ab.drop m)
    rw [List.take_append_drop,low] at e
    rw [← poly_convolution p (Fact.out : p.Prime).pos]
    change AdjoinRoot.mk f (poly p (add p (ab.take m)
      (add p (scale p v (ab.drop m)) (0::scale p u (ab.drop m))))) = AdjoinRoot.mk f (poly p ab)
    rw [e,poly_add,poly_add,poly_scale,poly,poly_scale]
    simp only [Nat.cast_zero,map_zero,zero_add,map_add,map_mul]
    rw [hs]
    simp only [map_add,map_mul]
    ring

-- Sparse Fibonacci polynomial identity from @AssamTx, note #906555.
theorem fib_sparse (p n : ℕ) :
    f p n * (X^2-X-1) = X^(n+2) - C (Nat.fib (n+2) : ZMod p)*X - C (Nat.fib (n+1) : ZMod p) := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [fib_succ,add_mul]
    rw [show f p n * X * (X^2-X-1) = (f p n * (X^2-X-1))*X by ring,ih]
    rw [Nat.fib_add_two (n := n+1),Nat.cast_add,map_add]
    rw [show n+1+2 = (n+2)+1 by omega,pow_succ _ (n+2)]
    ring

theorem sparse_relation (p n : ℕ) :
    AdjoinRoot.mk (f p n) (X^(n+2)) =
      AdjoinRoot.mk (f p n) (C (Nat.fib (n+1) : ZMod p)+X*C (Nat.fib (n+2) : ZMod p)) := by
  have h := congrArg (AdjoinRoot.mk (f p n)) (fib_sparse p n)
  simp only [map_mul,AdjoinRoot.mk_self,zero_mul,map_sub] at h
  simp only [map_add,map_mul]
  linear_combination -h

end FibonacciCertificate
namespace FibonacciCertificate
open Polynomial DensePolynomial PackedConvolution

def rawPack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a+b*rawPack b as

theorem rawPack_eval (b : ℕ) (as : List ℕ) : rawPack b as = (npoly as).eval b := by
  induction as with
  | nil => simp [rawPack,npoly]
  | cons a as ih => simp [rawPack,npoly,ih]

theorem rawPack_append (b : ℕ) (as bs : List ℕ) :
    rawPack b (as++bs) = rawPack b as + b^as.length*rawPack b bs := by
  induction as with
  | nil => simp [rawPack]
  | cons a as ih => simp only [List.cons_append,rawPack,List.length_cons,ih,pow_succ]; ring

theorem rawPack_lt_pow {b : ℕ} (_hb : 0 < b) (as : List ℕ) (h : ∀ a ∈ as, a < b) :
    rawPack b as < b^as.length := by
  induction as with
  | nil => simp [rawPack]
  | cons a as ih =>
    have hh := ih (fun v hv => h v (by simp [hv]))
    have ha := h a List.mem_cons_self
    have hu := Nat.mul_le_mul_left b hh
    simp only [rawPack,List.length_cons,pow_succ']
    nlinarith

theorem unpack_rawPack {b : ℕ} (hb : 0 < b) (as : List ℕ) (h : ∀ a ∈ as, a < b) :
    unpack b as.length (rawPack b as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    simp only [List.length_cons,rawPack,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ha,zero_add]
    rw [ih (fun v hv => h v (by simp [hv]))]

theorem unpack_bound (b n z : ℕ) (hb : 0 < b) : ∀ a ∈ unpack b n z, a < b := by
  induction n generalizing z with
  | zero => simp [unpack]
  | succ n ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.mod_lt _ hb
    · exact ih _ _ h

theorem raw_add_le {a b : List ℕ} {u v : ℕ} (ha : ∀ x ∈ a, x ≤ u) (hb : ∀ x ∈ b, x ≤ v) :
    ∀ x ∈ add 0 a b, x ≤ u+v := by
  induction a generalizing b with
  | nil => intros; apply Nat.le_trans (hb _ ‹_›); omega
  | cons x xs ih =>
    cases b with
    | nil => intros; apply Nat.le_trans (ha _ ‹_›); omega
    | cons y ys =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · have := ha x List.mem_cons_self
        have := hb y List.mem_cons_self
        simp only [Nat.mod_zero]; omega
      · exact ih (fun a h => ha a (by simp [h])) (fun b h => hb b (by simp [h])) _ ht

theorem raw_scale_le {a : List ℕ} {u : ℕ} (k : ℕ) (ha : ∀ x ∈ a, x ≤ u) :
    ∀ x ∈ scale 0 k a, x ≤ k*u := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simpa only [Nat.mod_zero] using Nat.mul_le_mul_left k (ha y hy)

theorem raw_add_pack (base : ℕ) (a b : List ℕ) :
    rawPack base (add 0 a b) = rawPack base a + rawPack base b := by
  induction a generalizing b with
  | nil => simp [add,rawPack]
  | cons x xs ih =>
    cases b with
    | nil => simp [add,rawPack]
    | cons y ys => simp [add,rawPack,ih]; ring

theorem raw_scale_pack (base k : ℕ) (a : List ℕ) :
    rawPack base (scale 0 k a) = k*rawPack base a := by
  induction a with
  | nil => simp [scale,rawPack]
  | cons x xs ih =>
    change (k*x)%0 + base*rawPack base (scale 0 k xs) = _
    rw [Nat.mod_zero,ih,rawPack]; ring

theorem raw_poly_add (p : ℕ) (a b : List ℕ) :
    poly p (add 0 a b) = poly p a + poly p b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons x xs ih =>
    cases b with
    | nil => simp [add,poly]
    | cons y ys => simp [add,poly,ih]; ring

theorem raw_poly_scale (p k : ℕ) (a : List ℕ) :
    poly p (scale 0 k a) = C (k : ZMod p)*poly p a := by
  induction a with
  | nil => simp [scale,poly]
  | cons x xs ih =>
    change C (((k*x)%0:ℕ):ZMod p) + X*poly p (scale 0 k xs) = _
    rw [Nat.mod_zero,ih,poly,Nat.cast_mul,map_mul]; ring

def packedMul (p m u v : ℕ) (a b : List ℕ) : List ℕ :=
  let base := (1+u+v)*((m+m)*(p*p))+1
  let cutoff := base^m
  let z := pack p base a * pack p base b
  let w := z%cutoff + (v+base*u)*(z/cutoff)
  norm p (unpack base m w)


theorem packedMul_sound {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (m u v : ℕ)
    (hm : 1 ≤ m) (a b : List ℕ) (ha : a.length = m) (hb : b.length = m)
    (hs : AdjoinRoot.mk f (X^m) = AdjoinRoot.mk f (C (v : ZMod p)+X*C (u : ZMod p))) :
    (packedMul p m u v a b).length = m ∧
      AdjoinRoot.mk f (poly p (packedMul p m u v a b)) = AdjoinRoot.mk f (poly p a * poly p b) := by
  let L := (m+m)*(p*p)
  let B := (1+u+v)*L+1
  let ab := convolution p a b
  let lo := ab.take m
  let hi := ab.drop m
  let mixed := add 0 lo (add 0 (scale 0 v hi) (0::scale 0 u hi))
  have hp := (Fact.out : p.Prime).pos
  have Bpos : 0 < B := Nat.succ_pos _
  have lenAB : ab.length = m+m-1 := by simp [ab,convolution,unpack_length,ha,hb]
  have lenLo : lo.length = m := by rw [List.length_take,lenAB]; omega
  have lenHi : hi.length = m-1 := by rw [List.length_drop,lenAB]; omega
  have lenMixed : mixed.length = m := by
    simp only [mixed,add_length,scale,List.length_cons,List.length_map,lenLo,lenHi]; omega
  have digitsAB : ∀ x ∈ ab, x ≤ L := by
    intro x h
    change x ∈ unpack _ _ _ at h
    have H := unpack_bound _ _ _ (Nat.succ_pos _) x h
    rw [ha,hb,show m+m-1+1=m+m by omega] at H
    exact Nat.le_of_lt_succ H
  have digitsLo : ∀ x ∈ lo, x ≤ L := fun x hx => digitsAB x (List.mem_of_mem_take hx)
  have digitsHi : ∀ x ∈ hi, x ≤ L := fun x hx => digitsAB x (List.mem_of_mem_drop hx)
  have LB : L < B := by
    have h := Nat.mul_le_mul_right L (by omega : 1 ≤ 1+u+v)
    simp only [one_mul] at h
    exact Nat.lt_succ_of_le h
  have mixedBound : ∀ x ∈ mixed, x < B := by
    have hs0 : ∀ x ∈ (0 :: scale 0 u hi), x ≤ u*L := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.zero_le _
      · exact raw_scale_le u digitsHi _ hx
    have HH := raw_add_le digitsLo (raw_add_le (raw_scale_le v digitsHi) hs0)
    intro x hx
    have H := HH x hx
    exact Nat.lt_succ_of_le (H.trans_eq (by ring))
  have loSmall := rawPack_lt_pow Bpos lo (fun x hx => (digitsLo x hx).trans_lt LB)
  rw [lenLo] at loSmall
  have cut : 0 < B^m := pow_pos Bpos _
  let z := pack p B a * pack p B b
  have splitZ : z = rawPack B lo + B^m*rawPack B hi := by
    have H := rawPack_append B lo hi
    rw [lenLo] at H
    have cat : lo++hi=ab := List.take_append_drop _ _
    rw [cat,rawPack_eval,convolution_spec p hp,eval_mul,eval_norm,eval_norm] at H
    exact H
  have loZ : z % B^m = rawPack B lo := by
    rw [splitZ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt loSmall]
  have hiZ : z / B^m = rawPack B hi := by
    rw [splitZ,Nat.add_mul_div_left _ _ cut,Nat.div_eq_of_lt loSmall,zero_add]
  have mixPack : rawPack B mixed = z % B^m + (v+B*u)*(z/B^m) := by
    simp only [mixed,raw_add_pack,raw_scale_pack,rawPack,zero_add,loZ,hiZ]; ring
  have packedEq : packedMul p m u v a b = norm p mixed := by
    change norm p (unpack B m (z%B^m+(v+B*u)*(z/B^m))) = _
    rw [← mixPack,← lenMixed,unpack_rawPack Bpos mixed mixedBound]
  rw [packedEq,poly_norm]
  constructor
  · simpa only [PackedConvolution.norm,List.length_map] using lenMixed
  · have e := poly_append p lo hi
    have cat : lo++hi=ab := List.take_append_drop _ _
    rw [cat,lenLo] at e
    rw [← poly_convolution p hp]
    change AdjoinRoot.mk f (poly p mixed) = AdjoinRoot.mk f (poly p ab)
    simp only [mixed,raw_poly_add,raw_poly_scale,poly,Nat.cast_zero,map_zero,zero_add,e,map_add,map_mul]
    rw [hs]
    simp only [map_add,map_mul]
    ring

end FibonacciCertificate

namespace FibonacciCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220947

def smulVec (p n : ℕ) := packedMul p (n+2) (Nat.fib (n+2)%p) (Nat.fib (n+1)%p)

theorem smulVec_sound (p n : ℕ) [Fact p.Prime] (a b : List ℕ)
    (ha : a.length = n+2) (hb : b.length = n+2) :
    (smulVec p n a b).length = n+2 ∧
      AdjoinRoot.mk (f p n) (poly p (smulVec p n a b)) =
      AdjoinRoot.mk (f p n) (poly p a * poly p b) := by
  apply packedMul_sound _ _ _ _ (by omega) _ _ ha hb
  simpa only [ZMod.natCast_mod] using sparse_relation p n

def spow (p n : ℕ) (a : List ℕ) : List Bool → List ℕ
  | [] => one (n+2)
  | b::bs =>
    let t := spow p n a bs
    let sq := smulVec p n t t
    if b then smulVec p n sq a else sq

theorem spow_sound (p n : ℕ) [Fact p.Prime] (a : List ℕ) (ha : a.length = n+2)
    (bits : List Bool) :
    (spow p n a bits).length = n+2 ∧
      AdjoinRoot.mk (f p n) (poly p (spow p n a bits)) =
        (AdjoinRoot.mk (f p n) (poly p a)) ^ bitValue bits := by
  induction bits with
  | nil => simp [spow,one,poly,poly_zeros,bitValue]
  | cons b bs ih =>
    have sq := smulVec_sound p n _ _ ih.1 ih.1
    rw [map_mul,ih.2,← pow_add] at sq
    cases b with
    | false => simpa only [spow,Bool.false_eq_true,if_false,bitValue,Nat.add_zero,two_mul] using sq
    | true =>
      have t := smulVec_sound p n _ _ sq.1 ha
      rw [map_mul,sq.2] at t
      simpa only [spow,if_true,bitValue,two_mul,pow_succ] using t

def project (p n : ℕ) (a : List ℕ) :=
  add p (a.take n) (mul p (relation p n) (a.drop n) (relation p n))

theorem project_sound (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (a : List ℕ)
    (ha : n ≤ a.length) :
    AdjoinRoot.mk (f p n) (poly p (project p n a)) = AdjoinRoot.mk (f p n) (poly p a) := by
  have e := poly_append p (a.take n) (a.drop n)
  rw [List.take_append_drop,List.length_take,min_eq_left ha] at e
  have hh := relation_sound p n
  rw [relation_length] at hh
  have hm := (mul_sound p _ (relation p n) (a.drop n) (relation p n) rfl
    (by simpa only [relation_length] using hn) (relation_sound p n)).2
  rw [project,poly_add,map_add,hm,e,map_add,map_mul,map_mul,hh]
  ring

def walk (p n : ℕ) (bits : List Bool) (a : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | b::rest => (spow p n a bits == b) && walk p n bits b rest

theorem walk_sound {p n : ℕ} [Fact p.Prime] {bits : List Bool} (hb : bitValue bits = p)
    (rest : List (List ℕ)) (a : List ℕ) (ha : a.length = n+2)
    (hw : walk p n bits a rest = true) (t : ℕ)
    (hval : AdjoinRoot.mk (f p n) (poly p a) = AdjoinRoot.mk (f p n) (X^p^t))
    (d : ℕ) (hd : d ≤ rest.length) :
    let v := (a::rest).getD d []
    v.length = n+2 ∧ AdjoinRoot.mk (f p n) (poly p v) = AdjoinRoot.mk (f p n) (X^p^(t+d)) := by
  induction rest generalizing a t d with
  | nil =>
    have hd0 : d=0 := by simpa using hd
    subst d
    exact ⟨ha,hval⟩
  | cons b rest ih =>
    cases d with
    | zero => exact ⟨ha,hval⟩
    | succ d =>
      simp only [walk,Bool.and_eq_true,beq_iff_eq] at hw
      have hh := spow_sound p n a ha bits
      rw [hw.1,hval,hb,← map_pow,← pow_mul,← pow_succ] at hh
      have k := ih b hh.1 hw.2 (t+1) hh.2 d (by simpa using hd)
      simpa only [List.getD_cons_succ, Nat.add_right_comm t 1 d, Nat.add_assoc] using k

end FibonacciCertificate

namespace FibonacciCertificate
open Polynomial DensePolynomial PackedConvolution OMA.S_oeis_a220947

/-- Packed evaluation of a matrix-vector product. Each digit of the sum is a
coefficient dot product; the radix is larger than every such dot product. -/
def weighted : List ℕ → List ℕ → ℕ
  | a::as, b::bs => a*b + weighted as bs
  | _, _ => 0

def rawLinear (m : ℕ) : List ℕ → List (List ℕ) → List ℕ
  | a::as, b::bs => add 0 (scale 0 a b) (rawLinear m as bs)
  | _, _ => List.replicate m 0

theorem rawPack_zeros (base m : ℕ) : rawPack base (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,rawPack,ih]

theorem rawLinear_pack (b m : ℕ) (as : List ℕ) (cols : List (List ℕ)) :
    rawPack b (rawLinear m as cols) = weighted as (cols.map (rawPack b)) := by
  induction as generalizing cols with
  | nil => simp [rawLinear,weighted,rawPack_zeros]
  | cons a as ih => cases cols <;> simp [rawLinear,weighted,raw_add_pack,raw_scale_pack,ih,rawPack_zeros]

theorem rawLinear_length (m : ℕ) (as : List ℕ) (cols : List (List ℕ))
    (hcols : ∀ c ∈ cols, c.length = m) : (rawLinear m as cols).length = m := by
  induction as generalizing cols with
  | nil => simp [rawLinear]
  | cons a as ih =>
    cases cols with
    | nil => simp [rawLinear]
    | cons c cs =>
      have h := ih cs (fun t ht => hcols t (by simp [ht]))
      simp only [rawLinear,add_length,scale,List.length_map,h,hcols c List.mem_cons_self,max_self]

theorem rawLinear_bound (p m : ℕ) (as : List ℕ) (cols : List (List ℕ))
    (ha : ∀ a ∈ as, a ≤ p) (hc : ∀ c ∈ cols, ∀ b ∈ c, b ≤ p) :
    ∀ x ∈ rawLinear m as cols, x ≤ as.length*(p*p) := by
  induction as generalizing cols with
  | nil => simp [rawLinear]
  | cons a as ih =>
    cases cols with
    | nil => simp [rawLinear]
    | cons c cs =>
      have htail := ih cs (fun x hx => ha x (by simp [hx])) (fun t ht => hc t (by simp [ht]))
      have hcol := raw_scale_le a (hc c List.mem_cons_self)
      have hle := Nat.mul_le_mul_right p (ha a List.mem_cons_self)
      intro x hx
      have hh := raw_add_le hcol htail x hx
      simp only [List.length_cons,Nat.succ_mul]
      omega

def linear (p m : ℕ) (as packedCols : List ℕ) : List ℕ :=
  let base := m*(p*p)+1
  norm p (unpack base m (weighted (norm p as) packedCols))

theorem norm_le (p : ℕ) (hp : 0 < p) (as : List ℕ) : ∀ x ∈ norm p as, x ≤ p := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact (Nat.mod_lt _ hp).le

theorem linear_eq (p m : ℕ) (hp : 0 < p) (as : List ℕ) (cols : List (List ℕ))
    (ha : as.length = m) (hc : ∀ c ∈ cols, c.length = m) :
    linear p m as (cols.map (fun c => pack p (m*(p*p)+1) c)) =
    norm p (rawLinear m (norm p as) (cols.map (norm p))) := by
  let base := m*(p*p)+1
  let cs := cols.map (norm p)
  let a := norm p as
  have ha' : a.length = m := by simp [a,PackedConvolution.norm,ha]
  have hc' : ∀ c ∈ cs, c.length = m := by
    intro c h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    simp [PackedConvolution.norm,hc _ hz]
  have hcb : ∀ c ∈ cs, ∀ z ∈ c, z ≤ p := by
    intro c h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact norm_le p hp v
  have hbound := rawLinear_bound p m a cs (norm_le p hp as) hcb
  rw [ha'] at hbound
  have hl := rawLinear_length m a cs hc'
  have eqcols : cols.map (fun c => pack p base c) = cs.map (rawPack base) := by
    simp [cs,List.map_map,Function.comp_def,rawPack_eval,eval_norm]
  change norm p (unpack base m (weighted a (cols.map (fun c => pack p base c)))) = _
  have hu := unpack_rawPack (Nat.succ_pos _) _ (fun x hx => Nat.lt_succ_of_le (hbound x hx))
  rw [hl] at hu
  rw [eqcols,← rawLinear_pack base m,hu]

end FibonacciCertificate

namespace FibonacciCertificate
open Polynomial DensePolynomial PackedConvolution OMA.S_oeis_a220947

def models {p : ℕ} (f : (ZMod p)[X]) (q y : AdjoinRoot f) : List (List ℕ) → Prop
  | [] => True
  | c::cs => AdjoinRoot.mk f (poly p c) = y ∧ models f q (y*q) cs

def chainMul (p n : ℕ) (base prev : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | v::vs => (smulVec p n prev base == v) && chainMul p n base v vs

theorem chainMul_sound {p n : ℕ} [Fact p.Prime] (base : List ℕ) (hb : base.length=n+2)
    (vs : List (List ℕ)) (prev : List ℕ) (hp : prev.length=n+2)
    (hw : chainMul p n base prev vs = true) :
    (∀ v ∈ prev::vs, v.length=n+2) ∧
    models (f p n) (AdjoinRoot.mk (f p n) (poly p base)) (AdjoinRoot.mk (f p n) (poly p prev)) (prev::vs) := by
  induction vs generalizing prev with
  | nil => simp [models,hp]
  | cons v vs ih =>
    simp only [chainMul,Bool.and_eq_true,beq_iff_eq] at hw
    have H := smulVec_sound p n prev base hp hb
    rw [hw.1,map_mul] at H
    obtain ⟨hl,hh⟩ := ih v H.1 hw.2
    refine ⟨?_,rfl,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact hp
      · exact hl _ h
    · rw [← H.2]
      exact hh

def makeBase (p n : ℕ) (bits : List Bool) := spow p n (xVec (n+2)) bits

def checkBasis (p n : ℕ) (bits : List Bool) : List (List ℕ) → Bool
  | [] => false
  | c::cs => (c == one (n+2)) && chainMul p n (makeBase p n bits) c cs

theorem basis_sound {p n : ℕ} [Fact p.Prime] (bits : List Bool) (hb : bitValue bits = p)
    (cs : List (List ℕ)) (hw : checkBasis p n bits cs = true) :
    (∀ c ∈ cs, c.length=n+2) ∧ models (f p n) (AdjoinRoot.mk (f p n) (X^p)) 1 cs := by
  cases cs with
  | nil => simp [checkBasis] at hw
  | cons c cs =>
    simp only [checkBasis,Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨rfl,hw⟩ := hw
    have hbase := spow_sound p n (xVec (n+2)) (xVec_length _ (by omega)) bits
    rw [poly_xVec,hb,← map_pow] at hbase
    have H := chainMul_sound (makeBase p n bits) hbase.1 cs (one (n+2))
      (by simp [one]) hw
    simpa only [makeBase,hbase.2,one,poly,poly_zeros,mul_zero,add_zero,Nat.cast_one,map_one] using H

theorem linear_frobenius_core {p n : ℕ} [Fact p.Prime] (a : List ℕ)
    (cols : List (List ℕ)) (hl : a.length = cols.length) (y : AdjoinRoot (f p n))
    (h : models (f p n) (AdjoinRoot.mk (f p n) (X^p)) y cols) :
    AdjoinRoot.mk (f p n) (poly p (rawLinear (n+2) (norm p a) (cols.map (norm p)))) =
      y * AdjoinRoot.mk (f p n) ((poly p a)^p) := by
  induction a generalizing cols y with
  | nil =>
    have hp := (Fact.out : p.Prime).ne_zero
    simp [PackedConvolution.norm,rawLinear,poly,poly_zeros,hp]
  | cons a as ih =>
    cases cols with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨h0,h1⟩ := h
      have hh := ih cs hl _ h1
      change AdjoinRoot.mk (f p n) (poly p (add 0 (scale 0 (a%p) (norm p c))
        (rawLinear (n+2) (norm p as) (cs.map (norm p))))) = _
      rw [raw_poly_add,raw_poly_scale,ZMod.natCast_mod,poly_norm,map_add,map_mul,h0,hh]
      rw [poly,add_pow_char,mul_pow,← map_pow,ZMod.pow_card,map_add,map_mul]
      ring

theorem linear_frobenius {p n : ℕ} [Fact p.Prime] (a : List ℕ) (cols : List (List ℕ))
    (ha : a.length=n+2) (hcount : cols.length=n+2) (hc : ∀ c ∈ cols, c.length=n+2)
    (h : models (f p n) (AdjoinRoot.mk (f p n) (X^p)) 1 cols) :
    let pc := cols.map (fun v => pack p ((n+2)*(p*p)+1) v)
    (linear p (n+2) a pc).length = n+2 ∧
    AdjoinRoot.mk (f p n) (poly p (linear p (n+2) a pc)) =
      (AdjoinRoot.mk (f p n) (poly p a))^p := by
  dsimp only
  constructor
  · simp [linear,PackedConvolution.norm,unpack_length]
  · rw [linear_eq p _ (Fact.out : p.Prime).pos _ _ ha hc,poly_norm,
      linear_frobenius_core a cols (ha.trans hcount.symm) 1 h,one_mul,map_pow]

end FibonacciCertificate

namespace FibonacciCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220947
def matrixWalk (p n : ℕ) (pc : List ℕ) (a : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | b::rest => (linear p (n+2) a pc == b) && matrixWalk p n pc b rest

theorem matrixWalk_sound {p n : ℕ} [Fact p.Prime] (cols : List (List ℕ))
    (hcount : cols.length=n+2) (hc : ∀ c ∈ cols, c.length=n+2)
    (hmodel : models (f p n) (AdjoinRoot.mk (f p n) (X^p)) 1 cols)
    (rest : List (List ℕ)) (a : List ℕ) (ha : a.length = n+2)
    (hw : matrixWalk p n (cols.map (fun v => PackedConvolution.pack p ((n+2)*(p*p)+1) v)) a rest = true) (t : ℕ)
    (hval : AdjoinRoot.mk (f p n) (poly p a) = AdjoinRoot.mk (f p n) (X^p^t))
    (d : ℕ) (hd : d ≤ rest.length) :
    let v := (a::rest).getD d []
    v.length = n+2 ∧ AdjoinRoot.mk (f p n) (poly p v) = AdjoinRoot.mk (f p n) (X^p^(t+d)) := by
  induction rest generalizing a t d with
  | nil =>
    have hd0 : d=0 := by simpa using hd
    subst d
    exact ⟨ha,hval⟩
  | cons b rest ih =>
    cases d with
    | zero => exact ⟨ha,hval⟩
    | succ d =>
      simp only [matrixWalk,Bool.and_eq_true,beq_iff_eq] at hw
      have hh := linear_frobenius a cols ha hcount hc hmodel
      dsimp only at hh
      rw [hw.1,hval,← map_pow,← pow_mul,← pow_succ] at hh
      have k := ih b hh.1 hw.2 (t+1) hh.2 d (by simpa using hd)
      simpa only [List.getD_cons_succ, Nat.add_right_comm t 1 d, Nat.add_assoc] using k

def matrixCheck (p n : ℕ) (bits : List Bool) (cols rest : List (List ℕ))
    (inverses : List (ℕ × List ℕ)) : Bool :=
  let states := xVec (n+2) :: rest
  decide (bitValue bits = p) && decide (cols.length = n+2) && checkBasis p n bits cols && decide (rest.length = n) &&
  matrixWalk p n (cols.map (fun v => PackedConvolution.pack p ((n+2)*(p*p)+1) v)) (xVec (n+2)) rest &&
  (project p n (states.getD n []) == xVec n) &&
  (List.range n).all (fun d => if d=0 ∨ ¬ d ∣ n then true else
    inverses.any (fun kv => decide (kv.1 = d) && decide (kv.2.length = n+2) &&
      (project p n (smulVec p n kv.2 (add p (states.getD d []) (minusX p (n+2)))) == one n)))

theorem matrixCheck_sound (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (bits : List Bool)
    (cols rest : List (List ℕ)) (inverses : List (ℕ × List ℕ))
    (hc : matrixCheck p n bits cols rest inverses = true) : Irreducible (f p n) := by
  simp only [matrixCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb,hcount⟩,hbasis⟩,hlen⟩,hw⟩,hfull⟩,hsep⟩ := hc
  let states := xVec (n+2) :: rest
  have state (d : ℕ) (hd : d ≤ n) : (states.getD d []).length = n+2 ∧
      AdjoinRoot.mk (f p n) (poly p (states.getD d [])) = AdjoinRoot.mk (f p n) (X^p^d) := by
    obtain ⟨hl,hm⟩ := basis_sound bits hb cols hbasis
    have H := matrixWalk_sound cols hcount hl hm rest (xVec (n+2)) (xVec_length _ (by omega)) hw 0
      (by simp [poly_xVec]) d (by omega)
    simpa only [Nat.zero_add] using H
  obtain ⟨hm,hdeg⟩ := fib_monic_degree p n
  have hcard : Nat.card (ZMod p) = p := by simp [Nat.card_eq_fintype_card]
  apply FiniteFieldCertificate.irreducible_of_frobenius _ hm (by omega)
  · rw [hcard,hdeg,← AdjoinRoot.mk_eq_mk]
    have H := project_sound p n (by omega) (states.getD n []) (by rw [(state n le_rfl).1]; omega)
    change project p n (states.getD n []) = xVec n at hfull
    rw [hfull,poly_xVec,(state n le_rfl).2] at H
    exact H.symm
  · intro d hd hdvd hlt
    rw [hdeg] at hdvd hlt
    rw [hcard]
    have h := hsep d (List.mem_range.mpr hlt)
    rw [if_neg (by omega : ¬ (d=0 ∨ ¬ d ∣ n))] at h
    obtain ⟨⟨k,v⟩,_,ht⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    let delta := add p (states.getD d []) (minusX p (n+2))
    have hdelta : delta.length = n+2 := by
      simp only [delta,add_length,(state d hlt.le).1,minusX_length p (n+2) (by omega),max_self]
    have delta_eq : AdjoinRoot.mk (f p n) (poly p delta) = AdjoinRoot.mk (f p n) (X^p^d-X) := by
      simp only [delta,poly_add,poly_minusX,map_add,(state d hlt.le).2,map_neg,sub_eq_add_neg]
    have hm := smulVec_sound p n v delta ht.1.2 hdelta
    have hp := project_sound p n (by omega) (smulVec p n v delta) (by rw [hm.1]; omega)
    have hcalc : project p n (smulVec p n v delta) = one n := ht.2
    rw [hcalc,hm.2,map_mul,delta_eq] at hp
    have hone : poly p (one n) = 1 := by simp [one,poly,poly_zeros]
    rw [hone,map_one] at hp
    exact coprime_of_inverse p _ _ _ (by simpa only [mul_comm] using hp.symm)

end FibonacciCertificate

namespace FibonacciCertificate
/-- Rebuild the intermediate vectors between two supplied checkpoints. -/
def advances (step : List ℕ → List ℕ) (prev : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | k+1 => let next := step prev; next :: advances step next k

def withCheckpoints (step : List ℕ → List ℕ) (gap tail : ℕ) (prev : List ℕ) :
    List (List ℕ) → List (List ℕ)
  | [] => advances step prev tail
  | checkpoint::rest => advances step prev (gap-1) ++ checkpoint :: withCheckpoints step gap tail checkpoint rest
end FibonacciCertificate

namespace FibonacciCases

theorem row1 : Irreducible (OMA.S_oeis_a220947.f 2 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hm,hd⟩ := FibonacciCertificate.fib_monic_degree 2 1
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd] <;> rfl

def columns2 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 3 2 v (FibonacciCertificate.makeBase 3 2 [true, true])
  let first := DensePolynomial.one 4
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([].map (PackedConvolution.unpack 3 4))

def trace2 : List (List ℕ) :=
  let packed := columns2.map (PackedConvolution.pack 3 37)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 3 4 v packed)
    10 2 (FibonacciCertificate.xVec 4) ([].map (PackedConvolution.unpack 3 4))

set_option maxRecDepth 8192 in
theorem row2 : Irreducible (OMA.S_oeis_a220947.f 3 2) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 3 2 (by decide)
    [true, true] columns2 trace2 [(1, PackedConvolution.unpack 3 4 7)] (by decide +kernel)

def columns3 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 3 v (FibonacciCertificate.makeBase 2 3 [false, true])
  let first := DensePolynomial.one 5
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([].map (PackedConvolution.unpack 2 5))

def trace3 : List (List ℕ) :=
  let packed := columns3.map (PackedConvolution.pack 2 21)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 5 v packed)
    10 3 (FibonacciCertificate.xVec 5) ([].map (PackedConvolution.unpack 2 5))

set_option maxRecDepth 8192 in
theorem row3 : Irreducible (OMA.S_oeis_a220947.f 2 3) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 3 (by decide)
    [false, true] columns3 trace3 [(1, PackedConvolution.unpack 2 5 2)] (by decide +kernel)

def columns4 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 11 4 v (FibonacciCertificate.makeBase 11 4 [true, true, false, true])
  let first := DensePolynomial.one 6
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([].map (PackedConvolution.unpack 11 6))

def trace4 : List (List ℕ) :=
  let packed := columns4.map (PackedConvolution.pack 11 727)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 11 6 v packed)
    10 4 (FibonacciCertificate.xVec 6) ([].map (PackedConvolution.unpack 11 6))

set_option maxRecDepth 8192 in
theorem row4 : Irreducible (OMA.S_oeis_a220947.f 11 4) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 11 4 (by decide)
    [true, true, false, true] columns4 trace4 [(1, PackedConvolution.unpack 11 6 10276), (2, PackedConvolution.unpack 11 6 9695)] (by decide +kernel)

def columns5 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 3 5 v (FibonacciCertificate.makeBase 3 5 [true, true])
  let first := DensePolynomial.one 7
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([].map (PackedConvolution.unpack 3 7))

def trace5 : List (List ℕ) :=
  let packed := columns5.map (PackedConvolution.pack 3 64)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 3 7 v packed)
    10 5 (FibonacciCertificate.xVec 7) ([].map (PackedConvolution.unpack 3 7))

set_option maxRecDepth 8192 in
theorem row5 : Irreducible (OMA.S_oeis_a220947.f 3 5) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 3 5 (by decide)
    [true, true] columns5 trace5 [(1, PackedConvolution.unpack 3 7 182)] (by decide +kernel)

def columns6 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 6 v (FibonacciCertificate.makeBase 2 6 [false, true])
  let first := DensePolynomial.one 8
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([].map (PackedConvolution.unpack 2 8))

def trace6 : List (List ℕ) :=
  let packed := columns6.map (PackedConvolution.pack 2 33)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 8 v packed)
    10 6 (FibonacciCertificate.xVec 8) ([].map (PackedConvolution.unpack 2 8))

set_option maxRecDepth 8192 in
theorem row6 : Irreducible (OMA.S_oeis_a220947.f 2 6) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 6 (by decide)
    [false, true] columns6 trace6 [(1, PackedConvolution.unpack 2 8 18), (2, PackedConvolution.unpack 2 8 6), (3, PackedConvolution.unpack 2 8 1)] (by decide +kernel)

def columns7 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 7 v (FibonacciCertificate.makeBase 5 7 [true, false, true])
  let first := DensePolynomial.one 9
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([].map (PackedConvolution.unpack 5 9))

def trace7 : List (List ℕ) :=
  let packed := columns7.map (PackedConvolution.pack 5 226)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 9 v packed)
    10 7 (FibonacciCertificate.xVec 9) ([].map (PackedConvolution.unpack 5 9))

set_option maxRecDepth 8192 in
theorem row7 : Irreducible (OMA.S_oeis_a220947.f 5 7) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 7 (by decide)
    [true, false, true] columns7 trace7 [(1, PackedConvolution.unpack 5 9 54660)] (by decide +kernel)

def columns8 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 3 8 v (FibonacciCertificate.makeBase 3 8 [true, true])
  let first := DensePolynomial.one 10
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([].map (PackedConvolution.unpack 3 10))

def trace8 : List (List ℕ) :=
  let packed := columns8.map (PackedConvolution.pack 3 91)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 3 10 v packed)
    10 8 (FibonacciCertificate.xVec 10) ([].map (PackedConvolution.unpack 3 10))

set_option maxRecDepth 8192 in
theorem row8 : Irreducible (OMA.S_oeis_a220947.f 3 8) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 3 8 (by decide)
    [true, true] columns8 trace8 [(1, PackedConvolution.unpack 3 10 669), (2, PackedConvolution.unpack 3 10 1430), (4, PackedConvolution.unpack 3 10 4291)] (by decide +kernel)

def columns9 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 9 v (FibonacciCertificate.makeBase 2 9 [false, true])
  let first := DensePolynomial.one 11
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([1536].map (PackedConvolution.unpack 2 11))

def trace9 : List (List ℕ) :=
  let packed := columns9.map (PackedConvolution.pack 2 45)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 11 v packed)
    10 9 (FibonacciCertificate.xVec 11) ([].map (PackedConvolution.unpack 2 11))

set_option maxRecDepth 8192 in
theorem row9 : Irreducible (OMA.S_oeis_a220947.f 2 9) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 9 (by decide)
    [false, true] columns9 trace9 [(1, PackedConvolution.unpack 2 11 146), (3, PackedConvolution.unpack 2 11 51)] (by decide +kernel)

def columns10 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 11 10 v (FibonacciCertificate.makeBase 11 10 [true, true, false, true])
  let first := DensePolynomial.one 12
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([527430324300].map (PackedConvolution.unpack 11 12))

def trace10 : List (List ℕ) :=
  let packed := columns10.map (PackedConvolution.pack 11 1453)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 11 12 v packed)
    10 0 (FibonacciCertificate.xVec 12) ([11].map (PackedConvolution.unpack 11 12))

set_option maxRecDepth 8192 in
theorem row10 : Irreducible (OMA.S_oeis_a220947.f 11 10) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 11 10 (by decide)
    [true, true, false, true] columns10 trace10 [(1, PackedConvolution.unpack 11 12 8695508183), (2, PackedConvolution.unpack 11 12 9509786999), (5, PackedConvolution.unpack 11 12 20078179764)] (by decide +kernel)

def columns11 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 11 v (FibonacciCertificate.makeBase 5 11 [true, false, true])
  let first := DensePolynomial.one 13
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([1171875037].map (PackedConvolution.unpack 5 13))

def trace11 : List (List ℕ) :=
  let packed := columns11.map (PackedConvolution.pack 5 326)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 13 v packed)
    10 1 (FibonacciCertificate.xVec 13) ([434121598].map (PackedConvolution.unpack 5 13))

set_option maxRecDepth 8192 in
theorem row11 : Irreducible (OMA.S_oeis_a220947.f 5 11) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 11 (by decide)
    [true, false, true] columns11 trace11 [(1, PackedConvolution.unpack 5 13 19439846)] (by decide +kernel)

def columns12 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 41 12 v (FibonacciCertificate.makeBase 41 12 [true, false, false, true, false, true])
  let first := DensePolynomial.one 14
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([18610109510092178689389].map (PackedConvolution.unpack 41 14))

def trace12 : List (List ℕ) :=
  let packed := columns12.map (PackedConvolution.pack 41 23535)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 41 14 v packed)
    10 2 (FibonacciCertificate.xVec 14) ([29677078863167255043318].map (PackedConvolution.unpack 41 14))

set_option maxRecDepth 8192 in
theorem row12 : Irreducible (OMA.S_oeis_a220947.f 41 12) := by
  let : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 41 12 (by decide)
    [true, false, false, true, false, true] columns12 trace12 [(1, PackedConvolution.unpack 41 14 12755576835010345681), (2, PackedConvolution.unpack 41 14 6243557608570655090), (3, PackedConvolution.unpack 41 14 20194829300687617525), (4, PackedConvolution.unpack 41 14 22344738601278447434), (6, PackedConvolution.unpack 41 14 16478873203946911228)] (by decide +kernel)

def columns13 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 181 13 v (FibonacciCertificate.makeBase 181 13 [true, false, true, false, true, true, false, true])
  let first := DensePolynomial.one 15
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([5980791399762539486030321127704512].map (PackedConvolution.unpack 181 15))

def trace13 : List (List ℕ) :=
  let packed := columns13.map (PackedConvolution.pack 181 491416)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 181 15 v packed)
    10 3 (FibonacciCertificate.xVec 15) ([2240888766417385965192950261280995].map (PackedConvolution.unpack 181 15))

set_option maxRecDepth 8192 in
theorem row13 : Irreducible (OMA.S_oeis_a220947.f 181 13) := by
  let : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 181 13 (by decide)
    [true, false, true, false, true, true, false, true] columns13 trace13 [(1, PackedConvolution.unpack 181 15 50178638210011688715537061076)] (by decide +kernel)

def columns14 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 31 14 v (FibonacciCertificate.makeBase 31 14 [true, true, true, true, true])
  let first := DensePolynomial.one 16
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([251793169987724923850780].map (PackedConvolution.unpack 31 16))

def trace14 : List (List ℕ) :=
  let packed := columns14.map (PackedConvolution.pack 31 15377)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 31 16 v packed)
    10 4 (FibonacciCertificate.xVec 16) ([171256745524011778513461].map (PackedConvolution.unpack 31 16))

set_option maxRecDepth 8192 in
theorem row14 : Irreducible (OMA.S_oeis_a220947.f 31 14) := by
  let : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 31 14 (by decide)
    [true, true, true, true, true] columns14 trace14 [(1, PackedConvolution.unpack 31 16 310988372870880742130), (2, PackedConvolution.unpack 31 16 459529852526998436623), (7, PackedConvolution.unpack 31 16 692614098179360396036)] (by decide +kernel)

def columns15 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 73 15 v (FibonacciCertificate.makeBase 73 15 [true, false, false, true, false, false, true])
  let first := DensePolynomial.one 17
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([19756059584644058374984488687504].map (PackedConvolution.unpack 73 17))

def trace15 : List (List ℕ) :=
  let packed := columns15.map (PackedConvolution.pack 73 90594)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 73 17 v packed)
    10 5 (FibonacciCertificate.xVec 17) ([26912520330842200303475723322079].map (PackedConvolution.unpack 73 17))

set_option maxRecDepth 8192 in
theorem row15 : Irreducible (OMA.S_oeis_a220947.f 73 15) := by
  let : Fact (Nat.Prime 73) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 73 15 (by decide)
    [true, false, false, true, false, false, true] columns15 trace15 [(1, PackedConvolution.unpack 73 17 4747240003467995443816003349), (3, PackedConvolution.unpack 73 17 7333051242690991718583167676), (5, PackedConvolution.unpack 73 17 1208074021526031453205252605)] (by decide +kernel)

def columns16 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 89 16 v (FibonacciCertificate.makeBase 89 16 [true, false, false, true, true, false, true])
  let first := DensePolynomial.one 18
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([34231558598468202473173669616627995].map (PackedConvolution.unpack 89 18))

def trace16 : List (List ℕ) :=
  let packed := columns16.map (PackedConvolution.pack 89 142579)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 89 18 v packed)
    10 6 (FibonacciCertificate.xVec 18) ([96265143740341544209637663143045616].map (PackedConvolution.unpack 89 18))

set_option maxRecDepth 8192 in
theorem row16 : Irreducible (OMA.S_oeis_a220947.f 89 16) := by
  let : Fact (Nat.Prime 89) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 89 16 (by decide)
    [true, false, false, true, true, false, true] columns16 trace16 [(1, PackedConvolution.unpack 89 18 2257433748760021903628849669598), (2, PackedConvolution.unpack 89 18 6298680406994040327197867907384), (4, PackedConvolution.unpack 89 18 11447140215718833171817841560492), (8, PackedConvolution.unpack 89 18 10758285906380398578223028970107)] (by decide +kernel)

def columns17 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 17 v (FibonacciCertificate.makeBase 5 17 [true, false, true])
  let first := DensePolynomial.one 19
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([10009765625].map (PackedConvolution.unpack 5 19))

def trace17 : List (List ℕ) :=
  let packed := columns17.map (PackedConvolution.pack 5 476)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 19 v packed)
    10 7 (FibonacciCertificate.xVec 19) ([6765248529018].map (PackedConvolution.unpack 5 19))

set_option maxRecDepth 8192 in
theorem row17 : Irreducible (OMA.S_oeis_a220947.f 5 17) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 17 (by decide)
    [true, false, true] columns17 trace17 [(1, PackedConvolution.unpack 5 19 754833988459)] (by decide +kernel)

def columns18 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 7 18 v (FibonacciCertificate.makeBase 7 18 [true, true, true])
  let first := DensePolynomial.one 20
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([652800300439].map (PackedConvolution.unpack 7 20))

def trace18 : List (List ℕ) :=
  let packed := columns18.map (PackedConvolution.pack 7 981)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 7 20 v packed)
    10 8 (FibonacciCertificate.xVec 20) ([25798120636434260].map (PackedConvolution.unpack 7 20))

set_option maxRecDepth 8192 in
theorem row18 : Irreducible (OMA.S_oeis_a220947.f 7 18) := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 7 18 (by decide)
    [true, true, true] columns18 trace18 [(1, PackedConvolution.unpack 7 20 611388990754462), (2, PackedConvolution.unpack 7 20 1207900212360239), (3, PackedConvolution.unpack 7 20 302099673797535), (6, PackedConvolution.unpack 7 20 999733129401902), (9, PackedConvolution.unpack 7 20 1527118244736634)] (by decide +kernel)

def columns19 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 71 19 v (FibonacciCertificate.makeBase 71 19 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 21
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([441450203727148520433987229411737110151, 369347598042578444307515350037051353025].map (PackedConvolution.unpack 71 21))

def trace19 : List (List ℕ) :=
  let packed := columns19.map (PackedConvolution.pack 71 105862)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 71 21 v packed)
    10 9 (FibonacciCertificate.xVec 21) ([505570332563328591742575620432520187040].map (PackedConvolution.unpack 71 21))

set_option maxRecDepth 8192 in
theorem row19 : Irreducible (OMA.S_oeis_a220947.f 71 19) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 71 19 (by decide)
    [true, true, true, false, false, false, true] columns19 trace19 [(1, PackedConvolution.unpack 71 21 101857928891775439982378161560885625)] (by decide +kernel)

def columns20 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 11 20 v (FibonacciCertificate.makeBase 11 20 [true, true, false, true])
  let first := DensePolynomial.one 22
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([248832, 49929542356].map (PackedConvolution.unpack 11 22))

def trace20 : List (List ℕ) :=
  let packed := columns20.map (PackedConvolution.pack 11 2663)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 11 22 v packed)
    10 0 (FibonacciCertificate.xVec 22) ([6828022538053399937834, 11].map (PackedConvolution.unpack 11 22))

set_option maxRecDepth 8192 in
theorem row20 : Irreducible (OMA.S_oeis_a220947.f 11 20) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 11 20 (by decide)
    [true, true, false, true] columns20 trace20 [(1, PackedConvolution.unpack 11 22 569354111219121094178), (2, PackedConvolution.unpack 11 22 157636428536019536205), (4, PackedConvolution.unpack 11 22 393299373860140045982), (5, PackedConvolution.unpack 11 22 306997173355774309558), (10, PackedConvolution.unpack 11 22 52735662393093688074)] (by decide +kernel)

def columns21 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 29 21 v (FibonacciCertificate.makeBase 29 21 [true, false, true, true, true])
  let first := DensePolynomial.one 23
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([2591012000556667437020370366244679, 719954820542210928400483935937456].map (PackedConvolution.unpack 29 23))

def trace21 : List (List ℕ) :=
  let packed := columns21.map (PackedConvolution.pack 29 19344)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 29 23 v packed)
    10 1 (FibonacciCertificate.xVec 23) ([1732630928268047301262987497375564, 572981671638669692237174291446394].map (PackedConvolution.unpack 29 23))

set_option maxRecDepth 8192 in
theorem row21 : Irreducible (OMA.S_oeis_a220947.f 29 21) := by
  let : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 29 21 (by decide)
    [true, false, true, true, true] columns21 trace21 [(1, PackedConvolution.unpack 29 23 1959897266033970611686964225210), (3, PackedConvolution.unpack 29 23 1028291639749317085042271612752), (7, PackedConvolution.unpack 29 23 4558569004596797758517918699598)] (by decide +kernel)

def columns22 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 22 v (FibonacciCertificate.makeBase 5 22 [true, false, true])
  let first := DensePolynomial.one 24
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([2850, 488125].map (PackedConvolution.unpack 5 24))

def trace22 : List (List ℕ) :=
  let packed := columns22.map (PackedConvolution.pack 5 601)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 24 v packed)
    10 2 (FibonacciCertificate.xVec 24) ([3473345, 664334460].map (PackedConvolution.unpack 5 24))

set_option maxRecDepth 8192 in
theorem row22 : Irreducible (OMA.S_oeis_a220947.f 5 22) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 22 (by decide)
    [true, false, true] columns22 trace22 [(1, PackedConvolution.unpack 5 24 775415417345383), (2, PackedConvolution.unpack 5 24 767337862925258), (11, PackedConvolution.unpack 5 24 789291045153008)] (by decide +kernel)

def columns23 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 193 23 v (FibonacciCertificate.makeBase 193 23 [true, false, false, false, false, false, true, true])
  let first := DensePolynomial.one 25
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([857870433012800575736621149761267874481678064144720100685, 733506380397212443557799433799475872742834351198834068278].map (PackedConvolution.unpack 193 25))

def trace23 : List (List ℕ) :=
  let packed := columns23.map (PackedConvolution.pack 193 931226)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 193 25 v packed)
    10 3 (FibonacciCertificate.xVec 25) ([588238645105406696014435821343744085494015220751672972244, 89861585185946878099445113471101704860053123455584731769].map (PackedConvolution.unpack 193 25))

set_option maxRecDepth 8192 in
theorem row23 : Irreducible (OMA.S_oeis_a220947.f 193 23) := by
  let : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 193 23 (by decide)
    [true, false, false, false, false, false, true, true] columns23 trace23 [(1, PackedConvolution.unpack 193 25 7242069554028880702188905894638348583659412146537349)] (by decide +kernel)

def columns24 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 41 24 v (FibonacciCertificate.makeBase 41 24 [true, false, false, true, false, true])
  let first := DensePolynomial.one 26
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([170450537899812698438002253919930346971978, 284448481823337845886441746134558796442130].map (PackedConvolution.unpack 41 26))

def trace24 : List (List ℕ) :=
  let packed := columns24.map (PackedConvolution.pack 41 43707)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 41 26 v packed)
    10 4 (FibonacciCertificate.xVec 26) ([61249898661035802362097889816802316417516, 689853676065954145199585510226793401759748].map (PackedConvolution.unpack 41 26))

set_option maxRecDepth 8192 in
theorem row24 : Irreducible (OMA.S_oeis_a220947.f 41 24) := by
  let : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 41 24 (by decide)
    [true, false, false, true, false, true] columns24 trace24 [(1, PackedConvolution.unpack 41 26 123692104901833626116958577844856234956), (2, PackedConvolution.unpack 41 26 414409870784865063855421003302654775330), (3, PackedConvolution.unpack 41 26 348617182599727734989695877207810187585), (4, PackedConvolution.unpack 41 26 263684316267047714589122705598916093662), (6, PackedConvolution.unpack 41 26 380815068518505754010913917092187944147), (8, PackedConvolution.unpack 41 26 161450697186583850655072910563537731588), (12, PackedConvolution.unpack 41 26 135295788291614028403660386127102172807)] (by decide +kernel)

def columns25 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 89 25 v (FibonacciCertificate.makeBase 89 25 [true, false, false, true, true, false, true])
  let first := DensePolynomial.one 27
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([15954126575910442276228199008330158896386095586267787, 30114818163529045442497721005752941439450430033955801].map (PackedConvolution.unpack 89 27))

def trace25 : List (List ℕ) :=
  let packed := columns25.map (PackedConvolution.pack 89 213868)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 89 27 v packed)
    10 5 (FibonacciCertificate.xVec 27) ([26740485547105374995750719307802388241631892637527683, 31635430631034473549994139013933991428341578114446623].map (PackedConvolution.unpack 89 27))

set_option maxRecDepth 8192 in
theorem row25 : Irreducible (OMA.S_oeis_a220947.f 89 25) := by
  let : Fact (Nat.Prime 89) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 89 25 (by decide)
    [true, false, false, true, true, false, true] columns25 trace25 [(1, PackedConvolution.unpack 89 27 2057873112707510612600260131489146505676580077298), (5, PackedConvolution.unpack 89 27 680923222936023946458241341133471084982818626839)] (by decide +kernel)

def columns26 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 61 26 v (FibonacciCertificate.makeBase 61 26 [true, false, true, true, true, true])
  let first := DensePolynomial.one 28
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([97491265554530946625780413593579559089098283944855, 82422476817246246969253356471757998398890413501645].map (PackedConvolution.unpack 61 28))

def trace26 : List (List ℕ) :=
  let packed := columns26.map (PackedConvolution.pack 61 104189)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 61 28 v packed)
    10 6 (FibonacciCertificate.xVec 28) ([27914933768373137457830286055560312386979037228381, 70250807142850382853629383331327065308655794721866].map (PackedConvolution.unpack 61 28))

set_option maxRecDepth 8192 in
theorem row26 : Irreducible (OMA.S_oeis_a220947.f 61 26) := by
  let : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 61 26 (by decide)
    [true, false, true, true, true, true] columns26 trace26 [(1, PackedConvolution.unpack 61 28 19085873552679153174171667247941806593098702900), (2, PackedConvolution.unpack 61 28 21406363664681416023176244865041722049336995655), (13, PackedConvolution.unpack 61 28 9461484908427678910673679779334866338484093893)] (by decide +kernel)

def columns27 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 27 v (FibonacciCertificate.makeBase 2 27 [false, true])
  let first := DensePolynomial.one 29
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([1048576, 6144].map (PackedConvolution.unpack 2 29))

def trace27 : List (List ℕ) :=
  let packed := columns27.map (PackedConvolution.pack 2 117)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 29 v packed)
    10 7 (FibonacciCertificate.xVec 29) ([69120, 461257640].map (PackedConvolution.unpack 2 29))

set_option maxRecDepth 8192 in
theorem row27 : Irreducible (OMA.S_oeis_a220947.f 2 27) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 27 (by decide)
    [false, true] columns27 trace27 [(1, PackedConvolution.unpack 2 29 38347922), (3, PackedConvolution.unpack 2 29 2113665), (9, PackedConvolution.unpack 2 29 95319803)] (by decide +kernel)

def columns28 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 43 28 v (FibonacciCertificate.makeBase 43 28 [true, true, false, true, false, true])
  let first := DensePolynomial.one 30
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([59053889108723167694808071415604150815153, 6846319185608189931206352615242811368507935166863].map (PackedConvolution.unpack 43 30))

def trace28 : List (List ℕ) :=
  let packed := columns28.map (PackedConvolution.pack 43 55471)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 43 30 v packed)
    10 8 (FibonacciCertificate.xVec 30) ([8609709517373823481033679762338847721295934348100, 8901659131374840505226422797370581035215930428629].map (PackedConvolution.unpack 43 30))

set_option maxRecDepth 8192 in
theorem row28 : Irreducible (OMA.S_oeis_a220947.f 43 28) := by
  let : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 43 28 (by decide)
    [true, true, false, true, false, true] columns28 trace28 [(1, PackedConvolution.unpack 43 30 3724047065110387038678135136885817120955832617), (2, PackedConvolution.unpack 43 30 4516039745173830051967871099359567983715979609), (4, PackedConvolution.unpack 43 30 4043975362926077808754049090442350341499797855), (7, PackedConvolution.unpack 43 30 2692759417795903050482504113790458534931725942), (14, PackedConvolution.unpack 43 30 3277418140454504895868685416442271244587246934)] (by decide +kernel)

def columns29 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 3 29 v (FibonacciCertificate.makeBase 3 29 [true, true])
  let first := DensePolynomial.one 31
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([205891132094649, 343151886824415, 297398301914493].map (PackedConvolution.unpack 3 31))

def trace29 : List (List ℕ) :=
  let packed := columns29.map (PackedConvolution.pack 3 280)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 3 31 v packed)
    10 9 (FibonacciCertificate.xVec 31) ([266311935120033, 18190002543588].map (PackedConvolution.unpack 3 31))

set_option maxRecDepth 8192 in
theorem row29 : Irreducible (OMA.S_oeis_a220947.f 3 29) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 3 29 (by decide)
    [true, true] columns29 trace29 [(1, PackedConvolution.unpack 3 31 51472783023662)] (by decide +kernel)

def columns30 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 31 30 v (FibonacciCertificate.makeBase 31 30 [true, true, true, true, true])
  let first := DensePolynomial.one 32
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([22126194047529952479622402148825937438452923488, 27819720348471163297248004870896954573669767392, 33105974383357807450714170994707424863107335200].map (PackedConvolution.unpack 31 32))

def trace30 : List (List ℕ) :=
  let packed := columns30.map (PackedConvolution.pack 31 30753)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 31 32 v packed)
    10 0 (FibonacciCertificate.xVec 32) ([32236846178121242386245103287377117988363724246, 20266994232219254081638706095362773488957982591, 31].map (PackedConvolution.unpack 31 32))

set_option maxRecDepth 8192 in
theorem row30 : Irreducible (OMA.S_oeis_a220947.f 31 30) := by
  let : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 31 30 (by decide)
    [true, true, true, true, true] columns30 trace30 [(1, PackedConvolution.unpack 31 32 57613163248477706040947577183899773211141983), (2, PackedConvolution.unpack 31 32 77845359716946999069358181771881566469455612), (3, PackedConvolution.unpack 31 32 342752338003294136396681941614520763751190751), (5, PackedConvolution.unpack 31 32 300427586372873483078039975647632190846995680), (6, PackedConvolution.unpack 31 32 423051478875348765605565637665278040302473503), (10, PackedConvolution.unpack 31 32 137931383050682347857079458552570124701387006), (15, PackedConvolution.unpack 31 32 323111588369496037982869352973799488243800352)] (by decide +kernel)

def columns31 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 13 31 v (FibonacciCertificate.makeBase 13 31 [true, false, true, true])
  let first := DensePolynomial.one 33
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([2247956262251652776006513129370756288, 3770778345591574631440009023715924805, 4084118853265816933774970630494332620].map (PackedConvolution.unpack 13 33))

def trace31 : List (List ℕ) :=
  let packed := columns31.map (PackedConvolution.pack 13 5578)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 13 33 v packed)
    10 1 (FibonacciCertificate.xVec 33) ([4290486657027614155287812637406960183, 2732526205212980115080041427003673772, 4958708073322512242079823904694539418].map (PackedConvolution.unpack 13 33))

set_option maxRecDepth 8192 in
theorem row31 : Irreducible (OMA.S_oeis_a220947.f 13 31) := by
  let : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 13 31 (by decide)
    [true, false, true, true] columns31 trace31 [(1, PackedConvolution.unpack 13 33 13715559527877077185213204794144566)] (by decide +kernel)

def columns32 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 191 32 v (FibonacciCertificate.makeBase 191 32 [true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 34
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([54154693722075816136111295410675174425963594351224448999786504528321860889781, 190537701461855620321362221691111704973099912915916417115814860328613050645735, 1567200636062425292805484277537375963212566768166419473389157338799216670742].map (PackedConvolution.unpack 191 34))

def trace32 : List (List ℕ) :=
  let packed := columns32.map (PackedConvolution.pack 191 1240355)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 191 34 v packed)
    10 2 (FibonacciCertificate.xVec 34) ([190552186039020301705937474526691801489658650688070946859740083582171671224051, 251646329239183856357797336498145418152181223060758360214682343975464999531436, 266047425592492819444552752956275212173097013100915230277910520386141516182245].map (PackedConvolution.unpack 191 34))

set_option maxRecDepth 8192 in
theorem row32 : Irreducible (OMA.S_oeis_a220947.f 191 32) := by
  let : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 191 32 (by decide)
    [true, true, true, true, true, true, false, true] columns32 trace32 [(1, PackedConvolution.unpack 191 34 5717771682295661965746735758902549519868657589048454617160532701663963210), (2, PackedConvolution.unpack 191 34 688514835365285974861591793725643889123044437146218317370491192105025268), (4, PackedConvolution.unpack 191 34 304981381588092812224333244509743842352524762218049084630589600822526476), (8, PackedConvolution.unpack 191 34 6251808499255640356814850676294539990193040053664715620241639467945056047), (16, PackedConvolution.unpack 191 34 5736616391677287817354917337170201337988272274887030558906466921088362781)] (by decide +kernel)

def columns33 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 33 v (FibonacciCertificate.makeBase 2 33 [false, true])
  let first := DensePolynomial.one 35
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([1048576, 96, 100663296].map (PackedConvolution.unpack 2 35))

def trace33 : List (List ℕ) :=
  let packed := columns33.map (PackedConvolution.pack 2 141)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 35 v packed)
    10 3 (FibonacciCertificate.xVec 35) ([27487790612, 7918670004, 29446747384].map (PackedConvolution.unpack 2 35))

set_option maxRecDepth 8192 in
theorem row33 : Irreducible (OMA.S_oeis_a220947.f 2 33) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 33 (by decide)
    [false, true] columns33 trace33 [(1, PackedConvolution.unpack 2 35 2454267026), (3, PackedConvolution.unpack 2 35 3747981051), (11, PackedConvolution.unpack 2 35 1299326364)] (by decide +kernel)

def columns34 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 61 34 v (FibonacciCertificate.makeBase 61 34 [true, false, true, true, true, true])
  let first := DensePolynomial.one 36
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([17143366498303235137494033108835274870873896503563725926813600474, 7105721209266110379634558712910131148416852245860494290273691438, 11448092593330747433774743040598776451252269196221024789903931203].map (PackedConvolution.unpack 61 36))

def trace34 : List (List ℕ) :=
  let packed := columns34.map (PackedConvolution.pack 61 133957)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 61 36 v packed)
    10 4 (FibonacciCertificate.xVec 36) ([17636544537687440285197883767379810790194513384630864144997658725, 309230402729962190156807290457700627981974766916298111006261557, 1799353884206283855209738881826228434365761650689277892613621145].map (PackedConvolution.unpack 61 36))

set_option maxRecDepth 8192 in
theorem row34 : Irreducible (OMA.S_oeis_a220947.f 61 34) := by
  let : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 61 34 (by decide)
    [true, false, true, true, true, true] columns34 trace34 [(1, PackedConvolution.unpack 61 36 1725068710807004205606830449725939495891502482705203516944847), (2, PackedConvolution.unpack 61 36 1559835491734649889509881994786048514739239404573817828898156), (17, PackedConvolution.unpack 61 36 4259417261620352789059864380153854747624800779356852267874398)] (by decide +kernel)

def columns35 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 103 35 v (FibonacciCertificate.makeBase 103 35 [true, true, true, false, false, true, true])
  let first := DensePolynomial.one 37
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([11307571096762719870144031948654487189046312602408752318000076575949462247, 166030177255187141739390987347953729927080446284229299537097501645038922667, 199998228139143240200772666623247561924513652860459394994228784994197304013].map (PackedConvolution.unpack 103 37))

def trace35 : List (List ℕ) :=
  let packed := columns35.map (PackedConvolution.pack 103 392534)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 103 37 v packed)
    10 5 (FibonacciCertificate.xVec 37) ([292383739651820172649203839909058547056772030436253065898921291601208356771, 146420081684101776210140339334471492422906332634974940981590562230297633296, 44207508293923836231103773814019935013902956195311417266672536191788774541].map (PackedConvolution.unpack 103 37))

set_option maxRecDepth 8192 in
theorem row35 : Irreducible (OMA.S_oeis_a220947.f 103 35) := by
  let : Fact (Nat.Prime 103) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 103 35 (by decide)
    [true, true, true, false, false, true, true] columns35 trace35 [(1, PackedConvolution.unpack 103 37 7051574564571211917725248539094051631091530147822934845958364196218419), (5, PackedConvolution.unpack 103 37 24785423649631774950597878341056727337549058964733656865920318277270555), (7, PackedConvolution.unpack 103 37 4231119029672713018702379959134123377467243830950191799325211532963502)] (by decide +kernel)

def columns36 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 97 36 v (FibonacciCertificate.makeBase 97 36 [true, false, false, false, false, true, true])
  let first := DensePolynomial.one 38
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([1142816421795987715956197070974848669382034913744895940356534573343604767655, 702389563613056162680355084804436382186418444135554034896626541059976257031, 59022519481045508655019268348508170286177348499267765615762420602610992899].map (PackedConvolution.unpack 97 38))

def trace36 : List (List ℕ) :=
  let packed := columns36.map (PackedConvolution.pack 97 357543)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 97 38 v packed)
    10 6 (FibonacciCertificate.xVec 38) ([77567301746748213939210016751855485919951496997938811637020160208966173967, 2829275168061739169566847131021644903668083571041568648432888501358784148273, 2231277932590024851394318483022439850117333347100405341276536577497503279048].map (PackedConvolution.unpack 97 38))

set_option maxRecDepth 8192 in
theorem row36 : Irreducible (OMA.S_oeis_a220947.f 97 36) := by
  let : Fact (Nat.Prime 97) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 97 36 (by decide)
    [true, false, false, false, false, true, true] columns36 trace36 [(1, PackedConvolution.unpack 97 38 109444450463530058652027404960879645701303063248930803612657384952901766), (2, PackedConvolution.unpack 97 38 305167909612182901900210801506541110157187988419152019673873336328744192), (3, PackedConvolution.unpack 97 38 209496919808013782413005202429960742771727822225226037789699230812479060), (4, PackedConvolution.unpack 97 38 244763454216076247798085791825774036989796435579367649337165857557724445), (6, PackedConvolution.unpack 97 38 30219050010585889584371566693996446025059208545374369092866643969050633), (9, PackedConvolution.unpack 97 38 234173454799133741063179919360413927102040702025684592828353773285937662), (12, PackedConvolution.unpack 97 38 171623356470325925507647827397429595472668783595992178512906978897660992), (18, PackedConvolution.unpack 97 38 88716743189412895149056245175150189422345424780564960707214180727826470)] (by decide +kernel)

def columns37 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 103 37 v (FibonacciCertificate.makeBase 103 37 [true, true, true, false, false, true, true])
  let first := DensePolynomial.one 39
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([1939743026314498303062889663404653518929956729014365013626521800353041383359846, 1219806965654545908804480851957020190458000572049610600264225474020825378070320, 2750848678076932052840368688103034590923019971171867448152843323664482684439397].map (PackedConvolution.unpack 103 39))

def trace37 : List (List ℕ) :=
  let packed := columns37.map (PackedConvolution.pack 103 413752)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 103 39 v packed)
    10 7 (FibonacciCertificate.xVec 39) ([1794127310366913357127045885715458800958823700053657166260895381397592144070715, 151063252023584970024985418110908573011975758630540800268050441443364115107742, 453410118843965675383654362410006140230559600066321246004423218054882963380625].map (PackedConvolution.unpack 103 39))

set_option maxRecDepth 8192 in
theorem row37 : Irreducible (OMA.S_oeis_a220947.f 103 37) := by
  let : Fact (Nat.Prime 103) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 103 37 (by decide)
    [true, true, true, false, false, true, true] columns37 trace37 [(1, PackedConvolution.unpack 103 39 5183011102900185380441125129982329848929766929040373300015952430452429839)] (by decide +kernel)

def columns38 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 47 38 v (FibonacciCertificate.makeBase 47 38 [true, true, true, true, false, true])
  let first := DensePolynomial.one 40
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([1109560225024820365947919820830390584321020187915754287971657513972, 1726007394595123850453584740920228007680237703680013102744629326417, 6456882508991741447707506186326155867252969067672028062013597361530].map (PackedConvolution.unpack 47 40))

def trace38 : List (List ℕ) :=
  let packed := columns38.map (PackedConvolution.pack 47 88361)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 47 40 v packed)
    10 8 (FibonacciCertificate.xVec 40) ([4909981098765526975493547464150579963778907449519115519876072696769, 3702599804692568358496336460277221603842960938700649879627786329897, 5610729008176668524285394745678451953644539992561247758708114593513].map (PackedConvolution.unpack 47 40))

set_option maxRecDepth 8192 in
theorem row38 : Irreducible (OMA.S_oeis_a220947.f 47 38) := by
  let : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 47 38 (by decide)
    [true, true, true, true, false, true] columns38 trace38 [(1, PackedConvolution.unpack 47 40 503921018243408003174262612948312684888088698440629966923971937), (2, PackedConvolution.unpack 47 40 750172341115675799143856160094899695335617019514706379727529832), (19, PackedConvolution.unpack 47 40 781594517749784809532798028011975658434959927556336725523962469)] (by decide +kernel)

def columns39 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 383 39 v (FibonacciCertificate.makeBase 383 39 [true, true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 41
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([4018624037896843078895633138238731202376231166087651472781595136953249878785010651432404327207527979275916, 3572225005826357714942357747497099710570365649912934140076474254273283053111616707758254288265769954042758, 379405611674594033322704038722471341604934358268348072601569454747920710974055243922800127377239623358423, 3346841008011837534342727212167713215414082838726012131433146005863384171741641936617323905988440672291248].map (PackedConvolution.unpack 383 41))

def trace39 : List (List ℕ) :=
  let packed := columns39.map (PackedConvolution.pack 383 6014250)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 383 41 v packed)
    10 9 (FibonacciCertificate.xVec 41) ([7293356216706173200971240899087435837053058132130677521086422317800447496067837334177647684452183257025523, 6617342693921725378335104468841491327474873404671637280566230955979584096800270341901362471587979976440111, 7553967193261183534277268524187835306884850050286577211939633465418341816985547607176566664118264144987668].map (PackedConvolution.unpack 383 41))

set_option maxRecDepth 8192 in
theorem row39 : Irreducible (OMA.S_oeis_a220947.f 383 39) := by
  let : Fact (Nat.Prime 383) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 383 39 (by decide)
    [true, true, true, true, true, true, true, false, true] columns39 trace39 [(1, PackedConvolution.unpack 383 41 47950351107624233265349569284763221055995950084475111869393800647444169371567387883048642246973791139), (3, PackedConvolution.unpack 383 41 11427859836239646108373406136291896499419144632398297402077072602677809508854545703010191192974174403), (13, PackedConvolution.unpack 383 41 29307713203993313729605383428928755584560612574605541668287449884727626209263911732023534917486255922)] (by decide +kernel)

def columns40 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 367 40 v (FibonacciCertificate.makeBase 367 40 [true, true, true, true, false, true, true, false, true])
  let first := DensePolynomial.one 42
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([13518343736073444989427736267361335545446807837665919760125166165232728823390133455078781587375409859847422, 41144933904673739500849828475247096287237369055278848173918251000289562656398400881530446227649222137126953, 198818580850344881753652899780519439466170540331835213656387993983971366930488896840194912382430558469754725, 493075320136119185059628767831575647827531030791226820436093474225966653177420083253972115773933461200286413].map (PackedConvolution.unpack 367 42))

def trace40 : List (List ℕ) :=
  let packed := columns40.map (PackedConvolution.pack 367 5656939)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 367 42 v packed)
    10 0 (FibonacciCertificate.xVec 42) ([429678519366756844384472304948590591821196613860153834839446329441214058705318093408397872012925235744880637, 277088179557021837886491347820203097852142509750197088196080393066864454344867388243468085419298483966461300, 61201696228004397146336303087972994432374461455609947122907245819341495525225139376463484650383902782782915, 367].map (PackedConvolution.unpack 367 42))

set_option maxRecDepth 8192 in
theorem row40 : Irreducible (OMA.S_oeis_a220947.f 367 40) := by
  let : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 367 40 (by decide)
    [true, true, true, true, false, true, true, false, true] columns40 trace40 [(1, PackedConvolution.unpack 367 42 3483489370487909513835779859669934911903384247077800846455924245218063589339965234559257666067791075520), (2, PackedConvolution.unpack 367 42 2069307926560911835691663428304356402648788741671160295363579338836174969411239494066729273475548729477), (4, PackedConvolution.unpack 367 42 2274873220694824619778719324180035110953983495604776594620008990270746380182576710873401576446341855699), (5, PackedConvolution.unpack 367 42 3306683824736089688179126951692699345889872737143465561980775677669792042449884961686354418897760012974), (8, PackedConvolution.unpack 367 42 2471437215420024018207791774741545438401051458759408668014734048257926612498639074572075849333433549334), (10, PackedConvolution.unpack 367 42 906357668599483397397707413454300623535358036127344865578297175746379197644970310008357333163316785199), (20, PackedConvolution.unpack 367 42 465806891064883743149949655537126116622902056617156401154044764789567928017345575123977854278805622876)] (by decide +kernel)

def columns41 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 89 41 v (FibonacciCertificate.makeBase 89 41 [true, false, false, true, true, false, true])
  let first := DensePolynomial.one 43
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([268223969267949814530910976771024727644084925323441217576672576897970582828932738160, 332854813822909660671220951915616127775013064138000981248751202814303112755174951220, 499904515966106375472293419204694786297092939039708987996147413834971963137370813476, 307654957920116064669028104486232412345883734877283882602840934572484945248239918032].map (PackedConvolution.unpack 89 43))

def trace41 : List (List ℕ) :=
  let packed := columns41.map (PackedConvolution.pack 89 340604)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 89 43 v packed)
    10 1 (FibonacciCertificate.xVec 43) ([151004454949984790576072386224664403342893930391232688623976306401551244921162105679, 209229823204534438588304057085098722352038796158334352938278057832677973221708570672, 384615374632653330787179598868810260066632365693799723724930268344063764309313364199, 452395280404092378573335345384005877174682496140677643991296581549233142653550015239].map (PackedConvolution.unpack 89 43))

set_option maxRecDepth 8192 in
theorem row41 : Irreducible (OMA.S_oeis_a220947.f 89 41) := by
  let : Fact (Nat.Prime 89) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 89 41 (by decide)
    [true, false, false, true, true, false, true] columns41 trace41 [(1, PackedConvolution.unpack 89 43 22332787972490653825159654296684284792089943896341389846321081916125929766230726)] (by decide +kernel)

def columns42 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 17 42 v (FibonacciCertificate.makeBase 17 42 [true, false, false, false, true])
  let first := DensePolynomial.one 44
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([3853775474965752241339348978311406867604791761907234, 13264421658625864197536323044312321730370796971828, 45706434385067016473482027549995443658321436502, 157600759055027801711888443587433282532065864].map (PackedConvolution.unpack 17 44))

def trace42 : List (List ℕ) :=
  let packed := columns42.map (PackedConvolution.pack 17 12717)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 17 44 v packed)
    10 2 (FibonacciCertificate.xVec 44) ([1236946120661814939507653625067446597918979565619186566, 387724090369924554434442958334816383010287100319297314, 265275636191981224319060041538188195939767680843089804, 973130724202286344679260841388677933191601544769527632].map (PackedConvolution.unpack 17 44))

set_option maxRecDepth 8192 in
theorem row42 : Irreducible (OMA.S_oeis_a220947.f 17 42) := by
  let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 17 42 (by decide)
    [true, false, false, false, true] columns42 trace42 [(1, PackedConvolution.unpack 17 44 832247403711049869008051830450841803100010165810294), (2, PackedConvolution.unpack 17 44 1914062085161105359287319652220639476668581578843969), (3, PackedConvolution.unpack 17 44 2713622705063534299664979697372665799716505080441491), (6, PackedConvolution.unpack 17 44 2960972912627608637640269816836714269350519528048009), (7, PackedConvolution.unpack 17 44 644243148354293914489236359227532171793494091102669), (14, PackedConvolution.unpack 17 44 1665254152279893675967939157629333930590877032942915), (21, PackedConvolution.unpack 17 44 4043612639744966366746452669850974630044690044547250)] (by decide +kernel)

def columns43 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 191 43 v (FibonacciCertificate.makeBase 191 43 [true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 45
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([2813859432459502988423202122951221085219288572687543454917816119160522523682743998685878759124006090398, 1129929563283960028623279140210646117449981299638445599350887458778879511136983779136049130226147127048, 933615271220560945068310959640325635602253380477097104707653966991618065270470194066439514239635707487, 1150006744384997282963996190008107359398639416972086617726464278741085941393907265765172215987908293573].map (PackedConvolution.unpack 191 45))

def trace43 : List (List ℕ) :=
  let packed := columns43.map (PackedConvolution.pack 191 1641646)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 191 45 v packed)
    10 3 (FibonacciCertificate.xVec 45) ([1002781922646356237681887048009672891200083366380499325753763650944174928724457302302039786790863423658, 3588501944740932918881010012862522341517038577872976268319056273255943871297546198412790078606722143475, 1479861123233169857050975587301048629580114203796495781761241903675527928813744806275861371491174750146, 3038926220306646063870153674908072428496189954239917179917437749433463202462073579231597375188947427631].map (PackedConvolution.unpack 191 45))

set_option maxRecDepth 8192 in
theorem row43 : Irreducible (OMA.S_oeis_a220947.f 191 43) := by
  let : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 191 43 (by decide)
    [true, true, true, true, true, true, false, true] columns43 trace43 [(1, PackedConvolution.unpack 191 45 59392449277346982943512918889152725469471569269217106659421083612685836964202268815883102236736927)] (by decide +kernel)

def columns44 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1627 44 v (FibonacciCertificate.makeBase 1627 44 [true, true, false, true, true, false, true, false, false, true, true])
  let first := DensePolynomial.one 46
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([1205016484802094588664401586551364258193233206686315835100325418884770151685849643496228303230912638775273632016612172261318848424623869993897007423, 3896997132601592653151705795802948904597249588534882575853130616672706461424098361008417795765646334535602987575407049824017663422151166426457714475, 4692969623840363721440273582443417992600193979286834403449369635088611600581460735569253911750165460035827200680953779440221549803004076396291853456, 3992607905381623577842528155804573685444705957500165856014997350818455286073290717038477667804540352466011353754638952001524617067898393511284103082].map (PackedConvolution.unpack 1627 46))

def trace44 : List (List ℕ) :=
  let packed := columns44.map (PackedConvolution.pack 1627 121767935)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1627 46 v packed)
    10 4 (FibonacciCertificate.xVec 46) ([3851713987815220896138327764035441071216704585674761436927712705380704674562349264872685289504764994229730157205258504916414338036433656675277767241, 1938218195138176155252792221934735545044091480251689976520690506323402610011793696244011922232445388794935433093326275338632100177457209131263773614, 4975731725714547253518104468381773951476942717201976358976888880452024593155674417075919949203423889127860870912719826922311835970261301408554106861, 3009508262050815153861060815471600080959640561226213991814316898101020339906129509008196501150940542211796997195862631524802751399485338649044791491].map (PackedConvolution.unpack 1627 46))

set_option maxRecDepth 8192 in
theorem row44 : Irreducible (OMA.S_oeis_a220947.f 1627 44) := by
  let : Fact (Nat.Prime 1627) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1627 44 (by decide)
    [true, true, false, true, true, false, true, false, false, true, true] columns44 trace44 [(1, PackedConvolution.unpack 1627 46 74725445950056569315597657631997261903127461892258095176775848513195824940191432828514974393331969485267981751984989030424850348137555464316), (2, PackedConvolution.unpack 1627 46 37556607933002599051818189427025764493132159110490951695108287426114410165190568100983013215933197113314030016894721054570251021916601901322), (4, PackedConvolution.unpack 1627 46 1136346721323260461417166008402016688195243249388181374685558378524516335962147177563918493181776657584581273535974549020414094466777173090778), (11, PackedConvolution.unpack 1627 46 1966529844336182379882381940313199625012583281381872084536944904600183683158288081721713671564661575310334486012653413201295655008923821576758), (22, PackedConvolution.unpack 1627 46 138744291559974586376891759066853933157376252450289099397858716173614262032032558982322707245369349091644023938967804753185569041913008248499)] (by decide +kernel)

def columns45 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 193 45 v (FibonacciCertificate.makeBase 193 45 [true, false, false, false, false, false, true, true])
  let first := DensePolynomial.one 47
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([6323984697957394760966540463856957673345594642154189646307173401100024659905919208459398811984185452884, 155813814657292720145061452895204015367237114489762972531675679186104595913839112650777101248606137643413207, 126900700367331481516515559178759405538865820258157331371132141294391766436880719535753397046945362543247964, 219709200050695018540941585435404639207191095056834622605018067056893738748917191450093714092809172700620127].map (PackedConvolution.unpack 193 47))

def trace45 : List (List ℕ) :=
  let packed := columns45.map (PackedConvolution.pack 193 1750704)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 193 47 v packed)
    10 5 (FibonacciCertificate.xVec 47) ([27311840715966227961124198235008928390416224433426378907725740734965178327943624051065390955640376738621777, 145668604934609898360421544516476912311262857778739080044958819606806438602949502984559766758053823091795253, 163588213869882662769082402651837003281174463625717444465159212180756425823229084997134207117273613156442639, 190829550258091858985477554986690726764894875094593295189235132701909284975028546184812337979133586807706778].map (PackedConvolution.unpack 193 47))

set_option maxRecDepth 8192 in
theorem row45 : Irreducible (OMA.S_oeis_a220947.f 193 45) := by
  let : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 193 45 (by decide)
    [true, false, false, false, false, false, true, true] columns45 trace45 [(1, PackedConvolution.unpack 193 47 3794614763861185867651230064298617051158600999314599096369174450635094882102315475522423873079326726371), (3, PackedConvolution.unpack 193 47 3441697205522091226084382281715409210449809793985154774330344121169658505739044855063240455324102764318), (5, PackedConvolution.unpack 193 47 2952870623885451290718199314440958699236355395778450108702826486457512082936081724785321535544955066846), (9, PackedConvolution.unpack 193 47 5887946712531775602113230010915658879758729025217174418301577946166050612337959592211092692826327795028), (15, PackedConvolution.unpack 193 47 3424690427093166596750963858286276975410744719370764814387253393945455788819940994183654884007051738525)] (by decide +kernel)

def columns46 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 163 46 v (FibonacciCertificate.makeBase 163 46 [true, true, false, false, false, true, false, true])
  let first := DensePolynomial.one 48
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([3551583014593452639397590799095307227835463570972679532295113452532568062854659938552666877920758596683070, 9200177342841319113347437130257637551028977379704887702598362792637671681102269915368289185346941634629413, 12022387612938138065980146665346602333471404802594651809693798496969639231241739648585718057292754251523920, 12741993390758806939291923602579338937180581948381218489528472047112279926040742810109289159278242629779077].map (PackedConvolution.unpack 163 48))

def trace46 : List (List ℕ) :=
  let packed := columns46.map (PackedConvolution.pack 163 1275313)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 163 48 v packed)
    10 6 (FibonacciCertificate.xVec 48) ([10300453871702090109261767728547557335081341864033915077310681582680391039262336778823182736267674251564525, 29277232931127356901696267713280589359134997736421816048864796340917577922035927782716849530498368575866, 6892015855738200717113690727543041173923027792750827372500472089016047062135303727495457446524960531754490, 10263348457556742613798789228191810380082176142470105507038775003400331989199853015797143054728495759560728].map (PackedConvolution.unpack 163 48))

set_option maxRecDepth 8192 in
theorem row46 : Irreducible (OMA.S_oeis_a220947.f 163 46) := by
  let : Fact (Nat.Prime 163) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 163 46 (by decide)
    [true, true, false, false, false, true, false, true] columns46 trace46 [(1, PackedConvolution.unpack 163 48 264935845147961108585618124551832994818856991716475525055829601187289101658194348192728063240947066710), (2, PackedConvolution.unpack 163 48 134367561620305581087955147421934677980140581581824886023242090089208010004057613281751673780982872134), (23, PackedConvolution.unpack 163 48 31554447007267922020175196417711937324354287937969244149831471324322290460383225191672084574982812370)] (by decide +kernel)

def columns47 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 47 v (FibonacciCertificate.makeBase 5 47 [true, false, true])
  let first := DensePolynomial.one 49
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([105, 1025, 73250, 488125].map (PackedConvolution.unpack 5 49))

def trace47 : List (List ℕ) :=
  let packed := columns47.map (PackedConvolution.pack 5 1226)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 49 v packed)
    10 7 (FibonacciCertificate.xVec 49) ([11892759749986553620897255452892421, 1743274518010174041586711511640855, 9579233322759058875764684377623569, 13979169857708191238077600018424206].map (PackedConvolution.unpack 5 49))

set_option maxRecDepth 8192 in
theorem row47 : Irreducible (OMA.S_oeis_a220947.f 5 47) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 47 (by decide)
    [true, false, true] columns47 trace47 [(1, PackedConvolution.unpack 5 49 497130617101905492314281721148410)] (by decide +kernel)

def columns48 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 337 48 v (FibonacciCertificate.makeBase 337 48 [true, false, false, false, true, false, true, false, true])
  let first := DensePolynomial.one 50
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([706862273166030937482367439041453484956713637200801872945561884652309909916386021232902068339032596127216631411579378650619833, 247971992900621991590203765553073695104229810465107057777624360035669856173099514806071971883340735500415566485670290636001149, 2019509670230994858334855614431955162546188292864405103347570516341166600544843262644148960723001821543375333515675421380206084, 301312343890761378206040909870299487426170203578060371636039391631010832283301110206575328316854878972731214126936482069974284].map (PackedConvolution.unpack 337 50))

def trace48 : List (List ℕ) :=
  let packed := columns48.map (PackedConvolution.pack 337 5678451)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 337 50 v packed)
    10 8 (FibonacciCertificate.xVec 50) ([2179890051173157710176872986894384431655089319347572002782302955252148074220962686292027095915293372059146003779667951252209551, 628306562097048936634015067248464107023912617111339669778867130274089464789872014557549038309640073046645340634764568567467556, 583310883876349634737460111578589616385944729860213271486023276626826831249794509285879806750934944641573634083374725675964936, 1301972471678024246169135301938349887194752996611571870814314278361238047002317893950484944531498310611459718084754996107618197].map (PackedConvolution.unpack 337 50))

set_option maxRecDepth 8192 in
theorem row48 : Irreducible (OMA.S_oeis_a220947.f 337 48) := by
  let : Fact (Nat.Prime 337) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 337 48 (by decide)
    [true, false, false, false, true, false, true, false, true] columns48 trace48 [(1, PackedConvolution.unpack 337 50 4550219943729938250935700034482961534740575437801094344929814376821858086233711544630391014464441495314512075052524369681), (2, PackedConvolution.unpack 337 50 13819309801713017732748356225289434764578935129336595163425561353829126353388495334658982985620172543680134592550716304036), (3, PackedConvolution.unpack 337 50 19872291381127944170996053616657371281686751885323915592286326840165299231034634708832523729841051391966256773783659470897), (4, PackedConvolution.unpack 337 50 8004415513876172537481884860700095152371684712529860626245358246913019220025981063040300249950057866161351538456975094407), (6, PackedConvolution.unpack 337 50 12559867904228348642736759084148017018073576435904285677018513787902245216334325647252657804773769245638246684936534881426), (8, PackedConvolution.unpack 337 50 9739203469846989598473693221312572257216220426932998957706989660677450261383301881066132132005204327275175009693980753551), (12, PackedConvolution.unpack 337 50 1306948182432487224487367815473204942824981039886482623358266839366616598571343841858271389066442847633310688508692679040), (16, PackedConvolution.unpack 337 50 6420398516820115656652365173326649717640570774008254111554824674653051078289359304455229947979507944099308380847154839441), (24, PackedConvolution.unpack 337 50 5887455517768634941324436548804155688823539157922673754417028888299772844938893341044847350579927631076396185162991546334)] (by decide +kernel)

def columns49 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 349 49 v (FibonacciCertificate.makeBase 349 49 [true, false, true, true, true, false, true, false, true])
  let first := DensePolynomial.one 51
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([3328891108729722433294824131189060864150264944776106415785761045328195202650410014492792041460541288996900490616100351734348495224, 4010809243460293321816386819899024616002912021903715397443330631087074268901235733695019327617447406719395875664256873566923023515, 3688497437618107719447250606765897162429463153002208631994276680307678445368653970310904298203624037752308387195002878212948979942, 3765055684246384657356889933782931846979669738478200812919841507124580588583704579212899577366948566343673102034019304354955055061, 3594025032452267211712332983015999787124637039247871891841031069025917781960742816913999066851502227315490653942792358296049188553].map (PackedConvolution.unpack 349 51))

def trace49 : List (List ℕ) :=
  let packed := columns49.map (PackedConvolution.pack 349 6211852)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 349 51 v packed)
    10 9 (FibonacciCertificate.xVec 51) ([2695413435315731723391521577734062932830480098022123555478515343569159740355285765972739509044898049331429562091478633881400361844, 1424217287224291018160639647909819872472676671495836563261055803087731434792739321934050689144052632428874376677249501227173057262, 1048725015271970404168078338147040114467428531582397642459989461417189603461356975134538207885622240586935306163271257000925340626, 2271942137646022356134405329278936141599176931272200901058300045983979646332461764823624317083963734515779189013051433034680485031].map (PackedConvolution.unpack 349 51))

set_option maxRecDepth 8192 in
theorem row49 : Irreducible (OMA.S_oeis_a220947.f 349 49) := by
  let : Fact (Nat.Prime 349) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 349 49 (by decide)
    [true, false, true, true, true, false, true, false, true] columns49 trace49 [(1, PackedConvolution.unpack 349 51 18765016277670156525608832679432050494586575051281393595936540810727996830204563657462403032579031854500377107363528222402352), (7, PackedConvolution.unpack 349 51 10431460478352974510371227920087337125119046461029460975129119047897962957166005161734808523643955703417877461976078519464486)] (by decide +kernel)

def columns50 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 23 50 v (FibonacciCertificate.makeBase 23 50 [true, true, true, false, true])
  let first := DensePolynomial.one 52
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([3152464062287994783237591956554744656, 27846569390385767719719065805627808640283468918001004849622588478451893, 55028128391885829405872023024048450175, 53669098602647867389419899937117178679394627067233442538916750859312174, 176295131523170053867383641418323418916].map (PackedConvolution.unpack 23 52))

def trace50 : List (List ℕ) :=
  let packed := columns50.map (PackedConvolution.pack 23 27509)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 23 52 v packed)
    10 0 (FibonacciCertificate.xVec 52) ([19188550195026894207204303401726657515285207309444143184797281017285150, 19003078758914205794779447915590452441384440069401773410626639767359810, 53614145458349414278131383554063966969429703628125531590460025961242116, 13245647996847299333128410934572773861235218302602939788965666466226529, 23].map (PackedConvolution.unpack 23 52))

set_option maxRecDepth 8192 in
theorem row50 : Irreducible (OMA.S_oeis_a220947.f 23 50) := by
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 23 50 (by decide)
    [true, true, true, false, true] columns50 trace50 [(1, PackedConvolution.unpack 23 52 93637538085064797900764675236284618775525883044684337711458132916069), (2, PackedConvolution.unpack 23 52 44257678982686378590131409660023939591312946076021097155622982624686), (5, PackedConvolution.unpack 23 52 5216585123009607814809148077129372830178862281629483003916610967348), (10, PackedConvolution.unpack 23 52 101034463095577561219086929913172849865780233736489862529224805369246), (25, PackedConvolution.unpack 23 52 75465863118342597978667585560517162648961502808513324048123112968330)] (by decide +kernel)

def columns51 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 149 51 v (FibonacciCertificate.makeBase 149 51 [true, false, true, false, true, false, false, true])
  let first := DensePolynomial.one 53
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([7903699391774123613272521883692764237558486312275754867192723309103301690180, 9778092277381676522917828749434517667115769422587380308700411239711087645157773549755993588075192389517550276885909, 2092008321677964267421857694652056635060516737346137166491254336846232679988747505006134246486088054052511323543532, 10109911982573588895006075902358809035206256761956128618019619059308280106898045367645713558229283357439928107120812, 6295123082575230142849493479985296567377394167296429758222137515442276430246530406746242914630988825326244998985520].map (PackedConvolution.unpack 149 53))

def trace51 : List (List ℕ) :=
  let packed := columns51.map (PackedConvolution.pack 149 1176654)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 149 53 v packed)
    10 1 (FibonacciCertificate.xVec 53) ([13665464456779630613981429161384377980640549691198905612400686985811265670439447530263664858121832980079411279954758, 5344147829502458244259283307556515060607308325883707992620485332341913352373362047783747652856147592180789756877695, 6120698077706944667807539557342310233541728564602609285657385083952721924793115310799058960177524755688965282237528, 12597179902854804642157345885525551083805654430567321798754600525355987232464609855032625745401423191423894517700017, 1640124835000796984766288223176922787853525433485880881744420929566562115667608849780545737533122074211562269922564].map (PackedConvolution.unpack 149 53))

set_option maxRecDepth 8192 in
theorem row51 : Irreducible (OMA.S_oeis_a220947.f 149 51) := by
  let : Fact (Nat.Prime 149) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 149 51 (by decide)
    [true, false, true, false, true, false, false, true] columns51 trace51 [(1, PackedConvolution.unpack 149 53 509042521248752370116866012174607884877086963465489746601578810583301248193147118954958503407521452745336967598), (3, PackedConvolution.unpack 149 53 2536897113411065900777764721897329055738558170248507721489254801958927331960095252677192905988249053468772709), (17, PackedConvolution.unpack 149 53 217550406663004375781041352194210480973412137732027958224672043161216372160570212724838334993212117623144306865)] (by decide +kernel)

def columns52 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 193 52 v (FibonacciCertificate.makeBase 193 52 [true, false, false, false, false, false, true, true])
  let first := DensePolynomial.one 54
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([2142635431692996782505434142385099014017685854786318981056139809048737197130160816671779717852369918771453152005844800893659, 2507728972542350633555253714414649953333971539326370399126175695591310293585117786316887515116588818849052386149780815853144, 479893244581304240026134310582616051906186992428058287497614614889127214547705044938510372518993889989804014433534815473141, 1850269664733244296168594789535845192510937062463824417052242018627919541863804446943780515123815083491745917216628583395947, 216103009496129902844037985330076073571535195656507689404080989058069704903031435038915650830029761259021590529888131338449].map (PackedConvolution.unpack 193 54))

def trace52 : List (List ℕ) :=
  let packed := columns52.map (PackedConvolution.pack 193 2011447)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 193 54 v packed)
    10 2 (FibonacciCertificate.xVec 54) ([2580807577393618573686348362530563043276713302413230543103560174155217288875236264458084490615469996891385053078105897295706, 887722312000095917876185708913718049169688473157674018316882112662048657586494817620497086111401371624100402802178900790809, 1154654249120913553668890727362878009233579655511315427908535423780037172237865292176004753295425488974142244175318473924196, 1515720327353455170412295955154979893560101713786145342119130504939823489101898183975510461017290159884229850329811400178012, 1025933526681869667132789917074429981404824776140405193120133088427745616294188373280221993082086842244828780725084863550559].map (PackedConvolution.unpack 193 54))

set_option maxRecDepth 8192 in
theorem row52 : Irreducible (OMA.S_oeis_a220947.f 193 52) := by
  let : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 193 52 (by decide)
    [true, false, false, false, false, false, true, true] columns52 trace52 [(1, PackedConvolution.unpack 193 54 57059372625555034708660942336716152685625372906863629103662549390482818295480103516898499030062760605714946851441055115), (2, PackedConvolution.unpack 193 54 52849491891047404737265165161466683847169554650138054318693884436747077717115273857929930890524606632345160877064297720), (4, PackedConvolution.unpack 193 54 40504858913104093138904628097909907047523358863330877383261687836822854780191325382123676360144522611667164329225218934), (13, PackedConvolution.unpack 193 54 30596665682580022585645599347199892397379265752888602096565831846912947023061574227399687949558212761409197980465827547), (26, PackedConvolution.unpack 193 54 58235639680505200699526732567531863899421283586141616523812699092339155018865712171219050988080702864995103016412867803)] (by decide +kernel)

def columns53 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 199 53 v (FibonacciCertificate.makeBase 199 53 [true, true, true, false, false, false, true, true])
  let first := DensePolynomial.one 55
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([353726996325166594533311247002947994132816560652455368699085618001581598867686287758773613145564259937591859, 1810459296328391283002640249477493138600896288226546638187304182102442578150594370863075178298932052598549899211566644268452908, 2140909180970287142817806877588905858459137763442478884560421595411383018022649430573878631081724644128254962606867244799962490, 644081370090360289333558274040814957611545149648129994505683674126053223333166293146461637256404896355352788846252940913602473, 1576983137155134734960056716233083556408546478645698489836619680872449904448919932129362096667278062849350305467752562867471632].map (PackedConvolution.unpack 199 55))

def trace53 : List (List ℕ) :=
  let packed := columns53.map (PackedConvolution.pack 199 2178056)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 199 55 v packed)
    10 3 (FibonacciCertificate.xVec 55) ([2698186195777041637224745604724992613224780285830698673501731405029816827948416453492935525307747128869120088707835259187494174, 1015196600767143136545175985285693211873597340228229441405151646317769173926206400596317376819751471350835892028971382647371353, 2293084680368807823944631941091720252899125933020409908776611951363637275215517404095406158194141047832607102777246620147439734, 557407524445841784405677006576112017909089785373138309324260910280011716460502782665077103767916983570449033517184915026749455, 1974616389517399044439986197899365166581705684333815602620143164736368159078323285645774760426782244757442649652906672117313257].map (PackedConvolution.unpack 199 55))

set_option maxRecDepth 8192 in
theorem row53 : Irreducible (OMA.S_oeis_a220947.f 199 53) := by
  let : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 199 53 (by decide)
    [true, true, true, false, false, false, true, true] columns53 trace53 [(1, PackedConvolution.unpack 199 55 34103081375271879229061842488837983567113989561063207730633780769922729435919536133334180963408929142560298090774220456744)] (by decide +kernel)

def columns54 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 233 54 v (FibonacciCertificate.makeBase 233 54 [true, false, false, true, false, true, true, true])
  let first := DensePolynomial.one 56
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([1916848664625759219621066852152995687581289731936848391276484752407995693185319344502461066341161016198088321747447131418805702029212, 3099261698183553396840884746536980040966702520101309591284269493518739862134497635962572572809271208328590578092281276936714644863678, 2761541732307983591044752571907261691592622671018096451722821836517224587815392287302796385354523751316825952960403456701374364766019, 2187941757801919226500937741052596304076784861917551745504936871964209606683662771764916249031907697758200280932819507726112649454996, 1140252111802456277486968859833503580317014070341616229484315903533357976058027796436387948266552958960484513556591251281204947618373].map (PackedConvolution.unpack 233 56))

def trace54 : List (List ℕ) :=
  let packed := columns54.map (PackedConvolution.pack 233 3040185)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 233 56 v packed)
    10 4 (FibonacciCertificate.xVec 56) ([1303133140220572720911184560401871765622908276592334633289284318969791323717092928578254171261228973207760587864377426025283018970865, 827916865230389335574800661159996189348830655367978754585711149101701167729258444379384030338525428960335429386046890541749045958486, 2116369459994040399184846576115142525402954025571053679168016656041734913472959370455338454791650808889046221602933129995406887105374, 2425587174836712515861150565398889784517488038303684806764644761662436706842261445075014296559566329780335032551405964287285667320932, 345759567073254406336237573735536038013595164409785832418807238426115692333355735928256005655066761787404053620138744661425484154628].map (PackedConvolution.unpack 233 56))

set_option maxRecDepth 8192 in
theorem row54 : Irreducible (OMA.S_oeis_a220947.f 233 54) := by
  let : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 233 54 (by decide)
    [true, false, false, true, false, true, true, true] columns54 trace54 [(1, PackedConvolution.unpack 233 56 48860245972884100277266743561070861976561315349728334080671890432363369590478479743732604356215463771190686142842143702873794240), (2, PackedConvolution.unpack 233 56 29582661970928780964256373994843677874916238537535123654329155407645838303979826561586156520234076153940073259811404658717335537), (3, PackedConvolution.unpack 233 56 27223027155822842377317901297282383529275105119781192705813150619704082201595831363219192916915177749003427788598307018925786797), (6, PackedConvolution.unpack 233 56 52139223036044540317406398674161864055448504124886401625685943335516894286273770493225463285027962616084930088251690860796041196), (9, PackedConvolution.unpack 233 56 32122729732661889050319362872549248684472762579084230871879663451703191643361497089633650724975149386017996429043651932248165750), (18, PackedConvolution.unpack 233 56 48617047196751233491603447515311415904649637423193399767644908848148212354387347493913546505159336952618678812274323718480787735), (27, PackedConvolution.unpack 233 56 64545974525402306042605066228414959528990484382031242995600479297478214484808605920887254895128881287664996713574380330860151514)] (by decide +kernel)

def columns55 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 173 55 v (FibonacciCertificate.makeBase 173 55 [true, false, true, true, false, true, false, true])
  let first := DensePolynomial.one 57
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([910110303561882880535786957010619973831008591129689730948328290632989469150350973631596163544279518739891714449879, 6668526380625973383376564727482932552603950965293922428582613145633808043441398258269216333350182581825523842088634191743537954, 2081800457403565017297101887397141037447811872630323753267200143514799662509094185777950284285429312934354616433541062460079978, 14780495444170860527231832162342250143648018373882087219010494196919456525902055535823051229589734374488761334660300481313953196, 6578246169895228434985990042173745823064926976432260891001814463145425626130638735363515588588148313904441690789045942399428635].map (PackedConvolution.unpack 173 57))

def trace55 : List (List ℕ) :=
  let packed := columns55.map (PackedConvolution.pack 173 1705954)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 173 57 v packed)
    10 5 (FibonacciCertificate.xVec 57) ([786793942851858479282421866914634294289151362028749182632500948154983602909269180911181823877794015059313968207121418071831076, 16115456104246221452927840246999693976612517197060774599113840761512410239316890595412718390676250355710343372051513595696066975, 10672811646245392042612118652320552946019954876794925518782430051990750824805313592934641787455611160913611607161455094775649001, 6152250679453685252638297730426677569726162903800057272768550857483095933108724930971751999857334289559631116410186207251317912, 16700680787627806942397736004022035443761729907960743339032866867513312789868274601337017393887185886380330093846932392250582420].map (PackedConvolution.unpack 173 57))

set_option maxRecDepth 8192 in
theorem row55 : Irreducible (OMA.S_oeis_a220947.f 173 55) := by
  let : Fact (Nat.Prime 173) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 173 55 (by decide)
    [true, false, true, true, false, true, false, true] columns55 trace55 [(1, PackedConvolution.unpack 173 57 1072450866904905462961654087113809488558111511439170791849321945869733460251595845124053809751317655181426769005770324704100), (5, PackedConvolution.unpack 173 57 1067112432247813113682638036239660500592338850963008275792539804332190946363864320846985637872302205192416586127664961179936), (11, PackedConvolution.unpack 173 57 793922475858352422020743876021781690917364559443030584985420801698817329052582863457096538718839377854961827704741235774048)] (by decide +kernel)

def columns56 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 617 56 v (FibonacciCertificate.makeBase 617 56 [true, false, false, true, false, true, true, false, false, true])
  let first := DensePolynomial.one 58
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([597753014942082324417923472238951996921071322099679948783591458412913462519382380177819390411760679469909971023957851464316032563063035584608352456180742367162950, 321612490995194797672504612106938708898773943673783315229693965724502858287710227212819804481184924438861173748347103191968525005797781479133193199309165947756778, 467319181027617886915275222486455014078357724201425300604115955010320509522338379546811364097771483709163235052360306622786955829024403931139552904849929985462596, 156551007038871759063346515460574032449299891799186814005992974343637810293833733239313496534442767651801397692087026417599630244053084237558592848010507696199751, 542724904100720826253505044959412316528923223876615135752099944472298494363432289859210275593894243818246423427337240981485291408845406207534813869931459295512223].map (PackedConvolution.unpack 617 58))

def trace56 : List (List ℕ) :=
  let packed := columns56.map (PackedConvolution.pack 617 22079963)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 617 58 v packed)
    10 6 (FibonacciCertificate.xVec 58) ([341682613192956468450918634765914990957221876970234230407042412491244087393324363251754853833293674277805545675994158044717822425424115039098496681258277006267956, 663274764822714207040655088961168255468563312470842203130110049230257480642569990690359888663278415360262651792201392059875338518880539072578193847059051366226713, 90337725016270263156849803679522258370882502431938598686723635674418797539177283150791442475703795797904221414749074026982412310769455495248011885841299739980761, 93587177069554654966640805628175978974917492301422828542457624136132001037376227534222373970225095788332662410675243843964260331610705304268492495554899400278535, 573532188757187211723225255437192541553221716870839824506667265667342391323234317755307431171321418717633411289498050054049027801561218680299507659329092009122011].map (PackedConvolution.unpack 617 58))

set_option maxRecDepth 8192 in
theorem row56 : Irreducible (OMA.S_oeis_a220947.f 617 56) := by
  let : Fact (Nat.Prime 617) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 617 56 (by decide)
    [true, false, false, true, false, true, true, false, false, true] columns56 trace56 [(1, PackedConvolution.unpack 617 58 1321958032548004191659383446690806783390122580857307116414344948565520779770643468455855844347223069184322809426137846913073471474363416398221246679853447664), (2, PackedConvolution.unpack 617 58 494001386787759911166172149686361307039208053745316831433902428005228155475918470926509719875678565472754184634982761030934903634087229502733062116942582889), (4, PackedConvolution.unpack 617 58 308001679446650601398452251606914404129770750594804508177771514251940302636488841424839933759232776910931492650804164659801394763623529374347975702194370902), (7, PackedConvolution.unpack 617 58 1089091303993409366854137430757038617327169595482357956584565096101916535981989817470626980855944945436072175436402969211396113264785089628108205913053870601), (8, PackedConvolution.unpack 617 58 464144944469487617394086808592462851219290024065380773711410585348040897052290892474913008690776574213124356065347908737676233998057620667888185054578984469), (14, PackedConvolution.unpack 617 58 705330121688533969405889767698996264307492435376460339260465329032238342345829930344206366298261886069981586689739673778300026122631568899026495371163694922), (28, PackedConvolution.unpack 617 58 1008810652544353675104337943092490216451898385546592191839648823029270615161303610757050941486565160514348262456875907094295766567000973838768631631712895349)] (by decide +kernel)

def columns57 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 593 57 v (FibonacciCertificate.makeBase 593 57 [true, false, false, false, true, false, true, false, false, true])
  let first := DensePolynomial.one 59
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([24558902670252518649238728417400279885193675109028475060054400869832850237559918772280389632954443584268533682077669889403849026050725970951269761420085414802472948, 22569335947033944370418769477868674087504109746763922624864318697726349498127723431426250013256464365987644420331995399467547107815556649035233729607986062962234043, 32129932114940789381814366164727989712818447147107389156697816209933911027388636927298988751032116188601233155853190872019057300006381707788256755456971488472530544, 11093383080942917745573982572706642089683130793052269706504634144881480570463814143887861679572683894332209615130997537358277705838673164934810729757028856067814226, 19130535953995223668255815415949857747494900286997907356408567279014144764590598854262070139741903274175193940005729465283479974745950010438292863395593589943855245].map (PackedConvolution.unpack 593 59))

def trace57 : List (List ℕ) :=
  let packed := columns57.map (PackedConvolution.pack 593 20747292)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 593 59 v packed)
    10 7 (FibonacciCertificate.xVec 59) ([31654657496046391200599615806833477180908349964541579449278442594941541676276862841126955236439524897367670220039073438535948956819258869998558798623761828928553257, 7637095068003875621533797532824288345359589741161605046751325586078478319262818653197114811778018536682738426001207002536142406694552263985396030104891491714689469, 4801793669565912274054951904620632223493210761876826855098617326442269843846039733347165213545456559634193903385561843195446831423232320227849129755629537338438908, 26229225922392877202715070219140554995177260685494111734063099438776348158842318233656129470165249815437321405282271147678457702829662089614120859042844529742304690, 21694636823655221610235332933294127305414247850314239884024347622946267366603407761674431458279810656304062185614675699592947460373547366108642027937473713026451662].map (PackedConvolution.unpack 593 59))

set_option maxRecDepth 8192 in
theorem row57 : Irreducible (OMA.S_oeis_a220947.f 593 57) := by
  let : Fact (Nat.Prime 593) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 593 57 (by decide)
    [true, false, false, false, true, false, true, false, false, true] columns57 trace57 [(1, PackedConvolution.unpack 593 59 5740524112562759858526834623700240665896970780974860698408115503101651050846492568460230546010104161667555657501081996913388636436708562051188708709504656264), (3, PackedConvolution.unpack 593 59 17242975505732874748515037666274599283674062686825073823868744166594676519310276182473578371536585979066156238854107920423157433269588622170033318651858331292), (19, PackedConvolution.unpack 593 59 110955567709303017159343247416674283097405076779075257574162739410436136165291575055807206288015251751687468009944958384760044928010235195569375749478153094491)] (by decide +kernel)

def columns58 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 59 58 v (FibonacciCertificate.makeBase 59 58 [true, true, false, true, true, true])
  let first := DensePolynomial.one 60
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([351439745896368047148978277124516826702073002496024928004238782605025942660333003168896786904176551061940, 404133619870334406972329792119355894565862409482297312275036549364647444265294079575170257791441778675100, 455308068429968790824350451427118525915487736374103406184502583534697063875336835859781545989300035375980, 504872351386369205208213968246788889302645017980487945891714121462812996929886236297134158568893927604020, 557945045698083615874844301808559976857190743192904880552145114125732537153681861783756946107721194006320].map (PackedConvolution.unpack 59 60))

def trace58 : List (List ℕ) :=
  let packed := columns58.map (PackedConvolution.pack 59 208861)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 59 60 v packed)
    10 8 (FibonacciCertificate.xVec 60) ([499241846126779057825230352611052243736572053908143171024653857160606046750101741281261899019984728107536, 485409824351506996298433544942821034934681058835277207979183614900797561354536302278842419343080428189679, 594543357850344450897073946396023752367924551914939178442443018585671090526704279009368313161430289621119, 507724893764721095746577792495473546017629368343656061703593603922614576336754976569254497343965363245416, 585346124309283801371878952569849557537182686304653864687075922941633399718684017525141277736104972738936].map (PackedConvolution.unpack 59 60))

set_option maxRecDepth 8192 in
theorem row58 : Irreducible (OMA.S_oeis_a220947.f 59 58) := by
  let : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 59 58 (by decide)
    [true, true, false, true, true, true] columns58 trace58 [(1, PackedConvolution.unpack 59 60 271165136437079477073959378641823012620105849087748381275711342546324083440517522030008814234028455179), (2, PackedConvolution.unpack 59 60 364092657168549591298222680375500488785313541298167434469422250532160796094942306984687530799416012332), (29, PackedConvolution.unpack 59 60 2786302442368776129656444389396525062631439823137819551824404096012392558520328894336018204185517782219)] (by decide +kernel)

def columns59 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 113 59 v (FibonacciCertificate.makeBase 113 59 [true, false, false, false, true, true, true])
  let first := DensePolynomial.one 61
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([50363685960494636714654906978075135516473254204780370426522290782339450016727310498716259335259766732834, 286598220044119010894373584443595759221074877770809308156453034468081772966947715649, 99555495510215187431567741803590369018726673523321845870103668196086719704442100830343684590906829232832351556786399677984698, 52383087438529103735191927645570819500460584500058622348791815692937564771606785607114663243069141054477237000432858665913906, 130259928985159940722125998366998597419035766498619950851017519349153896273375763660486020605683399853385528868890281474915255, 28427816363597233431914494539200623877356840472526977971917254996420870352125276085449960852786119133591465285469971688936360].map (PackedConvolution.unpack 113 61))

def trace59 : List (List ℕ) :=
  let packed := columns59.map (PackedConvolution.pack 113 778910)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 113 61 v packed)
    10 9 (FibonacciCertificate.xVec 61) ([126519198027726172902621267752146789985794300546357924237473152771107133931919782691360781462625569727479431058225508266629973, 130133445455359071405452188843599252485955600431202187709253812287749958272361268022390322970606787926142577549858981633194765, 71723477070626108813035620637461486989081073533121298453888378736727681415551686419697621347171335079427927553928460072875748, 6541176465126583789008335343431226211115605912831337096435719724799752221709801354582794943162951610162545388105140462950700, 85127486617402825723501627890660830676446914244743426553555277468173335222126248659224728255313697506741031856017166829441191].map (PackedConvolution.unpack 113 61))

set_option maxRecDepth 8192 in
theorem row59 : Irreducible (OMA.S_oeis_a220947.f 113 59) := by
  let : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 113 59 (by decide)
    [true, false, false, false, true, true, true] columns59 trace59 [(1, PackedConvolution.unpack 113 61 789311951455223263603514435801819774934434276440099722899676403554576706870521510704859898259408746866108544904034366331)] (by decide +kernel)

def columns60 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 151 60 v (FibonacciCertificate.makeBase 151 60 [true, true, true, false, true, false, false, true])
  let first := DensePolynomial.one 62
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([1557750798617963558171086411476409750948881223416126379236223500279678912445712546727195889719614687809, 423562132491995980205399170187615854612186160681075214007745652572323059754590150172875136504096289617661298687552306038163598167385870, 751090188543810005330766296825752541127785345195217846380544020062003243702539021904694871493876945690324744956004926393213391125376972, 580862137233801776417248658036799170074912179521324560963271083416902245773688683688826142554094162265933347353430306897195161944097917, 137655668622057084704474186546144072838435969912931505449257036471056793870068570637354406800410079392548777063668522854823980559435530, 459992954317672522152667672851719684408333099400893967790973791839376455283724032127796086625106733064846117167254700682019001114195055].map (PackedConvolution.unpack 151 62))

def trace60 : List (List ℕ) :=
  let packed := columns60.map (PackedConvolution.pack 151 1413663)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 151 62 v packed)
    10 0 (FibonacciCertificate.xVec 62) ([66770925433999083362535656557278853276754092056069557241882105383701612351883344602794712396863071535160402255316818312514122070242775, 976030198379079717254497771376603590534857463425136587642991856933792370663789963297126764172548195526168324578456948373452624236535379, 461750562270921488805653112094186768561089063971167321353608640034891628965577724986923124844536250705853980117754053636614672390206334, 961551320290171469468237742973743953012949449302107337936028241765073690315777573592882806847552987053198823223850634485506109840969250, 357838487517373124955453186187665290940093096574379344139483966096051612082537139841735637140560669021126544666204011422343998988982316, 151].map (PackedConvolution.unpack 151 62))

set_option maxRecDepth 8192 in
theorem row60 : Irreducible (OMA.S_oeis_a220947.f 151 60) := by
  let : Fact (Nat.Prime 151) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 151 60 (by decide)
    [true, true, true, false, true, false, false, true] columns60 trace60 [(1, PackedConvolution.unpack 151 62 2965868856993965605126584402903582731884513807469395903550654316770329546968116547821211234846365444088804153491488801819366716051), (2, PackedConvolution.unpack 151 62 41879990266800997600694232149281668954140969162121222187028663018533508915452494532316620739092898011077454000602092348083274898733), (3, PackedConvolution.unpack 151 62 10421651890562396899247231720321769072806736182759338481296424137021158321850338741661084080550629023505311816567726716670212872066), (4, PackedConvolution.unpack 151 62 34711966265950447081520302692298892844100786205251696925005074107996680216836269722512702079791704489379863956886625219139530389025), (5, PackedConvolution.unpack 151 62 44459580787459485099518969670398094698484938871444609502216027741113670033841596218854250761625617723156182624236198868903248148567), (6, PackedConvolution.unpack 151 62 10020665762075522010411389403087924599012347334985432934535346052943573877430287919654971377457829595126331045204310406538625324094), (10, PackedConvolution.unpack 151 62 20411413187061607777854561064599523097221167308968305060461286533533333210954425774353487220166415980553834940545227467838088024484), (12, PackedConvolution.unpack 151 62 8808681453750632687988034904608346690714233234294905657345283154954164631899427949971473858138337794242093676741636482996999560644), (15, PackedConvolution.unpack 151 62 49650587744969291276528193665315604568281639283079122718504707794009846489627826854148150288256269230872218305897039099136014391516), (20, PackedConvolution.unpack 151 62 38864150113128680814672883210609979490812431305522961612595164698052737779682830497274963804351985547463988889565605047427343960229), (30, PackedConvolution.unpack 151 62 27612707655589019769393317394863542078399773099162720816739175596620415794989594228199195910354057071759326651096088032312036246761)] (by decide +kernel)

def columns61 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 197 61 v (FibonacciCertificate.makeBase 197 61 [true, false, true, false, false, false, true, true])
  let first := DensePolynomial.one 63
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([7731917623448607164088774866534125007380030216677156333275262085293049608239358797342460832171134000020327709897, 2428992297705834251812106064981601693717255356164979312334224641850863026770732648651483914456499732951913793494640514339097690975429996237596787, 3064877502214216454703061940379362334396671899423559940401619244634991485892473522244899568884445636334222760835351182523800573470693633719031726, 3106899047177069706100955276088197259605524490267151125478663043683510374397142866235485817328713509410423710572245459477642574781162731070828713, 1074905626015006732282261395685403804343294067179196016155575011725280599680169516456972340784787498484381964843813731169757612812493712366902201, 73178327233016133432207564568300253300800059025726776353640536505207195979396195276554391255422116269518234063984063846563424362848540138849611].map (PackedConvolution.unpack 197 63))

def trace61 : List (List ℕ) :=
  let packed := columns61.map (PackedConvolution.pack 197 2444968)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 197 63 v packed)
    10 1 (FibonacciCertificate.xVec 63) ([1529889870441415334094158420648616060328805144847538119540213231873201929679588439255119418606253280113944733124559814699084539674201782491950203, 3302033406067201154559696218265761379849384623732426411563550140023526011718719764143490357441187000273452475850789926022354051385091198222072876, 3160572066521222108216901336524730024499563877883092071332149168466913853279893396328992314557696909145343337978984952692395009354449259370692647, 27438320066619520692654443976601081919226847052476048933040506782453351638200657536211862533563786319991360952240283990382933412013152773336430, 3216719088506849639647666920011229665515792609748482985760882421417625019766486452072034173267158810777200872012104931855125165868756396844692880, 838745942432424641353315584319581778250072299522857633151255912289253913500781870700985642657853102117320548012087577847276204135594986415732390].map (PackedConvolution.unpack 197 63))

set_option maxRecDepth 8192 in
theorem row61 : Irreducible (OMA.S_oeis_a220947.f 197 61) := by
  let : Fact (Nat.Prime 197) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 197 61 (by decide)
    [true, false, true, false, false, false, true, true] columns61 trace61 [(1, PackedConvolution.unpack 197 63 71079231494513084161633479279338525590831745091812307833931409291979812409311561277150623808456655257738095954844545299071077984814614377606)] (by decide +kernel)

def columns62 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 29 62 v (FibonacciCertificate.makeBase 29 62 [true, false, true, true, true])
  let first := DensePolynomial.one 64
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([296481543720569941534502661745704721692020206038691207807, 150913262497220299364, 4538699624414861537378390919829845400312044633297774867749401687065664012929, 2349880693011129311797250623416523652692, 2674180550924939984540523842009364384890474872219951849277655167430092093349835163191775837444, 20020047084060221987751903675578717387182406768827333063819].map (PackedConvolution.unpack 29 64))

def trace62 : List (List ℕ) :=
  let packed := columns62.map (PackedConvolution.pack 29 53825)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 29 64 v packed)
    10 2 (FibonacciCertificate.xVec 64) ([271463614769387490711216630275501867575785570780101605286072527453872286638390022919728431084, 1262217079628397490939318003583276195598718967103467247717558838325225543989102687772230437347, 2199973943359036629518482731043719299033057792474471447089360925158635240873173790802327403488, 452588488105556993308764674892428354258188049966465818954976293839084170926775025254042324159, 783893368648340916324412725266642281840959580877157753120148076244729884291165486840716431513, 3029643498788743273820227334233606670653936966851220796524031514646508173740604198408659151812].map (PackedConvolution.unpack 29 64))

set_option maxRecDepth 8192 in
theorem row62 : Irreducible (OMA.S_oeis_a220947.f 29 62) := by
  let : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 29 62 (by decide)
    [true, false, true, true, true] columns62 trace62 [(1, PackedConvolution.unpack 29 64 3666022698858361094566663187511247546967222243168866081640006264329440794513182074627949300), (2, PackedConvolution.unpack 29 64 669113761423727006965575896057268240308627403089453741150660154686824825059347930975774285), (31, PackedConvolution.unpack 29 64 4299629118380392795550294339006373413997575476732157654732879049918988886413430133269028157)] (by decide +kernel)

def columns63 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 131 63 v (FibonacciCertificate.makeBase 131 63 [true, true, false, false, false, false, false, true])
  let first := DensePolynomial.one 65
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([373823400536620265523449557164769983118393791775394450282864843463, 679848224829931795395160398008957460417581841300212791326714463823050056501233040149324710463912654799173656959688685530430562597, 275217322136693686455465591083966959457007959670343232906322330010167788752979742048441796414636045917228758996721598783222335003344750971, 405112317509712246165748294210806093922130909000430630883885962918338750800077296950276964474582713147723693153709947799625305581536574952, 247991173521735699207773410718902604451459246209792916464207767038407581866776676583558313017276184644583631312306793836198627937402695779, 39514284498212937360974071904650607976035184593697207104494228114900988183539561559060639586681150406118773170272076956133322350155638168].map (PackedConvolution.unpack 131 65))

def trace63 : List (List ℕ) :=
  let packed := columns63.map (PackedConvolution.pack 131 1115466)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 131 65 v packed)
    10 3 (FibonacciCertificate.xVec 65) ([72304040005310675325419375647021084816761514881321758224689642577969189271782742234807712285715234450102018061718924560326307457989986481, 237204258220833765154598883963687853172340088951322083376427227054522742635016687669599416359023291339252682247056887204168956177974823580, 297313122109449093884787737491315045649341587978496677554150665590019313984414188176057703411842261962067314749100333603336244580700044486, 368268599758731679974822289107890633932960629794869003248274873072950475912284655718313151080692986913241746839976416447128176062932937186, 295311320706199898258477779367564240693062886834938880613035951818776953786950613410412029048035211801680865891081412608426915102695040909, 196087053611663047967168945450441560954383253766574406356713491083481390599261531123577933221288010088471402959267283335151845587907843304].map (PackedConvolution.unpack 131 65))

set_option maxRecDepth 8192 in
theorem row63 : Irreducible (OMA.S_oeis_a220947.f 131 63) := by
  let : Fact (Nat.Prime 131) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 131 63 (by decide)
    [true, true, false, false, false, false, false, true] columns63 trace63 [(1, PackedConvolution.unpack 131 65 22991667854286934913069990485036859909484236917249885267722978223396554020347046514715844888588600924107866955939949155034288489713399), (3, PackedConvolution.unpack 131 65 7803223484054477875130036645205705411131435526237771404571141600330976594224444474454518991804394282610951571260634877437154061678995), (7, PackedConvolution.unpack 131 65 4302480666373654486987494116882539845141984571866954919664821086153502038840044305375623503819909685837112831994297054517131580305684), (9, PackedConvolution.unpack 131 65 10455458029535888131037584806712597968534091836260987133087794471393768918541715953987178429413092972871865377733749514250666726774538), (21, PackedConvolution.unpack 131 65 4140176577172947742034604118584049492937191817533840926837464515269432003206640632243778902374243496146334999081045185566171270304563)] (by decide +kernel)

def columns64 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 569 64 v (FibonacciCertificate.makeBase 569 64 [true, false, false, true, true, true, false, false, false, true])
  let first := DensePolynomial.one 66
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([21298701497696749421242416316076686278089414618666013272882375100885683300347954497304909499058149379715895551763823860223402892590613857041491386279134024117790119208767167013609601, 22408102204930076370097058850791967033495442150052507381045416147978893328881293791958586505715410836127195860500228123231266264735053154906047003986355649751224622510555358107591964, 67629583164553848124416192693327929845827460958102036535606367526005504596361608389050786470808129090045298185658157867584479201741908234525386139908835663046857254934908011273853704, 27628734198842023548643821378781753043036175280362861542617341278233133720480677565258497352381180303595689794600898248310096792872095878801526419057286286042445076373923180332018745, 12179416434139908430262752366042610350806384744001174864260586918950172786389052188053824684878029614129470199058364205629567752759513864762462649909597248650527354590101499726911309, 10175947821789609639401375747674613320234276710306073244316732587853482324336464026638888636684901120528229612259479351039172326927490669220184083309684128957639352210484450433428378].map (PackedConvolution.unpack 569 66))

def trace64 : List (List ℕ) :=
  let packed := columns64.map (PackedConvolution.pack 569 21368227)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 569 66 v packed)
    10 4 (FibonacciCertificate.xVec 66) ([46313678732778279882579143522340074811426014238162496440229632654985154883223102789160869962144533580020007695855730762960966304445185545821597519630840622118016911888814414135965100, 28472733207075202136644837246889021543671782670858388796905376970073299620743260553190733424479311059273562222361548568658803549685052735753360948505998688332510365969924433393085703, 13132742210141511531186356076733712979375202439080547825698988520477450518374591542290724195627980778980613478088769015673162179639967843971670142355641008639629417145082408255270945, 35121136361908628461800984973457833288259730330662522984287516886812302273896435346069946451456393041578273256795621866491031481654378159871326989324176457359517838519262727341449889, 11760454372734968367196897032245801295797926811262109959567507043269430947086642323142576915588844213313127245596146109374614144689097868714246998730957469211140123198502170431150732, 13230178175464556494337646193147907271683633632380640686713822680530938709648509316906850924739818835565617002831585678694265149190567028591825653568584315155434257341006364454061904].map (PackedConvolution.unpack 569 66))

set_option maxRecDepth 8192 in
theorem row64 : Irreducible (OMA.S_oeis_a220947.f 569 64) := by
  let : Fact (Nat.Prime 569) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 569 64 (by decide)
    [true, false, false, true, true, true, false, false, false, true] columns64 trace64 [(1, PackedConvolution.unpack 569 66 150372049101321214804147592677073890608038410504547944498227074279552208113361643865521402819057499090383998408313661307859749883956177618111148361828669202127242603423667092520), (2, PackedConvolution.unpack 569 66 117147233280882154797129986761987989487870739467393112281997805735757086908311311689981218466924155464062723739577339488899335075593849982108145437176219296105114693726211530477), (4, PackedConvolution.unpack 569 66 108548961985097661257720132658014143521217186923658093336237483167409156301261110996339086345340422374965800390425543243951382094258321422125312710841109263615805265404026746604), (8, PackedConvolution.unpack 569 66 146300892863668489132083103081703936369026495465068912826353839341677105906784745196486319102910996649131978272907157290019719178260739485417074166707832923784568136514276967711), (16, PackedConvolution.unpack 569 66 163144414494016533255431393569375216406125770291796620042765640434257621990366896718722578906412348868668897799791192868543379096825173868274649765268667139706709497390666107296), (32, PackedConvolution.unpack 569 66 174264636704662111460350043621874822027163875369216799634528210248279880942072309839365113316343896977817516852034800355723263637679593650836920557805936912840759197964394023476)] (by decide +kernel)

def columns65 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 863 65 v (FibonacciCertificate.makeBase 863 65 [true, true, true, true, true, false, true, false, true, true])
  let first := DensePolynomial.one 67
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([9024457689762379797345154140847692874143369944370981087796892391164022772109790322328208952664687587022678582659633851024204122022117523791742813735673150797536800361474689346945915024787870243146, 241874342855250448015763165280831597420555720254583283712492270698319019689910232513203275626483751206849654235002803944773096836266743432861803910363252843385512862240204180883321526213216239342, 21216103960652634387340859405787631990580808004071248153275387368619160067486490874673515030171340915507459963140069447305491116922799615611053512981291184920680454980551215716382438204657344585729, 32683122225051190165585132065840571152030871192842818971209501419833852290526756933898477417451852391877530032984117229535348907713416923845119185856191879879876986629354599133655055980770765200737, 4365717532746759621341814465469301760616850854231218858589743473785548910212477324028262237685433437627804661753973114257534901078214737185188932079319281203455198822306817107829679534275018927414, 44135454235775825396089979950025867640054125826036758407947174620041068116379701135670906901774565799591266497882800411151834879285183881444986163112796803238595736843406008856192828374326036803825].map (PackedConvolution.unpack 863 67))

def trace65 : List (List ℕ) :=
  let packed := columns65.map (PackedConvolution.pack 863 49899524)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 863 67 v packed)
    10 5 (FibonacciCertificate.xVec 67) ([33749705145972750799367674687008452316399494004330150159947013281043040189018940693668335249523705207567284863731794268492586836246232358103012393124832725433339989776538921999985053389699652253842, 19769549545318117084036497927732086392004656662712304717554318137019757681146394828850774864575718340679552576277135980205926135215315129283686274602453565664414382718508493850520862323294000075155, 27919040754797565771299965048774656648973733040835450755890761619059594617666357003396822571806315858916648015665084650292029084766646773009000704793870404791265926295492755494767956469070429354441, 37031255055661534094775579080912689226934739493170016366820051714970929279349030409424412095267028999045877690134404821376793534807229904513115350413384725165030672936054253299544599187353832333147, 8617639213639629510689589266119202746857412515677973812704184428774743505132592092916847500148256346926131238431607865203311504599198654431398807031364045482014586230347708617583755338283310391197, 30857702730339096149471243269896925613474100949848734115426560916443177958861081254554383043544805475184397759143898903489715489651982238384903972986499789196102885573462170891135504425252441634973].map (PackedConvolution.unpack 863 67))

set_option maxRecDepth 8192 in
theorem row65 : Irreducible (OMA.S_oeis_a220947.f 863 65) := by
  let : Fact (Nat.Prime 863) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 863 65 (by decide)
    [true, true, true, true, true, false, true, false, true, true] columns65 trace65 [(1, PackedConvolution.unpack 863 67 20779909608027198950388106984911009611374907039856322284414407854924197274659861303658915827020670256830038429501073701917406255412355196901253249477434283581501850461369023555574654105245580), (5, PackedConvolution.unpack 863 67 52455489116680615695522849708067671384584273592081184754364477426612354441997654204366615026080760768390590066699701192219504332951231044964902970455022110452201028443533925556496080936278855), (13, PackedConvolution.unpack 863 67 21631375447172501135382767005280112090504782178800138676644793659020119124268786043213243665172492799878880540986026853090953177028897332713933789202307045164745790533677769430348204325813239)] (by decide +kernel)

def columns66 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 61 66 v (FibonacciCertificate.makeBase 61 66 [true, false, true, true, true, true])
  let first := DensePolynomial.one 68
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([20609662406146595079533827674225174821980453113501430021513414964587244526113224632596382711899695501580843069402610975618, 18309028045746141345168350331155756959573055575042051419619253593227814366979027256971088379750354544091970258676579134050, 11954040021816896028375719083012530493891784952928088492700664141789884461770488140302623511125285916439872832691003234618, 1461287588055802043853430879224070578482037439798052411038647839750163430152752623345849072500908270878765584544776897894, 15063886387910538182562936543513702258363893929609050003431359707974297180705875374205681832286121922967294607471681578068, 11379530896949965678497817027117891987717302751664730008182956760366206049475513488930505286121554781758440451475375116661].map (PackedConvolution.unpack 61 68))

def trace66 : List (List ℕ) :=
  let packed := columns66.map (PackedConvolution.pack 61 253029)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 61 68 v packed)
    10 6 (FibonacciCertificate.xVec 68) ([861149420038883653584395025205286739599550416226063338354306680700697095520221976810101154808067520785683009979464421107, 20495506783424020404898809929721382038684490840767248767808612316553507479101251775690773353362948325867644597966036496107, 20622634187259775554070007498898570711085624276740351294974233640960112905393059356527585541291913335360075115969303883601, 8831066829161724244854399932621365647628714271157149899328712851357431407084624753772594172389928199701241683650918699216, 18913630841541631210960499468341437777150023062883505123707978560795715801033145067818578118542613811605329400362609375800, 9931231959633616450210230484781845765343347915085865625318418795990625804429626848859712128723824179144758303886714809037].map (PackedConvolution.unpack 61 68))

set_option maxRecDepth 8192 in
theorem row66 : Irreducible (OMA.S_oeis_a220947.f 61 66) := by
  let : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 61 66 (by decide)
    [true, false, true, true, true, true] columns66 trace66 [(1, PackedConvolution.unpack 61 68 2149680272417968438544931360488204853924522722919053989194418546247487115245323633065759675701423759906890322551256340), (2, PackedConvolution.unpack 61 68 4439926583363493390784074131234022670164239094498526285455339143436811289027681413284951999957054733004098870625266563), (3, PackedConvolution.unpack 61 68 2069098905085448397450204920397811431836778184254409878690578547629231498310045950947547496395787912067986991244078904), (6, PackedConvolution.unpack 61 68 355724897709934409979913909510092248210775740408811320498194328769395260117488228214261516159426879344819966771399236), (11, PackedConvolution.unpack 61 68 1189813557763563255413755995742747471772628681945476852034618200214917080043511868830622305350871744114386135170058959), (22, PackedConvolution.unpack 61 68 3921946496049497796939367842758775854278971855461591695313174603146409663631422004803108009772183972489320501713612324), (33, PackedConvolution.unpack 61 68 2171536505176131552558849829725178898000588773111405034640998525632514276948107475439402975385010214859494061132352571)] (by decide +kernel)

def columns67 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 71 67 v (FibonacciCertificate.makeBase 71 67 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 69
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([64440848587104700038943908364303658823430362296645943726, 2056125433541779300479360659016441743858588879624667799359809440817416351981337769687350201475751357809718876610, 31319440389561931326044555879839672126469218373844055691714104684383572840981861473618691320380451293949733799907684610635901058, 2635753165637669776612090783951116986869553730815144014289006785811721339335570317367798182777291, 51955485346100061809523804449849531727722071219584293660814062265815491098686466242841912830115184552852219016890812960628735013, 14376597373535681742129829649969798687159731471251024836331874475659981912520820570047293008961286239151920233992367411759865419].map (PackedConvolution.unpack 71 69))

def trace67 : List (List ℕ) :=
  let packed := columns67.map (PackedConvolution.pack 71 347830)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 71 69 v packed)
    10 7 (FibonacciCertificate.xVec 69) ([14092513987742164329232177088382047866418547590626116107609437093842625922746065855451283314120041039056243172571653609156810210, 51569842220286527223001527278451774963314468554429907343243386955950780476999549261293065053559869564187938632286631853019184577, 21700374020899283241942969373237317707936301493991332491269986706818186135281868641317240287389688838330420088772167694640085665, 24651799390312711436669852671365178262371494318644063312649548259469376281179861543578425877868949998918285011735020624880948065, 3159935678821625531958176398632912220380546374706229829293906727973488852504332048985975006891131625347704291239895890685575236, 33718866898543330468031458192771666076179614304359480695715043537226936076775593361759856895598540379593848395888009187803727689].map (PackedConvolution.unpack 71 69))

set_option maxRecDepth 8192 in
theorem row67 : Irreducible (OMA.S_oeis_a220947.f 71 67) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 71 67 (by decide)
    [true, true, true, false, false, false, true] columns67 trace67 [(1, PackedConvolution.unpack 71 69 1926658102590249645996715135395320122834021594040166898411382961037902837817452237410177421469266219541105234528752637512173)] (by decide +kernel)

def columns68 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 269 68 v (FibonacciCertificate.makeBase 269 68 [true, false, true, true, false, false, false, false, true])
  let first := DensePolynomial.one 70
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([368676882797222700257060112917950794397860314083494886512098462114473798561314540291023203575320483228711793911683019382892980848442379277392570119931554529574291227105, 119576255049796904266831896397305140919851299403858613185594456331698274698891237290668861706540497207349291212235991704446415587788392819881479908322016412052064126205127, 66591023072176909982305268380731935081551769819958902354617587468605179004518303973421617908684141452461271292335010100355976519435604147265034726034863611090644750821138, 105067857890584860988654105026049168507912284069789753407919560142526255947154051566595450253365191863929770401897921218224041665630488329395498354334667356037658193335070, 25374996577516097374600673596435483312857947272647196570399094390938611052643710888563221444864647203178495885633133014455265323479849862582817971921700911079203494806880, 70230210732661357593214951178212530782288811928793380988526123534272139183231610337227294273374970789239729323847777335276478078098984383790519821513488293114621128562191].map (PackedConvolution.unpack 269 70))

def trace68 : List (List ℕ) :=
  let packed := columns68.map (PackedConvolution.pack 269 5065271)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 269 70 v packed)
    10 8 (FibonacciCertificate.xVec 70) ([64769065758870887949631151232930001366102149484794147145405662131036939481785079667768069624161053815862022067930157010224692152456313967036558268396436431759577266486172, 71956109890791903568800439749134570012362742783716926078089308564544887357747613548546226742861785416149007455070389078120293483713455263172527357026272580201448973580144, 75818611312405418092882731782791569974176824654099749922572299331636353861112686741048515459733661562197122405536094819228068447138832536031617631107166484946998613565180, 114877800863849835690111449839812712156529986289196845292660074009169153673726152652810292452230863753602390420233793097471913736481058499558215606504487930947490491298880, 107266516664118779940758594591917454092016419324521736686358917421549142695128519040592696103791471053107007446626720838304012220335788807804552409499487322635184121720614, 53181565820553117112118445718059601908274040705051545025440526894161971195845264797372181093177675943192470023244748416175436791455171953737339772691699141049227586721783].map (PackedConvolution.unpack 269 70))

set_option maxRecDepth 8192 in
theorem row68 : Irreducible (OMA.S_oeis_a220947.f 269 68) := by
  let : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 269 68 (by decide)
    [true, false, true, true, false, false, false, false, true] columns68 trace68 [(1, PackedConvolution.unpack 269 70 1404079204482924371450191560906540912065801562711812520712648928299253948971677759908079445885597545720263644713183460440335207240534546393313120566470826818728518295), (2, PackedConvolution.unpack 269 70 1431546877755861864616233778693768707151806345690012048533624575224501378945497992472013609132864633842366298254057479941176795050245673259805683791346466295651941603), (4, PackedConvolution.unpack 269 70 280392911836076369053429303703578383638947612306822991261408181184219434416022986671989296581275785720196257838727411956026907437962489293379436976061256118527461409), (17, PackedConvolution.unpack 269 70 1507637751032253613427677966859612387409329849873302703496873480446433355687483745157187092697262503706916112981571194771875233756024099333828160641136678123853514179), (34, PackedConvolution.unpack 269 70 151770716402833462305958372806221417193013525621154477987168598488058764928535414181169344732274922084751956796237852140621705207964560995708678426357427923923424474)] (by decide +kernel)

def columns69 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 659 69 v (FibonacciCertificate.makeBase 659 69 [true, true, false, false, true, false, false, true, false, true])
  let first := DensePolynomial.one 71
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([99185001314648750733387141230896715719146218240475343782452667895194559328673578272636677145666361898837543159930108104919553052882245939091091650035886735651279017809204257261395832423352249304120177, 30009402012519560863656666986952264224627571354838749928495661680743267803668661885890182715025139580007346820861478032373325078719044195445140901218409613739020871178623401261664808460703653209629532, 134926859247479260246073520667074908404418373599887454897943386643027482673196308510748923894757703570375645945350265584760278390019960769581032908257669312581535598748909364430609388605788479428976529, 116066014964663346374653254913068699226009103073858013713395200476429714727746272107690197284446390175380297387954291869799323439782328016144084457233823515727046643160816865747202680644295191203224256, 41898711007356870123298814522027524583900051938284618882801436000884179603720306600763246167535700454280984809065111421537013891825321739563354337752745179505844533188411154165948545001638033404080075, 94138571512881476882750542334298590347671918554155893063139697878510624997794738893994061067175062303998788469403655641111785128975919695884321334306541207078617516632168349433301770512367081267753581, 63783017003838927854916986260412258412251734388972992059475217676086494788490094326677516835012022319792540548649379004398818978402835889833310908484488338041957012880698726640752992843261905341966862].map (PackedConvolution.unpack 659 71))

def trace69 : List (List ℕ) :=
  let packed := columns69.map (PackedConvolution.pack 659 30833952)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 659 71 v packed)
    10 9 (FibonacciCertificate.xVec 71) ([90853540044170107456630965896335435257059830402827985929531242867482540360748305629865952372212779422381889705055259269470276621836747201557031063838563603229986389263033412020175614652582270797891368, 21408899249276795300083480883520011182264844308047574006711641819781584174380662872197101300135140137076626195307536693307475178358783427164048132955255275353336455954253247031427543118655456415574831, 8330195265828406890041341575294215459765516745977275836669067612938875220591039751377878192034721676162439018646404374314137145170425921305176208130028044338946594586339628942342563034715144831871950, 73524022852115704573188272679552092978161194811153339693485827211146008474560604197201412550412182852039788713087221137690777807083207014532474376692015430919382665537323357543418276393157185547041462, 32513171494462243770514779526277772974083291708622811272446472113964999063380794371246369590375082896189673877160713197136276868765110057258083645108551125057049301255296910942593058134995792885599349, 77811496690762631019582754186691091404014578163102318440990062117498371058498861364283095297644336444455316934468832628916308492717206469005994713486054216424713381677861501641023170265600073053842478].map (PackedConvolution.unpack 659 71))

set_option maxRecDepth 8192 in
theorem row69 : Irreducible (OMA.S_oeis_a220947.f 659 69) := by
  let : Fact (Nat.Prime 659) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 659 69 (by decide)
    [true, true, false, false, true, false, false, true, false, true] columns69 trace69 [(1, PackedConvolution.unpack 659 71 105128444565959973806568582457419380804598890013537564057075958881578291627796586380844473425550150248007684904364572389946520130993166047510957507960105684394314872046304281543083154677845722466), (3, PackedConvolution.unpack 659 71 42971188201290853144981970241090488205530241981942353467574248573963172654046494587900748186637269542012813368992096827649788970311874369918608300080734565639284642256228886260720944507797888668), (23, PackedConvolution.unpack 659 71 32662129660306873584424697009810015451225363081196126744456449804383602573539934417594237692164720464484565981654811980554736650727101346251785252823371409476708882541473819080722450264417662863)] (by decide +kernel)

def columns70 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 71 70 v (FibonacciCertificate.makeBase 71 70 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 72
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([311840870260600065849615738725967301380724601273157059582883082770798822095095827085558317052194264265247971303681396684575121341168, 350217500133851644573785985856283737601104270966015994634661491333052071841979072129683154734360700795542219225143841240969538457152, 390140934043401814188086561648178575210772343399732041490335243510929920926101514333283883116795425749836344879401023957535156848128, 427796930912331595838492545078270217617833145728243627431627873546823475605515222771685673886896116756411421174317047688555928425864, 467008690089376737296928526957147190572424094111577524411389822023814958297053507744138904402894467796528836225193257033973613603944, 503962491075435555759554513741399628647054238533047289920160168734770719109039491421947372598364066579939321467961587732327507940776, 542481294862429604598103438049694809604660317395309448398983142476280076359565133687242428004205317225228072166821068729502631400200].map (PackedConvolution.unpack 71 72))

def trace70 : List (List ℕ) :=
  let packed := columns70.map (PackedConvolution.pack 71 362953)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 71 72 v packed)
    10 0 (FibonacciCertificate.xVec 72) ([320381580630654422435340931207060834909937624105321758026248713588888596673864646959806837669284125193202401199948797313484579886056, 441767858571419863809267312837011805164953437482293726940651727922072812728549109648493889485679113152944902419516567651033552062759, 357188550967826901586000576448818727776263297381502130759116533821950997494894679949139209241045698166816648838926216780647060998056, 475019168983869593534630375597455696699835845980828780079654275969631653816795513449834486250099926638027089390062979136981290627906, 390634363209511731495284012698617930613524362072157813971577907483702915398522322183823312192848712159961797411792495351097936613559, 512912118055591487228059169083610345375976345695580125741720780165822972322056982780485184911509245362141622023728303760454580068856, 71].map (PackedConvolution.unpack 71 72))

set_option maxRecDepth 8192 in
theorem row70 : Irreducible (OMA.S_oeis_a220947.f 71 70) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 71 70 (by decide)
    [true, true, true, false, false, false, true] columns70 trace70 [(1, PackedConvolution.unpack 71 72 169229815858384163076048247212801984233142162463139997467885319504133258942006852857336824068415264141394310884691756221170728131), (2, PackedConvolution.unpack 71 72 226957589829881476868729761398853274404771832899866530370256812697069925258746663276795490949042405618505003338410658741805565539), (5, PackedConvolution.unpack 71 72 1786391479057531333024064360742137151079280781754870159597313660433182070897091531547669310986697757912532032444458735739620000959), (7, PackedConvolution.unpack 71 72 1094458262842781762205566469351392638264133320326996780225770366543028615162860733585734776108833828130429713802793288179115524558), (10, PackedConvolution.unpack 71 72 3463675875303929400283555384614844552194267323769869872623967038309076444294113739285036510717700960884137420862088652191456555857), (14, PackedConvolution.unpack 71 72 3405947948909253082864800429294181171377712789644019074475781862358772435284575888376071622785709752145266962177226197423855228015), (35, PackedConvolution.unpack 71 72 2077414636191625065280085915309365343884372267660588986659199418765477331707322456004666217239860639999220074328750695528123967914)] (by decide +kernel)

def columns71 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 53 71 v (FibonacciCertificate.makeBase 53 71 [true, false, true, false, true, true])
  let first := DensePolynomial.one 73
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([29477269349602396985915147899294228755497190606, 21863815374301863650730019331275103106641438896976508465000425902334949775945160217322656916, 722530821411454574885336902837972184972780032853689582560463587336659272198150683571120039068498768087858580571449686387333109, 61415882999856507301781181388430832989624195142992066080, 133943370067286260781758118503475961162745002499068929626071750525877810770467892617576420523228901932, 705807579322799765576145467608514096926904726064382057307967251670932741267102847795801022977107516537906085593855289058019901, 607450866677701601685286833264006626252433069626992248819256535422897289067103017279558503712889100063777477250466517982096503].map (PackedConvolution.unpack 53 73))

def trace71 : List (List ℕ) :=
  let packed := columns71.map (PackedConvolution.pack 53 205058)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 53 73 v packed)
    10 1 (FibonacciCertificate.xVec 73) ([624391258218237381227628271738120581447433370193329648738912308666409988875729874987579712652602444792425759471094537296385867, 311993149625130134648262980190738119781104150368025010455345386273244465696741407351618401371517483563204434128408108664933241, 449844786392590794408382999780507713760580930507956446652630088907206943233380494165180840900746902328723898477335552962422290, 275447480059988331965639751007840878616998141887730300653158827934719456553285940075705379564014996981751652059806904759878328, 530570806168616468548576439052291274354190461538208960660672286317973103635500064610399868793806522043411933405365501132071413, 575155188679159808838149509164698324543503883949430061632727957584337661231150721750263551890936718439473529012106290281912927, 188670033823447761598188342728257723204673286179684615625815311092675770931603159972340199040162795627882804274487483230385439].map (PackedConvolution.unpack 53 73))

set_option maxRecDepth 8192 in
theorem row71 : Irreducible (OMA.S_oeis_a220947.f 53 71) := by
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 53 71 (by decide)
    [true, false, true, false, true, true] columns71 trace71 [(1, PackedConvolution.unpack 53 73 214769862661635808111653736918188628079856782094535645158484910424308277990749246195179821729881125285468395072812131062204)] (by decide +kernel)

def columns72 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 241 72 v (FibonacciCertificate.makeBase 241 72 [true, false, false, false, true, true, true, true])
  let first := DensePolynomial.one 74
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([100165117593715156272657357959159736058596353385643917826761563885216427387111547968468662540025809022055282490033122293276327646456096093717462519903497658645513376095020246482, 60986039527211121105715415958801118731991265989737939651212817424452917167155978221298851545909423454674488892480260126035434627311372016456591179513632899284127481236832875765, 170948326855501405225148537130079174554212409169828416973811993159646139070815028060526969067196958798259621598494736099411544188695613813207927196435313235312985117891532599562, 1095814240197470521353986058324226358578327722643433977780139184469529489887140232425818249494181372018254844240948799302749785762477690311057016936248611989970211013306475471, 100515510103744555200743309827552669668416087398456444826594976833712135245103539979377818140422278398085282111861925442100268454037098279072117798384435127691838611048567847920, 57596396862631958461754189926221851997742175361903526459976572511483475729624156122958575053058010539010768246168824559401452137773503235111728156679418642278511892247802116563, 78435635985464492816926658033716769561107926809284413242464068878503669577381591035442746657148551090444592609215180631492607290100237833145468228388966408177253842313994806633].map (PackedConvolution.unpack 241 74))

def trace72 : List (List ℕ) :=
  let packed := columns72.map (PackedConvolution.pack 241 4297995)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 241 74 v packed)
    10 2 (FibonacciCertificate.xVec 74) ([135523569838542680201924114118079715976954750284719274617913140400779183475548841673450852098971535461400589189979753272888743252580723492519031233572937051868186094422708924961, 81061332505063451079903635782341453173492735029997890541062622424205199015789203057814207408831177689807025711130193462335263903984185591450047917821015223522727818147101310375, 119439769456409404847827670147192023134250245300937380361777617973459467639052909856670145601049662429870868018145548033615368113011201537054708268800556458969517969757886135134, 100706856987577909833044923068479847824083679339564891034875487979992213906205399633075203000771855894338155952048861410612462957460344434497126690056596169604879679982147766946, 98027900035582957940585323903440702121465839179316746582322138514719011201750797659378987238321131152692749962652763161663743035392595876992551162272383853289395640671034513010, 88901581942034266771701449155359324885873329215228561626468847258830467660390920024997978616364948160084793359597559839303758335783140446068687018861858348102920882952702382200, 74761522513837312932263207949813840932257412754783325873835022748298747437471955123895740090724846754201378667575997640467862783354003270041755864043809765350190572934608717060].map (PackedConvolution.unpack 241 74))

set_option maxRecDepth 8192 in
theorem row72 : Irreducible (OMA.S_oeis_a220947.f 241 72) := by
  let : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 241 72 (by decide)
    [true, false, false, false, true, true, true, true] columns72 trace72 [(1, PackedConvolution.unpack 241 74 1958207094696447173065820106949269705347868673450789986803158037491453365036952208550081939947940350232650175021957070787333525613022462459621078836594102316732530416429530), (2, PackedConvolution.unpack 241 74 1829474783253555354813698176559195940637270678333190669736450297174948343513893096366284920946898441758856207356286881983230841614460983014852471571350612668571217515704317), (3, PackedConvolution.unpack 241 74 508441724663782990518619311631893029943347811886031611559121332213645321543192880835297483947711144226975023627998108522566613766058174153798164521190671814184621863289728), (4, PackedConvolution.unpack 241 74 1187107644813460538197682395592934583360641057768463925657146654614484197277178598898076330620338275614478005138096902809692984165003973255898563963150164021855843474655290), (6, PackedConvolution.unpack 241 74 1832958964339336670841522063464901704555685026203805900857048654404545692045708026342723492814369046093885379298336072283996291960473274250536938003601684233661132171659916), (8, PackedConvolution.unpack 241 74 1790890514707288294784325816009348347859090084905141381598552236500108532817492353091409252847858268892671935164499637480301579147110661406274214357172378271117459606223569), (9, PackedConvolution.unpack 241 74 3016155553222380794090134438110590620595649158826750635537690757637713994701664802391667693949210035887836980457784437236104766511564387663356428867008332801142761103312205), (12, PackedConvolution.unpack 241 74 1674705544692027872375931039722002323369674750032031736094911464607730463141526589723020440066455264601629404644508953805156803595671499687086047739685334020268112745203736), (18, PackedConvolution.unpack 241 74 2825387401507399909700928808975095888934456088362626966388175144626074454734868721451607660090321123019357729085197851695819453519247720649520993873652716307515271387086981), (24, PackedConvolution.unpack 241 74 2574572592403215893998668433101632691270630455266783355799738347716218795282483935382955013703967919039205076808707672141178120214084463224010374897097126444998784418900376), (36, PackedConvolution.unpack 241 74 226707589401021227376755464585908407558223601883600856943957039465442221879860848992538215619761282378531237552484493987753332263274314038246055227796019396953015590758986)] (by decide +kernel)

def columns73 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 463 73 v (FibonacciCertificate.makeBase 463 73 [true, true, true, true, false, false, true, true, true])
  let first := DensePolynomial.one 75
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([7335772313582222379976704405273052161412074732202167230062696155542549780460785433271652350727534272648643765230015120329490352817500134481332162386988012449738019224040233653781215672877909339631275, 79235389763508541123812336891525339303574003791416826877275550828715977102657604734077951536206191992686277675892046783591081335313683743489862237458605997974463551101809049924491653685378018681378515, 65359261042835868332113442766180470540714715476284741117220366213472023167857401773789521524835553005620275597281678639468697889347680533406317629434464718532170892359815862642024594349142157260837580, 13604555018758723161975812620428944175912973830723406176464292571844264229764506322295845436637820582098041722151403679364638200746469216481238831507259656240939644249378409684092951943894702670477172, 29568401737049184380931229004288602228273869158148432790743604613718753114001822826577273628033818504220214809404106913621438143822024668060476834178248557005028541937445972467489320608259920273261243, 50515459977089347795706136802141775692006805512968910368459730469220462734316697920700289101931053179923881928453559349322056608696981022104114238527635048944574732330703233280253325406536605228588501, 68911161721349432163440667051274132820958822662086993495492692121111151790626163572416670630359134402517473756433975155423214129365440879030750969165333218945602593498094607420814105669387896892527076].map (PackedConvolution.unpack 463 75))

def trace73 : List (List ℕ) :=
  let packed := columns73.map (PackedConvolution.pack 463 16077676)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 463 75 v packed)
    10 3 (FibonacciCertificate.xVec 75) ([44235086618578962828658391044791941985252075415251647244263925824501583409881012033203492851548300916174530976612142646034186095005256965641740631181989298418301777581804513295954275426645253595649113, 57818991847092440778223768609932576793519228637210208772223450454485792415947980315393021235579132842726679172872656721597226609314834245762014344908193877162256283612403783456642635421215401677443481, 10944530743142488650878404994177227577725080361981781141559155393687825756969721833145234776536239628942469684372652844239223719800139625502181683082174387379044625462292915142369739709542839713506319, 37195713430206555193405263531517294390361868240659969293795641756930668257880254592538828711907796328432167317569445819492829485716089523885779303783676760757341756082563724679543623935063863433802544, 44685834935587030708942941072447919633513298010010865524266758161792420767972904105730175706076342583385814169340523292711532335945941146709411915021696929105119189770910782454578130256292736548934421, 27474257876692490227839485513984617671140305613719953793517043179675152545436486203116559627434933292328639369228754644609972156325954977180722961303113083152618242951081496658793862488256670865016036, 76167315528652752903213774650985738685567639085303563150014165330850076579745038577081254138739954360290124434742075491712895861476813906172525148276282955008056472946259053433389284298924290406085439].map (PackedConvolution.unpack 463 75))

set_option maxRecDepth 8192 in
theorem row73 : Irreducible (OMA.S_oeis_a220947.f 463 73) := by
  let : Fact (Nat.Prime 463) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 463 73 (by decide)
    [true, true, true, true, false, false, true, true, true] columns73 trace73 [(1, PackedConvolution.unpack 463 75 130796196290345428202560777347087367877617224522459267824814645564327757900868437914946730720334743312331145721254873195464079710746198723191046218969374252617998436323680034218871936405590535881)] (by decide +kernel)

def columns74 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1213 74 v (FibonacciCertificate.makeBase 1213 74 [true, false, true, true, true, true, false, true, false, false, true])
  let first := DensePolynomial.one 76
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([603507508048929938930183060490280698478541159850285708692571956328839748799488162264794190753231127541424520512019762903835294866025680325446300566727801155075812091213674608878095264395063530377677136823480276465516893789531667581981, 2097113614025541107971315816919712205256043885381096401991935734295632797156433879525121853556967947149019186131358381587556055929566772203134440552965790741509189634339566686279770224366177637800743051227807490172365996714619292819540, 591310052321123716135867509806936895035035074788963105903122731083307766933880925287429017428905681066819282667565059348445660983984216863927843285393486056464036254792575497542889407315568500291435751769634682394081191339816459605738, 1175928881360016754791432715024635252868769844887429710680369997323971256653443397581383855489336600114294559455114507635816255470526655992824309115048070549380858841743590590764158146507283866445764871761395707978907684628222627188786, 1333124655946458000886973593941494996966362018514576083194717444245497392996279351021921703557781744358173487669202916671583340576335429457170188994058766262792001674506946505074118192093534643104743577329710607886035883742549959981234, 648866839515827710404017273694993072579301995012857734702363078193747203163073086307260922876919639283295463646179425171301947488792728173068643403951738505283840623201060876032620681372959848165294132428366914336928771989227351598546, 1012353833218424308949208721500199492730481479361869256363482382627809298398073285740516692538556017217724623401828711403871840085383818975494579952088053805815225800435559749347089171122140037534688788910944590496789720734057612969097].map (PackedConvolution.unpack 1213 76))

def trace74 : List (List ℕ) :=
  let packed := columns74.map (PackedConvolution.pack 1213 111824045)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1213 76 v packed)
    10 4 (FibonacciCertificate.xVec 76) ([1916624738734919006253872216457630283701543078937769672824450625495023980490769160034892982478825687338219789615367829199316505950581376625753636289897158275009948056963007035409871914682723608653046318537064292873662394547006125666755, 2098372069175858661571946784391584976616560552116155833057978053831803641218375640883349847048662756049819785925083135900445200215417799524336296412656644203586020485887343702888843827054228492419892324569122806542933959877864135503520, 331534844286881034831570701367766197544580067299475033320745747521754643095827654253158412458074965166271158843242641192420842606629861014116509887637941985965556402145670986083527655468725416944154617631096327404731695099276381447466, 1075094049304467243413775730529418647432055643725147263859313651179015060218114201777086102654379993250204213820318591372791923716469607834773304507298306408533344096933903186332099090440422939225080374123967376866271399346171200911166, 2126088372990322816787039861462480390582927181486776882450417417736157759883035147355460161579148074476520914769048551091495316036475388822084342148815602287544421901168825748187473299117251345763506098119996333938464537570999173876472, 1483556810628708038787102596991907016850544100619022099025973160124444087882940337622962621753757529478602633379568278879004431255038550475351527623958315680502733204337515461015167536562801139679266496197599646720577668999727641317654, 1340717951890344114634742770471081383247950722266904397936570878658493185423099060104826672970970125756544394095122223985489695012895236190759935817043728242139309569439590596230980609845536047865545392346633365953095897426511143399058].map (PackedConvolution.unpack 1213 76))

set_option maxRecDepth 8192 in
theorem row74 : Irreducible (OMA.S_oeis_a220947.f 1213 74) := by
  let : Fact (Nat.Prime 1213) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1213 74 (by decide)
    [true, false, true, true, true, true, false, true, false, false, true] columns74 trace74 [(1, PackedConvolution.unpack 1213 76 146186302687420973901152578344195954870154145124353113856663752204738492600333740296211256199917427482995610432385590347410404110249817714606697209551509280938879275840192941312632117241965774103996088598722541471028433142699240), (2, PackedConvolution.unpack 1213 76 818360388236677763388438266838924702089924534798584120271457605537887068894478245691348974244717402714425722988872341074238081115588295455172182119268068420365632908180235046445592082639500036857350187926696559452440724300057092), (37, PackedConvolution.unpack 1213 76 165162296558779274545660914783496289375626644824894334404754923234013919970414912139150313624398677224197063018967222499713649510333971334740856014621480328814996823676047149253750305121254481776976936144829672328695656559900561)] (by decide +kernel)

def columns75 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1129 75 v (FibonacciCertificate.makeBase 1129 75 [true, false, false, true, false, true, true, false, false, false, true])
  let first := DensePolynomial.one 77
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([2224536412276636316963474343760767640766199016890871237158669936029213924931526789234591859358746631331814383779812976300171993563842054698096488858503227533799879242909730361849514814705690423107174903107400996313953832463095106205699, 4578101022253052157277683769225041534015003603440620643470985490265244491670200525149771005808249449226917169281881876661211040900469046789763271402166264999723358857771354066580820430465008535981986905847102313262804454161616263887683, 715365717752063683805283071348698459190917351884139901188524237810810356654386676592456986688862949531629258267220493743514308314319243405316720194438923693358851504029415509164237588546657655001580856595716048634839999153737897654866, 7518182188040378429315946969272361789427560786659007783948236050617646216980143720840909856461182560916475980871701110659148001134293323746320113358942497790286270806096741295266934749645543346214785014074764731493091741200371133337455, 6734113936849971597103756138834819079610243554738090950767407785455915579755422092454977083726037874047659315850475825538909954052390242217363843714919873791127187273785110277091051678098456170867602672619753814200039722829750122931845, 3208938103498095242681371548900860324845263669525228428349991626085262073558887542826535271593500539708546088471365615794284436916915660759296178862967807834575280018665637234315891643732480559039151034450230277027382597113159682428417, 8401924059631993020021693402281603785827206950080578870307583438089889755254475468486515015875943015229339625026267422159214531344387330186649872237189821391135607988383451658667158253896060729967885212450774306551272571724191806132022].map (PackedConvolution.unpack 1129 77))

def trace75 : List (List ℕ) :=
  let packed := columns75.map (PackedConvolution.pack 1129 98147358)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1129 77 v packed)
    10 5 (FibonacciCertificate.xVec 77) ([11057060539035188895073527996721942479251707474322333307958700463468584043179136605849585982186448396336695780950733411476092654354890875268527027183410042094718692654959704964757696417735821126014892014346604488093579477177995035416745, 563612131884076047386102998740750750560914300017083202345110986152832044519046897622142474728934803692959001891613284944128034578799425280316723936236994921532241515355072089618533463691275957216269483776507596612649607613583366562234, 6006427461987092428256152122047342857189939392438223198220534729148195923119260312073779638668429980308306337756451973985753984016878832831532101576665471183975757859233136918439837566964509013157626812701185038115899593689553050028230, 10821713517761088542423120464965907583693875557530367132990086372910122154871566065018719991806533741088820205519895218759027502563412571992218735094208083840019647687506777516484500206291794268439816420551350877483893715270940580871673, 5350726793830811585594824303879005523653972978432226592924377329101419798274803727882416316810347882603973840046373871232059014592206373162815813046209234905107720305947807262979338550445431722477106097540790463795981706131430344273882, 8346645119088915862929718764356310422433528028233250577265974920813017201864701473367866613458512443339365165423617630970430558955673727559679151149876014134723566100135907024183636628033469647463388400116192390848144053100400298401083, 5232564085451527749877253677722577130478895676220447754307800478912159197894952684141994340127706916935346454586603691419597614104083873976079321359791183968504361071111684235586709797267340277998480934434178105168153931110376704356348].map (PackedConvolution.unpack 1129 77))

set_option maxRecDepth 8192 in
theorem row75 : Irreducible (OMA.S_oeis_a220947.f 1129 75) := by
  let : Fact (Nat.Prime 1129) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1129 75 (by decide)
    [true, false, false, true, false, true, true, false, false, false, true] columns75 trace75 [(1, PackedConvolution.unpack 1129 77 4515553989254195559217106269338562028501128601710678714515354708021419736950011978691504609311109209653372864212964273386288946121023147020193054681568239134797001069016794215088776539397836248242343674070957338689905103745769335), (3, PackedConvolution.unpack 1129 77 4816301830535050849043601963580401020688386324259127731404476999292197462545573988357616040221523686903144536029203753801676832611816218553145072192249455265315266484928232150591709739503642386872740053992928380941911824528389147), (5, PackedConvolution.unpack 1129 77 2623762446436099099675068967385707206277230014719152060805236180897888505129803346014458095244627656747669031948235156244355416563221852537244891211406005675508128293242156513029367337039058020505313529309258758205921675397168200), (15, PackedConvolution.unpack 1129 77 4572300599392618522470359994675764142419420795794007775783776996660855082743600341695297088652424451130310565222448498355260752483280346684379399817077359118590989003305838775841515926007600576269710929822831806609247511411638394), (25, PackedConvolution.unpack 1129 77 2850270739273309451954912257254327769564347532886770014971673691803340206858473050385845706654745213329509046809352618751566948619545811747847589510939752761972342749157806057255210664538100217989345684572594988314947206770565561)] (by decide +kernel)

def columns76 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 181 76 v (FibonacciCertificate.makeBase 181 76 [true, false, true, false, true, true, false, true])
  let first := DensePolynomial.one 78
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([135835940019702484525598359163909603691669831113120666707411512267504630193232822979484960, 98785789058876534648478401252982620901711287862349604762378354874567010610027881145897989881068806933602514619141024668202572121698942208253452001178345350578919589777312245324, 16035122667998793522207111238442810677878129351296658803048591827596465461488432904094110593224940318996845078669172710985033292559979116210096003160962596766753938015642929592, 78993257062661354649591404148128902064145913348270980225876880166981047372043951302908939499484781529292158954028723667612104076062523207212269475781919754741732829008073129634, 70759094195038079100070300633206495523738244995811886433387327616309240540391252535536862316011933394182318532527358811339482544093824097457402672953264422283379746646722214489, 100433974620911042054694354376008665171271964742799313738110527098976716845211531853886640011685012163542440355367888691257908281077554227785056728066501794925932708497657242612, 74792929506298970571337189076584997575903195862344412486118223386578510687970468050896202964531710956992740128454574608326848926679129543693451547273537175871840820964358976391].map (PackedConvolution.unpack 181 78))

def trace76 : List (List ℕ) :=
  let packed := columns76.map (PackedConvolution.pack 181 2555359)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 181 78 v packed)
    10 6 (FibonacciCertificate.xVec 78) ([58812549670307458485009891953446133808860425133005110385399230656210471551329671263926248486695799666762294570284484218786030014499899827539441414432334635943166483273936199616, 13598351603584149020168300393947172002555593181097285242659544909686837109542374269329324142883892568985949341110779787611080793692276054697535979269709592353088895571066927298, 67011385862056772869938980373845026617367753941036616174054435501512440720773324329925995439569672896761236137399214548467406909512365214953199485566643170880111542640766839993, 17783511520204720055760161447540526924032907698142826945878776700114631466786617603139271380027475500230536195099599946537854258321143068401506523559864431665107817672844583565, 114439160659318888427740981929902342655656326810341703561336855516797382607589915444632411365278805372421798869315571024158727253438041370722880678880084639423809013777917678449, 44513652947516098035993168424764668679217617433218154602249195857273708073954854742203939190987152480879475960089050712694533985974801027027508073861949538203447910409785341716, 21932134538296351619747792681807394553331707762609953289238311680037255937720955443443432667873538978039471914633863452771503950777032409221723631726262731945871568518409499345].map (PackedConvolution.unpack 181 78))

set_option maxRecDepth 8192 in
theorem row76 : Irreducible (OMA.S_oeis_a220947.f 181 76) := by
  let : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 181 76 (by decide)
    [true, false, true, false, true, true, false, true] columns76 trace76 [(1, PackedConvolution.unpack 181 78 2140492385287553807068654776850382911692062359587823156879395378632725888858810410662147254754893059532571211681760880142630688245296135668844934532521175590509865023494421), (2, PackedConvolution.unpack 181 78 1775451562904352825850713572188857166656177866094971953728965400876748720553124866052631475979510909746766955161881443913508339440783559273561768954879851242438883853659378), (4, PackedConvolution.unpack 181 78 3534490215464420660436799870704680349833251820185863015586588572202707553074137461332992078113934471813576009146380260987009293984483614603643974753346473268062919943380866), (19, PackedConvolution.unpack 181 78 2931332811346736384557398788818102788231041901506181263726473718565586251022213235894543137439219482619323979942123487136835353707681719184166627981279429713755674849621104), (38, PackedConvolution.unpack 181 78 3704627751797524139689932727311871309288787266375226305238198610474923227167507789241905490046950235293775622421824182025567275455898916564741462097850734093283850087955165)] (by decide +kernel)

def columns77 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 3 77 v (FibonacciCertificate.makeBase 3 77 [true, true])
  let first := DensePolynomial.one 79
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([205891132094649, 42391158275216203514294433201, 885735, 182364981885853932015, 37547332574898624019733579791287735, 407953774917, 83994064559946752886119133].map (PackedConvolution.unpack 3 79))

def trace77 : List (List ℕ) :=
  let packed := columns77.map (PackedConvolution.pack 3 712)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 3 79 v packed)
    10 7 (FibonacciCertificate.xVec 79) ([58155645928642431951785742, 24080743435001763231521200907627382984, 3640293525190180714032658660056256617, 39113167671004498389060316070453163642, 8806359866055221902565272316078993706, 41790140221804045564422961924993197513, 26114384975845989631333636268819094870].map (PackedConvolution.unpack 3 79))

set_option maxRecDepth 8192 in
theorem row77 : Irreducible (OMA.S_oeis_a220947.f 3 77) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 3 77 (by decide)
    [true, true] columns77 trace77 [(1, PackedConvolution.unpack 3 79 4105800817065164536557866950177313822), (7, PackedConvolution.unpack 3 79 4543310925639364234037625251309136555), (11, PackedConvolution.unpack 3 79 1009513204156733707846771027502819433)] (by decide +kernel)

def columns78 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 79 78 v (FibonacciCertificate.makeBase 79 78 [true, true, true, true, false, false, true])
  let first := DensePolynomial.one 80
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([915468347487710614906103001562917347435193271788356998145571055790029963961090269583177079177549418507441491227872298735738863484066139924093937087840, 1015974398815539015405864328473670837176376674339131677720975155395977187560075805818283228815201396472368964515852520053499355854737335674313009472400, 1119205209168768887713782688799274169773097517412615667188850795071767182177871556690361154534918256663079355003348709714722321711678340772861205694880, 1225243363955037241533053628711896062190393176320293508496608725286101692702916151714188394806686977596056755624026978087266573498030937475226697474720, 1333917075608551870965882352444170256610232171769468351546437362342532617726176897000030657902212676373318818800910067892289396616084957178590440797360, 1435089182170908671640625448518801589546469803915380189474630014549651699012832131098561996801045849735471587441396312869645904991997586353883952195440, 1538937496263875777182781394014574561821803759925871150401640163506941905001812452337576336154154538366283651206085320912065898061626723177650712680080].map (PackedConvolution.unpack 79 80))

def trace78 : List (List ℕ) :=
  let packed := columns78.map (PackedConvolution.pack 79 499281)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 79 80 v packed)
    10 8 (FibonacciCertificate.xVec 80) ([908842268063123137600192152135532534894399637660230205019715820532357548588322065242409004996192358003713666405293774406203240118089637437840119589839, 1408850429342435065914262595002088383583823427373260813278146965838868744342825003938720533413233625739816801566589499978551651067595631800143469205756, 1213832684923472679279071184892349829151409226041339300549288448744819581171894895379342769425850306879716407390868862106799499359443770186534781165199, 1615140876446417109581158208089732563032317948660406553246996724385167441777047999293174648105528552474419953112518823241461829826913254822115706940394, 1605414753048244723679996587482133877798694500139976151427358918651229544679544031118024555171753239811314412855888925828545502585110594263799930473599, 967564482685209358051871853074523779881353667785943138195745928140525892135810164305879672462084110762714738791237694769801036830651532241407861107196, 1266869303286106507850497227882783506324032234696387076278264206207259793091675080321515402564002018815956897044120228324233448581796998087059014458794].map (PackedConvolution.unpack 79 80))

set_option maxRecDepth 8192 in
theorem row78 : Irreducible (OMA.S_oeis_a220947.f 79 78) := by
  let : Fact (Nat.Prime 79) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 79 78 (by decide)
    [true, true, true, true, false, false, true] columns78 trace78 [(1, PackedConvolution.unpack 79 80 404987705248383315996882494399279099104888714723470189148672121706277571374939189526561965499520107694653996646590948571441218686103156564178464238), (2, PackedConvolution.unpack 79 80 542819387384202945525219021453854810475192514620320005501067594129522786302567748158398269111233417025925412005565653689003041280023692301470422877), (3, PackedConvolution.unpack 79 80 5649408104937172236294924967303313309009901650906144942794486552493312630144577985534836951529809758214273259704373064794580235138683028357058440160), (6, PackedConvolution.unpack 79 80 7026004997961956502574368682465878773075471925097797864061554293730999215185088782881392082788113288184526822390288498571399670750649299989447879119), (13, PackedConvolution.unpack 79 80 6061224407718353252644189662431908106154852253834912101040281580447200001514851736445708816842798399078268301429829057172321307066824792926411508478), (26, PackedConvolution.unpack 79 80 2332911858275699241542345038023412579709872781934256558666463903479297776608864223280663652957518303546236392891770375899163321690475158003076568318), (39, PackedConvolution.unpack 79 80 5511576422800820423191395211885377576924159059024706560823605386826527926147475806060599954277853591671118290534725906119964061854786072814235239043)] (by decide +kernel)

def columns79 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 241 79 v (FibonacciCertificate.makeBase 241 79 [true, false, false, false, true, true, true, true])
  let first := DensePolynomial.one 81
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([3686223199877203284958812617882147752206027048247656291468963839114911440257162809358823219676931739369076026164305708119261228523860816501736291163232837291731684606463620599268980806538022445, 7480429830054726015429376140745095690852304022092100064590415340815669291134445425904944696686992717154992931614721897761620238346407842565889515961466422831824517043899947173836168349252504551, 5751296082975195763655486766635217091962066298373104065288839072744247092032278358770448917728740518251921480774794959947507573321025420259866537301425779434320947557172111531645270911344824005, 3554000529378101335583229654766455168596722692917437836283778906322629813216627876159351165312888940963534555016107818240817831270939973755780693718923879279848534745735355028262697425672695933, 5758608435064462172868185975559014630637894533180393243150474067395998360847426232486328461676169927836916752832773703852138753948371524282132343410817162211932263507759769739208000516114725311, 7137470006791883994139550848822327385170828335403994345644462545334177508514723074879598742725795941592968659565521901937222299349887956132172508503951789106852177446112602588020021601296774892, 4460657111006719547120882004650097167374129045558011185481854255918035096820239343031324233687202467625152619362727517406622045885082204981784590186496681729527939585323544650611299273235319293, 4312800734916755550895521152326578300234551152605837023034962311843067552548777995450946820410379908333124682640036816673005155934959216259180841147858453104139058772969549768796950465411931197].map (PackedConvolution.unpack 241 81))

def trace79 : List (List ℕ) :=
  let packed := columns79.map (PackedConvolution.pack 241 4704562)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 241 81 v packed)
    10 9 (FibonacciCertificate.xVec 81) ([723647676321618885622411440975699437351008112828651757334911503619016921461189027990020652089347949809124137035363055570767482084841868795389843913187541034598893766175313023238764518216761063, 5370275445890893371077477547891256070616462666441694979316283071129256335379945551272935845641010538551835236495316929483582632742133488779240640991627113767178260987555202701860573010827906041, 6705904626946395164223751046058570449250664265005161951466421401470502174138261324576554400765473371222244136366340681332331587941241085582524787456783024442962991617136586209451840646407835152, 4937451973070916768715218406187050503348390260222277394090523377709741976614408479712224055798477671757923210116087306649443611366031162999746390980423714670697478197229422259187114352283309034, 3520650558764019680176807514923446910990617584035087404555695247860282852529541644531605481694045525218321674662123070755128990511844281755503872836575125154426575603287161319071990216236418875, 4829536733076891041254701522807468672183285547663785639701786194111617750460979406594210159239245780091316471340713748966845363350972275054594917489062035413430148167648816880707073275611705662, 1322429318128471801686926332018183643296064958632454995547358382263861905587672983975333059474298243103774084326696257930968137210483316418336488235420338788279602833899520670299449947573933360].map (PackedConvolution.unpack 241 81))

set_option maxRecDepth 8192 in
theorem row79 : Irreducible (OMA.S_oeis_a220947.f 241 79) := by
  let : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 241 79 (by decide)
    [true, false, false, false, true, true, true, true] columns79 trace79 [(1, PackedConvolution.unpack 241 81 61515599017896950919864446950467551577761332044759780124465269531886249214819838257898326179118501526588269956994586604065132776170449967475726223918309722275254924280666371029250031219184)] (by decide +kernel)

def columns80 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1303 80 v (FibonacciCertificate.makeBase 1303 80 [true, true, true, false, true, false, false, false, true, false, true])
  let first := DensePolynomial.one 82
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([2089337067188573415917302358017299779699505362179916911181897557457350576609417091992616304174157273346969504761659594572804706324627827360497239308783164533492060931922095510487206190806903782965824865731050994089710797781689278763037553424565272631449978, 2521380827385635886667095813015614528326213525928691890938138840000045475505454101803414598738384366742040471036586037304791569201187746065398849965835651623556249821232237723273057505493037488749151169983503975644226184401703399818396028896864616533761982, 2642293232143155818154544614453085249572828137554300236898909722743268259264034477225970302845620561852267356660800104335078681646112471454835978058524882039055373433752895171980921873784119143534693344649030784083445223881370187115363305120386112420829624, 1996222173773659558469384576861158569787494869283609216470468551449360994115006972351354738431675951255316852586857967598380908321072329751106152449656904240833125742700653389006308777590056450732778094665020433441502056974611421912177843540467092164149660, 1692411163441029949133470431852950698280251950479211178419435038180070150642654261009006223703060038810765042610469377676393954731348693358375737304514129135099281819412274249845254245526775959104896809329029664834242537594317238668605236698260062323577684, 2515006080541209190521239721554193027521049495440511152118585213952512947597640753139843568237424737370369975535715806296417847305752160315323055834505803603743433305400985481564096792385666998476259317519670380029344024471183999660569706450961684453361465, 680866867803728897123481736145727806640917707964015012363706585131657672274343788366002508970770740121052884310725198185306785876586312577331864194062373622608561398928331652116682205755418721406511441842125576191064243409694044568131476511576985388879200, 71583145839824425130913169961487153457079816442306870539207937934901736332998183332416179047623136764334537883532776077508047954942706677845569986652325968484533621668763808616014607030073277930643351334181364078939066880493119551780514103712837462947448].map (PackedConvolution.unpack 1303 82))

def trace80 : List (List ℕ) :=
  let packed := columns80.map (PackedConvolution.pack 1303 139220339)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1303 82 v packed)
    10 0 (FibonacciCertificate.xVec 82) ([19039752974568578929815601782345241743294915872621843244493134352387058923639698586387948113805020776296947032089140802534940506429840300785256627159331107074272911427479426632578789669939780834484989027738713024684819581881166921134993520635601886297531, 2313043733385205392475045842449786864938165124333257408101357235204867687333673368005297966318354266785394243434281236946569952231923704980151165499406713985270259255401320083151181565409667070383634564745414101600266179299494226132007138373514593347891503, 1302313554136717177232383792089703890776712238684851614958658034428473695063787216341098811432833135261658818784535757970353863834290433756070905582572771971542749329058224648518418338542622460200401298879102856399136494380630227257294471870737861630745498, 1244675260673668480833815451592419434942878437003696054045453521536934166145982824768490869249024715896925378203131554319888034866525135300029336105626699180043446617698422647122426415822774787448450669254920745035749591104174184605433665528443719510718468, 1987531795935822080483739126431407548450884634799483664474236228348885079888334329276148846438152649054348987467143562010459605260526832403379264405756880451257462654484283654902903512978582144177061433959578910479485463375234044487782454642624657536809679, 172469712073680110591075975397395468633594982805288185426463970509528299056007213680830955631502062649391024417351944525300288865590604207515709183691648588007732407283289030474259639738350695677609778611905934442148696012889366329210052960049859067478822, 586673354461116626738465774074188013277146197418610657244777532730006542316391346110949676693996013593044361920197766658304545541405163830415430081157155229616737096481491185214007983759419914499050817430559084425942817788945660990386873996380704220363201, 1303].map (PackedConvolution.unpack 1303 82))

set_option maxRecDepth 8192 in
theorem row80 : Irreducible (OMA.S_oeis_a220947.f 1303 80) := by
  let : Fact (Nat.Prime 1303) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1303 80 (by decide)
    [true, true, true, false, true, false, false, false, true, false, true] columns80 trace80 [(1, PackedConvolution.unpack 1303 82 936640829773195286525438236559498032585501110415307013459421587690515938596274425902684713244361621467424138800066412407339967752715341944158838514166559841732793896166234002138706594377167491535488248702400241869820200297588091659315369756922588613), (2, PackedConvolution.unpack 1303 82 197743900068380712986222265671515947278440973538361631935826890474213633201838548959621527376341179970806120090932729022625737365702549646331860487820605918721786455782167095745509297307693258704788478849202314653498333944073368350924761394611441485), (4, PackedConvolution.unpack 1303 82 798204609682705735764005069843548981100711672726291294766293104065890645874731559265900788616511697313419002694941058752579889439357189906386253329129068773416141058886576154470521255227126318208390954804392543636589465136640595080480746941115859043), (5, PackedConvolution.unpack 1303 82 1001669720976159188708076374635563164330246889888927550243432730032224620303410438579751453894339502793137553824310732159201851632819106407905313780148220636673612748494437118935649634091503759814688906027038178678200417757417823164447801614458492223), (8, PackedConvolution.unpack 1303 82 1423956278819306014224000860635293540111026183797171411729337089143223248433668662423694993863662408893762733111787685962051176875410854556892973674475252303797109078449012695793457077084314280748217026477530916531261714703504430934688589122515287056), (10, PackedConvolution.unpack 1303 82 1142783166873309962040484379405094319179909046415334524563032714190915957808404672225733051949897205071468966094527032350837347892086206748118617336231968523089223710213145285811429484951728496516624885577682306685000978257205949479323883139186372883), (16, PackedConvolution.unpack 1303 82 446911059481324006561590293043381558748894543807365568562420597634787420352947361071593828570556301043778227295095763322241033312830232959092772706508292668149538267015694466457631465106770213224935861772675130104939307233070101590363917203107147680), (20, PackedConvolution.unpack 1303 82 1510838233854764682681175703765765199752268905683792961663873058862705823550843104382920149507880566643821128639829272269643527423408980526332416615537007585676841461865890824490225007355616251029495392792300437550041228382948335611111156611024125319), (40, PackedConvolution.unpack 1303 82 381321868765875749778922209345215285000286330258791666962111305261014695237039629822507583978206904369951260778443849879577558779971577907331352778695860272745711577135264155230064851437502085274807924571629708021531896187929958293092376399345554658)] (by decide +kernel)

def columns81 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 157 81 v (FibonacciCertificate.makeBase 157 81 [true, false, true, true, true, false, false, true])
  let first := DensePolynomial.one 83
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([138540060586883894148978152158653880315877206011563188886652508453536409903486218307558037652827251960986883134888668194476642133548939402446008351722719181961568163292055957903456898, 158777584591682081939216842222507552884100458656628255001394563536314304451677544869088528195122146222002148716342579323836890488910398802870546021004620519919337090051676846509731079, 117541713015763023508300708261672248637444283161780012258995104807408705676140074630348388305496398869411235205087362808938315197485650594929111553725497393197733712596904723355165847, 15047413694626010679135982988450883435949557596317104267162023326391824388009573344674475917204477546301975591835264141514972838888277734850357231269911969267907219151692520893766870, 113412686545946950270528511293337908108947151066235716732519559416921554021890936799250093967490200231541005526168527551874803110499304289545855185727614792544640614041838649404294081, 9187570048100193907163702765333442377731482288821600987356146007006922395475071434445229678665869191521426158247920430127430312266213306273208624484383782438684441884843629976970636, 42218084294748732314943616672149257095578306710422941868447804148542953543495859637641331251925957881034251483490473408718762652675034079389356257831062322548831914721355814505979991, 14657602370899248595271730452683823845436501031151017106502923369013590397295643363013084878702546822686076482286880284292728351486534479123456583060873638889507434413555758676552612].map (PackedConvolution.unpack 157 83))

def trace81 : List (List ℕ) :=
  let packed := columns81.map (PackedConvolution.pack 157 2045868)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 157 83 v packed)
    10 1 (FibonacciCertificate.xVec 83) ([30864340233206491662964994906816173688054229232504082106328005318167828629321956489745043282195618322240461310589145146476851599437242792225836057864126591541193212669847550607697576, 83188625744516803393053001156427431415749318700507152608965434303507369311997603425922159879324695419513054481911123852591085287575455235454787042986664085820305812862535303532334629, 26343300093617273773878193317512863175411742801392471633320144276378167807527537637083791331451029375465431676035763695327080610624177378298999289077476435410816127314357518802537488, 86104356886614496710522009068985884439498331759815229544455055607137979897299818518802227876228607183227427716018568152029765209469680406675562956706658948766857468827767807558440354, 48345599480733958657399249332509382693838396986992911388013499492064089472093190242491677458301375598035413856805798291786762967388234032594037666906047415049573211587441143785986529, 32156828960847592503637762311090930859680330754288571162354163569259000678233878237855647200428566994983616082209895286504689968798810234992425453734953513050668591156019433405636876, 71577051326908402921730091190958737559577345656630785643138488093429446357320952782184809027196553476787945371070379097039379171724386062984482984118801623749787134430699436574921326, 48665857094819644807231495270225582262568781810639928005802610879954212020739907786021070409988327229319086225774376012813735157587039474292166396832116483515673205661314383598597608].map (PackedConvolution.unpack 157 83))

set_option maxRecDepth 8192 in
theorem row81 : Irreducible (OMA.S_oeis_a220947.f 157 81) := by
  let : Fact (Nat.Prime 157) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 157 81 (by decide)
    [true, false, true, true, true, false, false, true] columns81 trace81 [(1, PackedConvolution.unpack 157 83 5508073677003137817325783319234573356729538290691435032564126415978264441388511384970724135789769561799389178929784074680301919905182598495067529207878833819374995204477703914139), (3, PackedConvolution.unpack 157 83 2373387654610658627886753531238044654559758363280664306432361603339366779745840954366160823944608848651638205571100635367458438153683201069817766375960768304312336911444657418967), (9, PackedConvolution.unpack 157 83 5890955117731690589564747063274055805254473957961787544500314301234300253933139387823302699200761293242233285736284677483377495000749552731461463078326465882089440702425061925710), (27, PackedConvolution.unpack 157 83 1333953392196745654856211979310890138526021260204619453757737351848200524234857882816360478631112201539461774909379541302664217429538542278107026978656593718421981038569821730235)] (by decide +kernel)

def columns82 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 17 82 v (FibonacciCertificate.makeBase 17 82 [true, false, false, false, true])
  let first := DensePolynomial.one 84
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([1154266, 117947604511, 2773235735836342, 61367827943109357811, 56273392033813334423074895, 5662438920635095611941921765803, 132409928465740355014163518417138966, 3590171031409349413775143528245452462281].map (PackedConvolution.unpack 17 84))

def trace82 : List (List ℕ) :=
  let packed := columns82.map (PackedConvolution.pack 17 24277)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 17 84 v packed)
    10 2 (FibonacciCertificate.xVec 84) ([508223043873625717618782697442199586780829445680112187487369855333382495784477933370643001784528856725, 6743669155751992001798956692109230220448500358372596638748709036803485152916543516760029839646155736939, 7221432123370131077426093428986088034074506798292345533737267309704694590813503322562206938171380711080, 4903985724294162985731859745525810099658615078228760836651632418148389950409724514647074084354966720911, 14196545031721056719350834075086072577802251180495635897071110758603246302299231373227272173975960861263, 21239581189658805453259160842498431648067092319206532005390501992745121209194191154930826702923283337872, 3895193564885976223603316649703299958076531587909477983466671753339605112845943615798399096045866079316, 13913551175508372119394761645497991476973752267388761810291992039927886257778536546034037034254820928798].map (PackedConvolution.unpack 17 84))

set_option maxRecDepth 8192 in
theorem row82 : Irreducible (OMA.S_oeis_a220947.f 17 82) := by
  let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 17 82 (by decide)
    [true, false, false, false, true] columns82 trace82 [(1, PackedConvolution.unpack 17 84 14924509170142403277960411139651030811272780764640900386818921785403135130964308710704556626120809848), (2, PackedConvolution.unpack 17 84 58588856653560905164680987900319258917881462033621039665039458691680344437331282434231665901307604133), (41, PackedConvolution.unpack 17 84 59646438978011116850011822747681806205840830495158594582508580759282643244139168775760677418097295388)] (by decide +kernel)

def columns83 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1559 83 v (FibonacciCertificate.makeBase 1559 83 [true, true, true, false, true, false, false, false, false, true, true])
  let first := DensePolynomial.one 85
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([2416428806616009656887808975646233494131665825127003535887626627711236813754660740666718411618648095976807057099360016750465677748183628209553111092630742491919543666030443955748155056879360316501673014284133679844119197960860718560639914310462292206927907253073959645161, 5420315864884724154225653032859412021063879385646825209858642462141458394023078575338062782432786071375002319726693724684443095946478770984359547614162144230634958994650849192406992217161109596162446735424292445722779767137181223509420147506884204096760876771926962262501, 10224339017715318049051380053986755506779988810353649104525826647030199122715182923246744284434784967393892091028277363060046035845491920951440796046938757889274542404766470828259193767560746508999680994746683306538737639094779742268299499722319931654514485911465755405815, 18838116240264416292708865619725927724197739345588048483814719655208309844174375655241862466107687968149759753265811166610865614413870007690631522317372242821950940892268238312174491320711994496326815859512107366442635387306767448361496867003943842630348193433855072582729, 19521106310359254700956198411209175846129309232236820979532019378534455403081537098465603277638674431888641842749749645285418616440835112428835625787119105771288402338816982522141939385007255806502995170475506924137299735099403893677608690505325851141958890154947341771760, 9004605471774286415247622738912205580307499049887706245616046820887886655985722764021202385428254567791534871449859016043374077897678824954089238590823220639036531410834576095548848645928326105468762570699023392410666631782254453804742521707602093632143375994490987309770, 856125341182921192370506192646286819089879192812364807224669385525012039269613919374414320961388568070890385320101496888493971850290303729688559506374869581451479204074723857438890918466023572687607861215599907484562530806276979065053897139385415063115753894692516662888, 23842182445862938267672863057828368206735517962017838085694750684978512111523472813260458780610581260648999344055454754544969086342474419656674974219275889995798653588775789676669365188018296694585233935467485298367588462209104107251600373734866271597162314738795525027092].map (PackedConvolution.unpack 1559 85))

def trace83 : List (List ℕ) :=
  let packed := columns83.map (PackedConvolution.pack 1559 206590886)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1559 85 v packed)
    10 3 (FibonacciCertificate.xVec 85) ([19443480699933386171950327504731547565313331395165269473175056419789730234019343593237158875366414393154220208551634780399552199634337778316552821448797645934816263750474108059479160683169879631966085292521730363049713359034609276764808442918990465660988943096603365781172, 5985637383999864355203965040627130913771215517404488993426266092238834373198909223955610895360943521960544810682913966044087422056328723432015356248474933440504650801681726798941236628139101679407968284322863513135492529491420911809923194364043198984870455558668931609839, 10594631569497653168456663027338633466026362850804580043523427259680762575516580960430741966756493486831193686586972087273948457291272243812260250834609822616802546669018403152113935981620912293390249585998014282765530008204159659919973965751570600148111400892544699377961, 4336222874376345679837626264150334181138264289758867943632577162872600830528357455395894465591459360877932936428701949151605423150462963256200367264791310637526999382156910233590235147453677759753022023990969289691597017899782261921851001765094628975471593294306254903344, 1188288698840167292721723979457483320406695910877220993836907062432275659526693436610773753676376776425100232749911698943600353176576988565239334714370136505431217665031346850817431657949036676033077489001651690330540435273605127944197493847340168125854472067657859582745, 4063676083232358730753066577447401136343710004861553170355458526138475255616388967323676979798639888894604161372495200530774286874163679974844231619051490191773809632104612384441044550237228834815946126804579611470027738003263191005305752610540734433477423082789453813422, 13862997156024861759814321099330337621883767587088459016524733584991834924354423449711405156081598531533189324869798506306741985970194153248647501239087735563120790114336676897432698021449234182208519394614722032775122621377206275410071868753393461932461710191393127486704, 8888332067945901161905987198161408651052875849876813857278329082690970454611002208986954930810957405688805796066837814543096985046980393686889331597817203715062489162270879285139597516241073670177454163201948776995104279918159594418477472322378120922011630631487873080587].map (PackedConvolution.unpack 1559 85))

set_option maxRecDepth 8192 in
theorem row83 : Irreducible (OMA.S_oeis_a220947.f 1559 83) := by
  let : Fact (Nat.Prime 1559) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1559 83 (by decide)
    [true, true, true, false, true, false, false, false, false, true, true] columns83 trace83 [(1, PackedConvolution.unpack 1559 85 8977286040780494279358538122362166600987181552010430907917372479071577611694044771498931496397659665038768959734729222060266690723476216274285117482484115539057490939388995197043557870103611610941034661314347737017714651374885634741810914531490250939279658953846379)] (by decide +kernel)

def columns84 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 569 84 v (FibonacciCertificate.makeBase 569 84 [true, false, false, true, true, true, false, false, false, true])
  let first := DensePolynomial.one 86
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([11170945831332968058001756195310950021979921759483251567900510333651587326931941610442695914656357141224523921070841406884962649177439150931132153869813158790768176382333550348231951406131050080818942733898134539259578999888, 345685161060176816423531575105242559003444483888688611433930137353982991101106541061418842344336352527186082118598402227126085919261404838917335054350897696795002210338493678575930268852040985328052179627312315390536559543673684208461913, 239682807433751965094308275837457072287397757207637378630193041885194422691540371992931996223123378948539320094762285604209601937766302434760598696338349618726675368518438082779329462887001657459897488738022080910114522078189605801589252, 600298214637722446140346658403773465636067042683071507000642233375027707874324362090647852578423579913217154588694718960855919693518736655495098869973671318258643413761770785307840589837059768060570493681758084999759386307375735368240086, 643399095202431306335818638734351952681872232101667302260418778497468005723559094032520515312426154187449392690163699758264891066086594470634628618077854817644573410872835516277291915699801056339322792920300042706445671201275506016909769, 259333962104153980078653586239293818045593407796503594731318720390458195974261827800931352554789360210105304316589362271370910997927953348080576313537366359967582883249071268074999167433807510729668481142180046370338885860838727983615407, 772249489406537182777894227812071341876120307730705919644035935988524288395625631971445156490498557846633916375294495686676124729697503066740300624245665425301914756917758518452804390949707264047014661800600906934597929273995159594876581, 343049932466051544096344602159354063075051601976382139542892271705696729105187312086415859496275331040911454814685234331408133532614473286724132744108456162479977506662165139127247741423652264345783273920593405905045391895338433888609670].map (PackedConvolution.unpack 569 86))

def trace84 : List (List ℕ) :=
  let packed := columns84.map (PackedConvolution.pack 569 27843447)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 569 86 v packed)
    10 4 (FibonacciCertificate.xVec 86) ([678305585236049278674154729708554994905600568846971788584783102114825164887919658699037114189994898973529208342110579148239438538306950367472266725045754845922063662779743673640736442892014295152630628957830220641393280949598845761209080, 84549213788122822906284582857413536649680004813743995669504453237387819970585447989796229092013093107595614912031552864945219190853989218149032305069717521124323017463391956492916252522901953528676181953081560555801109868262356826863159, 4480059445795397824410609128566651842318363721677087049709354377972169565595751657007340258245799062619211636390038908069958800147622875933829032798346698041393137222071823517130222931049370848703072650754412932620008365323742333783213, 690928656076470666115436542170002716261863484831873538705975251149050270609395066625074281284718691699207147662150261358040204010217229530876280575895547429441115232139907689189719113583477185207532502840763873424298785078174600723277832, 107354968498418299478004863680353122508453049097893829183053388252773614834201750447951792059124340320756243554009885219999214228822333875064178803386174259559564897317622912216511167356353322351816455932940217661831507697106169470869418, 427006089909786405150384138479612807008057909208380526779053613653567541899903044313010289252365049523961746105645157618364146386730659587383189155592103621865444421220263778880600483692043746475433901933275441420564888008063254083823579, 475485820019733334315948791765988013559482689266279247286234655818220815228141321122749187466433053751227341832121786467794236805080919107470225734504004975417013826922052549705024532195119653771660007296121581382891263076107149251565335, 30939694065156602703234789999071888946183251327131926995210090858735945526850154984345901903510124579516030507668861862857602709911210493866760058979438624019131681679666917772807080062053503118442998393819015657494030240600335766866251].map (PackedConvolution.unpack 569 86))

set_option maxRecDepth 8192 in
theorem row84 : Irreducible (OMA.S_oeis_a220947.f 569 84) := by
  let : Fact (Nat.Prime 569) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 569 84 (by decide)
    [true, false, false, true, true, true, false, false, false, true] columns84 trace84 [(1, PackedConvolution.unpack 569 86 222243629338216503585897261718218614372249548048299606159647699722620021018555417197469062423268539210674952447907828193943479573335846022914881156248551069300159760117779933909811524138128583424909991146605975514498659036257962099), (2, PackedConvolution.unpack 569 86 2330140890789807025950979223489893438052877595931619960707625793933676451962958978966293083416076252334164742414337402734278144848408545468980897725869063330391203606240330935480884698438586509788209374850301519676885374521654165795), (3, PackedConvolution.unpack 569 86 450980536776473983006451440267916616517497064843762164138622893476973895321196075819186874389324150729398569105297052798709844462082317665759948843587430261584580805133240679594138808244167646227124689130915089087162542937234853224), (4, PackedConvolution.unpack 569 86 1167353488694531168352948159400339789381508861428809403998601867972817720353753594631770790860099331349866077036951110614938378272664207826577606918212270669831563291529804247773348230372796686146090485911433788293144042769824457845), (6, PackedConvolution.unpack 569 86 283050841634045941652665181138064032961635871621390254495417263890455782678852057147116096459784082566041820591303317187146530151714216643044258382974631484811906207097073957064372826161019110138183838440146876817348255182348247542), (7, PackedConvolution.unpack 569 86 2553847142211243551372078254523287556650513283027364230102077733512153187788143308103076933984310719986449586606057537543581974439078092866578650504466256004517567577814354066701621860611953248255802963186025614537668678417239309465), (12, PackedConvolution.unpack 569 86 1808968926116674579156385859414341640808962816371579207317026056606759489301605403417569623240498454177030466880522464158353029601278696915021399740453826467017985313586846066582533655746816326402273007629075939090698998949200796751), (14, PackedConvolution.unpack 569 86 40977256213411949818621786744460407587082237612001063979453361221245086657187594148892914005023997102605287112802093562446084962415914964856436154815351542326769859626119912763664003652796162205365308231614923335032583888503339628), (21, PackedConvolution.unpack 569 86 1838142943614467440687633501929406326720489294446604394598465128446766398166292479617546265231819241191266093272795385474545204591930942495716671247503781788936109647699879905016740831052409603394900404094925457772807985279625596637), (28, PackedConvolution.unpack 569 86 1081861195892869160426219584273110141647299043568739357988520256928717257972125997754616793516621459684137950575771837901248371219300313655711020366239194933605689088006385781909020865087912144480936906935171611987816160200080335964), (42, PackedConvolution.unpack 569 86 2342434593080233145897168803627911953196307641134500222287309394180362094916635425337174859245205049837671688022717931841113729010858621325995077545382190813162853518947622868258826389090352883261070090408795103782450388615106847146)] (by decide +kernel)

def columns85 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 241 85 v (FibonacciCertificate.makeBase 241 85 [true, false, false, false, true, true, true, true])
  let first := DensePolynomial.one 87
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([1540034892279035647899995357909385105116718914091850323560336830014337649260095924868534482065869112484847107613041027024257867613041865840470591994680815252208040390394372094841923873275952971524867684072823, 1494161207936997473616855152685883780808832948138069931321891244771506196382119212977168018903145529444265032484314329875221142227458901216840486864904988273984604802868126190225347030262678800449615641526752, 1271772527702531799288705735348029032971732240480484198765114020855020633561780703327911116419330322509520287253936322526102232933921203491784827520459959428156240188962392773242376560638738452691775964028624, 266097923443358475055020967432678023446896113292534247797475195976135009185092733622400102745796246930974174712111151724040060765862913631633508638459069473298524150306685231135189324590417107609186104846659, 71671268572661312697664132812753151540291959874921508550838251085157750639652446116108585999950974564253412792253375162994528462419435833335855308195638906224339261613429833415865453335189628404503018242104, 1225270543601995395804250266851022831661576302908067073049840664128251733171078573437232439790205619255739444780646621321531515631458288565916059518992000878520209940031991220725112083811619293268401280555696, 661655007615212333679446108138690706311405647156041983560395531720241575803748443285336440542383915453710391095066694183955803834766880574070604402770673200651047460740484745670725603665729702655287699857884, 1191919748854463981246137755215571639735374840374746357248068147924781523668606048324225230255042307699147044048611859850736133770862353856751747101702618061519233194498658146673236430129966398378700065483540].map (PackedConvolution.unpack 241 87))

def trace85 : List (List ℕ) :=
  let packed := columns85.map (PackedConvolution.pack 241 5053048)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 241 87 v packed)
    10 5 (FibonacciCertificate.xVec 87) ([946116079772013877941422581843800849140039056216723186659152810355839835036647124102540217682593751700092407841143917754804804493436864669648764807751437675213898574706145537785621883168899872788231601913638, 1105800600729627173348046814619268379070139757295298369757502412137167215758813126404492350098139288677620335528996660243441557265310278651673946231086075693088168928809160444493668681845222365298269057839806, 518626465819888121780193820113117729065810402137843798323008109057355620808521907216848961106403015567138936742491564961933568251955790807624336345195423876136932224576163303815344553294809690942918752716338, 310260670151341972445825036772030185913904620523586876252314146094202930378741942436066383719547215211881536402282884123626592833608413142619506653187575314296148357183969701119529737318551796222666616790966, 1714336127569969351135451863881817044576221738668421746160175128062695575508152556560907276511977078854892248588346623250392801748504362349942101433774081174049093142632150618802279038605874168064383933185738, 730882801696860008137265018499890149319730461572762238052671129103912638013800012666545161152086670816833243134933364597585447637891106161635564046304356302958877100717756295404173158762615182016790438769429, 748396590140206369782260399545172810350768328212576089990194708756948872711173414583633425518813683027103273542045983081180054411434745720888288590971361567855541207098470747950508568658544101579570892209534, 934332736668855602985646338329055350696538540277331296290753216715250491944973254536930947339856806756427796496019347428755439718716366718248341299492205218780120472423482874705400639035694711715076049799792].map (PackedConvolution.unpack 241 87))

set_option maxRecDepth 8192 in
theorem row85 : Irreducible (OMA.S_oeis_a220947.f 241 85) := by
  let : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 241 85 (by decide)
    [true, false, false, false, true, true, true, true] columns85 trace85 [(1, PackedConvolution.unpack 241 87 33246585156954733529229001508271620618825987324581376115292160516489082093374202269830969884159160344068152419765326857413035009722437588371599646995919561945830765484700073814840761075927084113136529), (5, PackedConvolution.unpack 241 87 15184486274269059761253836360704322521117014470036282958650593113353003216084300617481924936963360464097887828240115086658397104296465196795998600521345300097728101373577125051604574557463756621628381066), (17, PackedConvolution.unpack 241 87 18044373994193220112839142200776789552742903428532336253582992786934965403344868904277033951076942868581991010492954816783327124023670297644545964029871035219501819849887080068183911695712789374507449980)] (by decide +kernel)

def columns86 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 17 86 v (FibonacciCertificate.makeBase 17 86 [true, false, false, false, true])
  let first := DensePolynomial.one 88
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([2523257259097784514009244567988173765611307317156811547493183890568256634441934410586956034906601276448, 27130491497516667364118638222667772492180534094210305393030274987470480339486892404021545559718705, 275501507231531844509170620599462101391766928895016980234090371990205268657211015799889900817, 2838836948106951908393886660864680485583193951050030178816199029037227923761442662185331, 54284994044984958379952863282513750390199227782935795201830383476583180215561840773, 581344569743000037208492900878249482002404531848953759365584919022579062901829, 5895731837095638215514309288443438202028703026360067549132440288084005893, 60521053348713951093411043995257957961280457028610254596873874739350].map (PackedConvolution.unpack 17 88))

def trace86 : List (List ℕ) :=
  let packed := columns86.map (PackedConvolution.pack 17 25433)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 17 88 v packed)
    10 6 (FibonacciCertificate.xVec 88) ([1791141065364950858153475459874758564476297132973294523363450728003935546717023736896309241077544976867165543, 60951244984613510128220445405389288525022175537918979304535621824201652292193873920245166445539436318029205, 1304299778879251498984726474801747092845967033940027872691641640035374024774556777920951537357454318670916401, 1368994911869555078469857768328875081677596050841351890539426711852117969611699063806404060606317899247646811, 558947475316424411478910253645523612275639484442555144753896907137627721285537411215293108529966172243685789, 614154702054730139533458049876939162607380752468517255842158646669168199137114910089337125596700964297510197, 1667374955428328337823695637841952570245105114640044363540127596843724084813362989354965321271404246757452442, 1077435452150719539868450865467259619014068962556545777771221508990325510088274081747726630592432920033527523].map (PackedConvolution.unpack 17 88))

set_option maxRecDepth 8192 in
theorem row86 : Irreducible (OMA.S_oeis_a220947.f 17 86) := by
  let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 17 86 (by decide)
    [true, false, false, false, true] columns86 trace86 [(1, PackedConvolution.unpack 17 88 2495385411664192187780245229092871594019791246113326171456708395183256011786776729966667153830568652499155), (2, PackedConvolution.unpack 17 88 2250700974561253476051306155306173589846944619582330226577093807801649737574016133558471192352518235489745), (43, PackedConvolution.unpack 17 88 3882976182268268246732830790337534757873220907941237493397658874634569428861499285386167684057430208563980)] (by decide +kernel)

def columns87 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 11 87 v (FibonacciCertificate.makeBase 11 87 [true, true, false, true])
  let first := DensePolynomial.one 89
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([155405248829421362125431, 12102777531485931272412872697291785501770301141, 949130775741787582829672492395651716862359825522741415248512305732402, 74262791918870965348210136878998578464651571092101668284580373896098080881998961337580086042, 121242130122883959715702, 9629429942898174714320009810616188396805429644, 717501934686989843056395799891157134399922107896900658677894856272424, 53130226097812521855888809773570888425375287820960440185019027145742760994791399496761369155].map (PackedConvolution.unpack 11 89))

def trace87 : List (List ℕ) :=
  let packed := columns87.map (PackedConvolution.pack 11 10770)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 11 89 v packed)
    10 7 (FibonacciCertificate.xVec 89) ([222905876788150066251480759189021288136722656161772148054469719701454414359418666675758530310, 54257844870838143550269327961521830654664786918492182603025207257359588090918137444754036806, 338409617402050524522819649470729073232551329096952031505579348394724318573922832779520532662, 343708101242719235686478988917643339504622664198764091118543792735192304159315300395626304114, 199515004116860888476812915658545392075036970690394008695015049965788591939791589228902915969, 418954446229455709474713447169278465962017012714544492018335746079788156601871052571376128832, 328137534901800875037308481098548668432572517896149849354128936325986085115446230292354410464, 143031290304956971583673875283191709096284967362500497489232553155110476087366066638870951992].map (PackedConvolution.unpack 11 89))

set_option maxRecDepth 8192 in
theorem row87 : Irreducible (OMA.S_oeis_a220947.f 11 87) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 11 87 (by decide)
    [true, true, false, true] columns87 trace87 [(1, PackedConvolution.unpack 11 89 2321303809971626820136660544649920347593882355674705336040416370082687617162194920797028105), (3, PackedConvolution.unpack 11 89 165567487097200374320352251341310756813537847307653488080557936002373529539356691984528131), (29, PackedConvolution.unpack 11 89 2157509675840396246580532572279479037736123704621997387205328806249299944311364161688767420)] (by decide +kernel)

def columns88 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 179 88 v (FibonacciCertificate.makeBase 179 88 [true, true, false, false, true, true, false, true])
  let first := DensePolynomial.one 90
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([24180558601857220715757212557395978310498264879451512989726128597238124755036230202247030912022745500935380074056041400741960837587525879333652931135883477267888835639358844658309164265540228854497883506, 3482558426133575809317696671129249459260400652967281546944682685980845831904927746659035428098715429665504103658951447266515118962167713074524883116736685509926822816525068846032168410265423180141017527, 5022251515686016792203194783932815814158297427392192590175769232171351825134250944622876336540624268806519230206567852575437296571967851585325991596770767236021889770969564436131929307337234849001698428, 3113931664981957517077207975465889759295858756467033822376514938254043141726452844215940666278357327270068028565113486578831148281149601269485924561255089497287114052969383879270994792850119114240605837, 35240914026919740561372125875434615464174226680235532404851833536057874307284137204789322843286302725772804307932434880607658304774324962694301294378201781025083667545855651529694709392800310125533672634, 7935696423978997125887336784780122331922958450508539176874918980112020124860500687869230570874373407518945177628523499038235724402070921979396921102019907648748944432663659867681339158900230677517789799, 37774699008707014513129096565925098778303657045346821518406206269721232583483666747144551917371056143974038861858547061568129392766770750141940010715268940794272626794776357587298317077463748991931614155, 49200797075142410489615463777527808049883701837808758056618649390647613279113042629555904764087827072110027621089459335526107538113228292921787971411331470211260609159882590453582652195345242382076553049].map (PackedConvolution.unpack 179 90))

def trace88 : List (List ℕ) :=
  let packed := columns88.map (PackedConvolution.pack 179 2883691)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 179 90 v packed)
    10 8 (FibonacciCertificate.xVec 90) ([33240212767124725393504936620958700872172992801849893285623352110906450245321380145799366095866990015689210676727322487500577342913709627291690614763732614577039920038103621653982469745730595763823708172, 8376770821902933456944233608572600709486127204990857026971922729234855432351239998572620419335619158156552076169549181791266240328284827515594571035155205312393745710003175293626432441061313481575806461, 27919748907656609539746516794878862395692881190933015047206986350834991369112059773666519555269128639896865790594274620039662753110256029461074998940132851234278447714646482577025763226683291369785408147, 13791367778668412103126302823088294569853316155849705570047296220923189060536800390641969983563641467105902058583221624869713388744825570250678299213111098006068608843630183949490501833751057940451171868, 38582913145674688487679952821543723705867645677758219121734121780426726927841153061164109328920295795049343594574096735254099434599054454136269559943764191578933857552783992445307948774134742523571735346, 5515225529693976527095597358048500162276967849880525132645185624264190210528278614141735242719896293376939882799669517191336365861103410528013147305569447739760830681173144866302791684445827222791038517, 32164886255859003681942882769410921972152199702534707301113509935436779041421708315096421221955914874899762771097432197238913802056103632880125662249595905445457978638066595191305458318334584741738271274, 26925470722236075481653186350642843820666523429050434133281612000049989125946621536403605668415571091454294540823730648199020416819869616812891059035842103976175109622793905765074098899130520545142712570].map (PackedConvolution.unpack 179 90))

set_option maxRecDepth 8192 in
theorem row88 : Irreducible (OMA.S_oeis_a220947.f 179 88) := by
  let : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 179 88 (by decide)
    [true, true, false, false, true, true, false, true] columns88 trace88 [(1, PackedConvolution.unpack 179 90 124124436952284923433412866544420480773742627839804657657723933512018468480921450425172611635149213971266279209263718200170978635275919537161759983751786865215670071923000646501434846662928991999691), (2, PackedConvolution.unpack 179 90 1667319589424483372718876001129687544422547376882041890844451051439442268841762472788855902748045332702123855509479391201875371702082001060021041944621138654906229179941572113816707114682821667107416), (4, PackedConvolution.unpack 179 90 1663264332049577895630619835312949165311584398476989151728382826069842744529275173324321586795205333896498484752412330840710876308919923978477185825338879221405908142873940874857261904692213024687045), (8, PackedConvolution.unpack 179 90 1175260717436735563912129941087829161462426707251325551867847607599633842413393229205599710015337175008918428006990294226372659894769154752093847763871052363452193772887220844529520017692580181687027), (11, PackedConvolution.unpack 179 90 1464841773813736431136094933159449949772709757076713178512034596973098840940600368412118512221519766385696991495573063519475656388382055507118396504195793016510625545291315251596413462965132735702432), (22, PackedConvolution.unpack 179 90 1224404619894854272568176267207251442251531014958606531276249187964287539740344182169281201685975156680247976250278326471660454616849588521744516646157810735480156904463653371241867878832516252412270), (44, PackedConvolution.unpack 179 90 1068257515522199723216561618011361570915674634922819242912146859219749229175689848128917573993559309075476807140898676866433427561392010473650544931965694670109432685035263923261973564584857442788247)] (by decide +kernel)

def columns89 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 277 89 v (FibonacciCertificate.makeBase 277 89 [true, false, true, false, true, false, false, false, true])
  let first := DensePolynomial.one 91
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([26315429822915371927697897822074850492895208266380023189171964567668630669528218621940291652971722678756514428535690560477054117240839615876695315694826063855348700427074168, 199420460276006183058295931720593029531616108551880678833028826248897899788103657766648237368901241964146242067222633118485960509679389898147965698424524405164063262205794348593279972796374484800737548708428044226566368961, 1718300336861712029412685898663809172026733154574796759585928641760958829014270452351759716801444296456219021015700639139190822080581899789318483953839983316606201967626897882600042842073249269118433682435924820910791050777, 736218897406310386878107975399293440581460512907281952291916332330018237613306787075201482642723533301338785219165858446481609723149511767881079382165806747175027890763196810156257668659268967701376692750434321288400878335, 339545594442033536261651723510219940408530080021335376051340494155018061994905395929561717796593315265477079162084332196138681078137777504100769021939082841592641624179446598242840127072611632190833130135063522944126805311, 599516888231920564618715001901478838458353115982669360959849712964960024508037727387343337388011729432938495111998804291016423403645316815896487408718625964203665708168527483663253295211061062428684578814916891827937513923, 1573541831180894786388001125565052589845505466985223636782179620642855205917810508748725890605825836634189745262202998727815122634452741430130687241772699468840884831236580282432993390674686918935330167920679779584021236492, 851574141719486474851953470145011399180051402734284777673576027945076192602799094144195943021712716432890695805835028573964237050543936506396562877515337946901893874197541713316930460202093850721904799039998498834767092877, 1273017794628385108828356634166121672683477480296527909228801183747642401353173639997437942285581305348319780094789742574859759084008482949455770515073951783436515520736410903145009340457748720786227851312037412765813708499].map (PackedConvolution.unpack 277 91))

def trace89 : List (List ℕ) :=
  let packed := columns89.map (PackedConvolution.pack 277 6982340)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 277 91 v packed)
    10 9 (FibonacciCertificate.xVec 91) ([1123287118148374963971551371068285955370894494901603246781676905713789097431193782076710579145994728369855285060667188148061888722605468882756404279184265314269578754639774020456684741986265348731614790049141740815237504991, 1652385868765801739086452459735360142986464101396375429296574871270533393321973224017461461858548434012174427193248418141685322664854916049193533372387221982453252581081166731951881480059183611855900539082794994681572687315, 1041182358449381331887375260050439314358172326200378712488770300898709042445387951339381740020480834975950921602623292186789122877813603877534133346012589469163042908351974757987004361193364774239057259339881094670359399104, 1267358618258213476910805757829434961149640015504611770750371292186856388774166578550199861778768358581864001909589536971634447150459163966317479859773834196932267173544718073266327427925257402542097984722134063166265826810, 105585676920965811508881867835009944655302272013415327360362760022485639477717762191866198506769532120297733985476012337519795572203569083651126981513617566978102554852318855979012383954309378859361983398394475641710441579, 557367608008280294214386816082618577985289551930877836698764999250495703258174853437529408359698182245504813343393644671276393656018529007803211406268191486971510145851601522437606593369727096541771703345956086126737642738, 152752923413140478146065327194373541885645904778520664466167471214055207104874025559883488126178800414409653335750475770172619793221835168928871461515187626697113628338487667515134434821830808604492342715774709847386743517, 1005341043309815369460248231255949876942635631057114510390789508197729662627718875271134584016140503257244321201279249664819104921042165121575628582274586582266010356107130127513591814870918031586987439410675398350519000233].map (PackedConvolution.unpack 277 91))

set_option maxRecDepth 8192 in
theorem row89 : Irreducible (OMA.S_oeis_a220947.f 277 89) := by
  let : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 277 89 (by decide)
    [true, false, true, false, true, false, false, false, true] columns89 trace89 [(1, PackedConvolution.unpack 277 91 13435865469958245053993482676565321146954193622297383561742546780569924322544286571745058574477374293495419836015318588720101397944777798691838665542042081053264659446367527968079499803426170884974483298968115800012586)] (by decide +kernel)

def columns90 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2339 90 v (FibonacciCertificate.makeBase 2339 90 [true, true, false, false, false, true, false, false, true, false, false, true])
  let first := DensePolynomial.one 92
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([7627810589741340076922616524187320980695238640686300454145748021890922594308831206520372091026843617713238902639029700303161326728984634303909495500891949795491499750003929087872477497054741151936086683262498604975346471847551746456609064582863170911734776639353162967197041037211933887925457661969991961069856, 5568113539215561658372366752948296083160043167482898787768983643051183178095150221556372536085791673460246493507421508650798979850399095898915151671659069016145514396410239320722224322243597424644091367473296455192231968749495625523807589841840284468653946058958608730104105061895603692112679456755496847156766, 5792648802594739214210667634702617128328054006428303558552032314868477990296419245853990080083096420368716098608259089514650564362523482665694437335496568144913183587855534308627525603175872458076059751419887526057336755836916568978859145036801074301099444454237145185855740029482832209492417533698722159362461, 8741803189674360750562343970871597842493769549753454146797050734638951553499741790422804534595997972576923678361061085484316227775841416062952313463419867127067813719404966310728937353966323464169343327283868762295487779507278854490636494413835530881087734908089300558708677463178737916156291335715787071520795, 859676462292193963277427664298288605849179420358509611219376068652541911806653092505773189655402922392995890516883755356124543315421184628563782849182750323846667995025162782071616632612714008552029875179635024091328166920581460981540523463222403028173590511763650649694119572362792278493877611005212103432925, 6031291565515867376454513421812662884101959130806012642135406827687310170951164246552315038175826050358613554392910366122947308134665747704998261621830037850278612166264204771628076614049539031513652969547025197655668438493294409003338823907019335738813276819050384306183281957935128495966850305011499597996696, 5341248548441439092435820082952748533189236765393110062127856343930885584982681201396531660631692602679202172326799740782947322268415604032122829510052700898009978788074438254083997297817593202451732601675470592563094327814167758814381602056762972041442055441393597707921746086349738577354439823093697607668250, 3752874963602978820456656189287585843386078485829215268529649500624471962222443753107804633014886138926995688381692307080079889280241677278450453869770788258868761348125904093337660835595094912617687413385930546442312803444686813900669485909760736043729365785803051618293714650746834691336868787548275583546432, 1933004063877153458556093395079633470230185286893897853454568358353217958827888293279807004235988249573962138013425662483566935186514829369384845325877052037152586785068818471839814620530844624878106874236157830182306840495524390889956592577789063597819463156923841816968013894814768280452003438802284717315932].map (PackedConvolution.unpack 2339 92))

def trace90 : List (List ℕ) :=
  let packed := columns90.map (PackedConvolution.pack 2339 503324733)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2339 92 v packed)
    10 0 (FibonacciCertificate.xVec 92) ([7855151561480957206281621845250703811183574623420888069315175601916516474994694002272732429862546597868822082060575955455300936367463601716076909991224020820381292722872187943397058500824143523265437352844330765982881924078424408911217279355263853356859240470189926511954637852728896964326711148426807697733488, 3152519682315348869113342415868327433613252736315783859944713758978028537363025886968726096300699716005727563038525369981942789507228431599446776651365035377848407477637546231348058191337125035046830926644397609394481048943812164258230734133299101985657074460451729575203293639328882122350568306293901477921973, 5418913819242206165651336628451914517690495226425339910362701483920879777915457424566353790419573193697715224750706374185791354496792197697476840048400311544880998388044953196303706090216708508653389394128651282523636914144456958509839080903581305512025001269024793089421493300962228734145598962626251198452145, 5483793650647656006497381861532820928301450970427043286816089232555919999613669605419249290887173922570949381915470986052814249355177297587267463155648694483529173922318963852440299173369448192283622417580285623641643147109328456643896768549727844288135807956090442226488768479243348497287149425270680448957629, 5026374480918106678642915335363560873475696388861884042462195660217527970627839291224499116003383385787688625661935662593986454646793103301951730422785216341209014164281879437655476074536636797470153409181143046785802375620465018741880391100616576184401102901229632954420407006845650843093400569517503377821182, 3020756117196743966997057692310007851090606737856520935332997238053956264303185934509222198917176420335001007964656213682960894272889208910532158196400969389299770753069466250647091895494758711358300246013847551297256271126780069164686532149807866900740439957238978035858675396956965425369368843376799496753042, 8252509371538773677739129574593395918424839106271778560135110548502504064274049126457964585971478392274847159555126095426731473622897981334347459869694452684930604341179810202079591028125101645703061256298655292896343649903485909564170191591080097816749170489026184441824561230696078346432561302340287623828998, 3493002895894662976302804113347220454242669528996479465141194833143260726814221257620276811362102080629447278653960618259754396495612482169035740190522953159391119403533313676139740847204512709655883501289630575918784604094045397630365061713757015432686614962614987975611363365863912070493615194749617728069845, 2339].map (PackedConvolution.unpack 2339 92))

set_option maxRecDepth 8192 in
theorem row90 : Irreducible (OMA.S_oeis_a220947.f 2339 90) := by
  let : Fact (Nat.Prime 2339) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2339 90 (by decide)
    [true, true, false, false, false, true, false, false, true, false, false, true] columns90 trace90 [(1, PackedConvolution.unpack 2339 92 1324891405234201221079672721821611521796906728211970726902237532158121737440652277688440632570449682606172455005144294701208002130739576987655088805308650832252640757787952900057637847223936494854724827546135743063175513307890958483932974991913071316967466865258913561863933683592086787452935335024752919), (2, PackedConvolution.unpack 2339 92 40851507398571374769093354909036041682347439857210200721930681479186531321820263898070043812439186691019008263347526561791342158077743487411111826547419078969369377831580391606290783189587966537121613669801831393495349507304253621852540859715126950263625988660780278037982772480561643838080263106367123), (3, PackedConvolution.unpack 2339 92 1229910766430835507526091412277187932323918236994700739545949780594018489589329161115750661539354153023700218709144260246809165154402891317675855674853646082123988144462031352193931838629240709181644195783594063387313077816206065435332956789590736825936428936165174104840349270883237332026890832050017960), (5, PackedConvolution.unpack 2339 92 236193211804056067109254129072327909678724849215771585499583264863449818929923811703043777902195997961798479872222587594377339987474666743084490576763115068500652106416202770561868535136548626371899312393413381857669356220074798603565073559664634664321586547139158045602508003165942852183102262899734711), (6, PackedConvolution.unpack 2339 92 266951876723505760645711593160690733856367748670491669004537811015086210791325203046443659563442554536092820586079087205038482986469978128542643583336762218778847783710070775758365410234417753726504651082129855980904254659845695092511793356030247408649637228890148486547594755652993138110089782156903465), (9, PackedConvolution.unpack 2339 92 1228666581442525870365820881355604776186847002143212525999279802057885237657995872139205674897605641889447473132758368642624339228757501908240016737753666268914158565885809329705986155350499773448270112141276088205146214971206475956799462773505873604789468318661502806141963857594257908647213065499076923), (10, PackedConvolution.unpack 2339 92 683822711440240483204749616037930809731986238514323124865421301267468257520760345145515682682788195282564935731025977708164883684789452543367753716930826973593022230657887823421339161469710173377312696111367609164303032975579347498483710636546762253447978034333629008033624635776040601121115016534508771), (15, PackedConvolution.unpack 2339 92 610705223211701876427528704699087885258677263036473904180552194746888694344940515153253728810955038035411557712653528036859535466666541928020808263534915582074441316484403628921592640091604917628558711129427132230837141083985687935686923684833715255613192147310966083213269868405040930990761725283261464), (18, PackedConvolution.unpack 2339 92 1215278312524640542149707805716340165192843656996040948695695280509163332798450821789090488565213287420845455686539361706418522118137317400925096354798863643118131650539545745121065492082420882471792808916080274362750779970463030311960263794941307275864971113515161898869747850693189197354403309838742035), (30, PackedConvolution.unpack 2339 92 862589018978132860315942816461331596575242562907625004364981464348097995517480702038425997209725237915843789264332926542206226989299541997737398912869654640760872468785938300254041862084218408888753482365555486213405102560988319966489190408131644694892622576041917030268500304709578607004359919486432771), (45, PackedConvolution.unpack 2339 92 130359674165920749614201515865499188796924052602744818498491514226479434998547408923324002032543152456221356316816746728257000882646995606822293863022683346925356791487137695662626531202264592529908543194854371644025078724089624829624072437778860311741314838462643297141087480917379931929996854528396672)] (by decide +kernel)

def columns91 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 5 91 v (FibonacciCertificate.makeBase 5 91 [true, false, true])
  let first := DensePolynomial.one 93
  first :: FibonacciCertificate.withCheckpoints step 10 2 first
    ([88817841970012523233890533447265625, 1484375, 131838984174237339175306260585784912109375, 738525390625, 65594231435373018257450894452631473541259765625, 166416168212890625, 14780724929587540916742227636859752237796783447265625, 36917626857757568359375, 3278943948160201703190264055365332751534879207611083984375].map (PackedConvolution.unpack 5 93))

def trace91 : List (List ℕ) :=
  let packed := columns91.map (PackedConvolution.pack 5 2326)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 5 93 v packed)
    10 1 (FibonacciCertificate.xVec 93) ([9878765318048635489762025275894529629790561251947628929845663135, 79441567118958551303592645791366186059155664035060657518129135544, 87148784233480934319234310229656903745419629207900762740357465842, 650220633147586984667491289098813603316494056528290003790361635, 91840017686778131483823347895056644448699402088240462992316629712, 24614631979425889261155341736413292442322947853819875900453051258, 42642473897319051510330517753082600821097122842499356310715632076, 37472815980410043458338395571134760932302488714615162783642506528, 47574380745636404264830400376627374579402385279536256239964411806].map (PackedConvolution.unpack 5 93))

set_option maxRecDepth 8192 in
theorem row91 : Irreducible (OMA.S_oeis_a220947.f 5 91) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 5 91 (by decide)
    [true, false, true] columns91 trace91 [(1, PackedConvolution.unpack 5 93 1608026383335588645626229551587606203014358869418729244160064846), (7, PackedConvolution.unpack 5 93 642188250888003923949810081838972051261746359751220445794421851), (13, PackedConvolution.unpack 5 93 669101149163374550664462589683884676382342913223933894732173539)] (by decide +kernel)

def columns92 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 809 92 v (FibonacciCertificate.makeBase 809 92 [true, false, false, true, false, true, false, false, true, true])
  let first := DensePolynomial.one 94
  first :: FibonacciCertificate.withCheckpoints step 10 3 first
    ([1615697824639442403926227030541480760922654066260112015272436488074367228659542910080512974335511835785722664835296040289891133605245356509449636249791049344709388115300217315014235746620879260468110901662234076535633455795649006053873394368578729322160734836981402664069, 2151754599289312268471916788137666743550021274494074330618338239265784896247691907310132919275384460524849439766246605765806649119096838045082316551602630856916804251019415391554822391022691396620990223928247520401647042842330907440494866380869465891639894697005376159227587, 484312209230334955305361126435512869117104281587095899087547856695999325395127373785494175419412090857787610193632476826976664289298090855857576533298958069757010222830084457325716106045714462009199318275505068317354437411355684416483593438230877430515061734822796647058350, 799792391430847585686113235966640664157326433975424202854059185178280447027735315176755261687285992844052939998774922565580483272109968614043778860451137003477947259607670292779848564134421450942550412328399497066245101056591132473467134458906020507771181287753920666201932, 1399135904316743800565648835031160731243893495202785415421941879005850087864681415773903727794786649165736405134392110682501706753764171578926722079721396214544231123633163519058435655856187299828005815995379679500554985538042941185812853561441042498404985632235613638873213, 480654894095832851122407325167615364226361300863916475456599448849519171859867685405755410868760192379944619305778538207857264010286195737603089026547770251147722894800941172279706401023734693695630124182707492439378757170404046387896832981692227173387567171709881803543667, 200888391728880251611670084808296857361444943097231149697237715337389236209553282047813112707462948408229816379423921031071321433021411120723055337448128865955304474318531023015758226635084177629470589778339140127744738128059509883970578000384343044335047558977308868347936, 1207468618925063173439914743994248919453701381583897327570983641784954939042205143503483306211891831140263103922664959501442673712270357168621112801365671623590749678365356518368521628640307946031764124876260429233016703548081690041869066952087255800829406015634053430089480, 1928929636735109420714271610108698726142636885136090634458639856203192979776375816708242420590884729551509844085235439151282283554623864824856758931857326723995375114047759627495580498681342620703384056947039635857336174868920793241103482244495261426658370738358360753648846].map (PackedConvolution.unpack 809 94))

def trace92 : List (List ℕ) :=
  let packed := columns92.map (PackedConvolution.pack 809 61521215)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 809 94 v packed)
    10 2 (FibonacciCertificate.xVec 94) ([2193890600877479234762916782455351202416662685147123532812070873648741231734977907703889079787892631193644486349496386031080035895103623020328779048185143982161056622726837048436355419209544638275813184813864439040404053758080306198930327589543225523955371347964547492423635, 1825225577045106280671966702293602109058228264702810636848494854299321487708580910411610133755765913703732410559800803724633473773779602394294777629358748561666877614361774003336304890141220617272516552759805113647486238031947440489443577797212828338491956313671616870272453, 1617073785046726149287966586768758370047011151537321020735516009799401006245582017871710649014855612277183031043491145418449591751313784099344225616905565890393461167414339259527385272754028885622511844752614792098505363908587130505253329610379374686630521132563818443573068, 1563821973203708792540139196544996918541724474527519779334750146327718627923212623118901924995482721492825868679032055871898210936835429199664404200414684436149297130746264786222393853160614735147029257590771527676568786221151631775795065503523710057197206248794122052749618, 1842138141320889983077085023123191210172313023177900031076190503218151136699163231794462650880650655353619423154017733494582979085514700846331154630209733967158398676629713432647866843523298564813498278697491317624114628223893373219939584752842699681701156711699759763848391, 1380273680705882223758462413139865521055744229569368048112459530725639946506149088437209884099265329411215480418275977845924372837964499617035481990572197663512106554594169686450536830656295991459901301418729728767375169703967432924262489034782064443274597198190400465594414, 634399854954528685041490162456624504381460019643980430844762334104823594537027750074761929485387280278054590330201566184263504456955406029123006197113568600959419499114089508579019698024853254630373422461202555520346278957194900077026751633378483049512389252563900753657871, 144068859107833378258322986224067492406277177024216585702140964012947099779894824876042755810870315286371072017558804448308455010564967186931447321689745659826791914275858945268384906041857855543610839755490981269763827153494453279186479680042551762279694100261451077114798, 217953327077911999812476250310212835958211782082851234466689255431077962651827892379610574360558554599416220033555921684925179101441285826738056762856614179241937580901795207592972926610211940361772112180879091448630416904566603108857865505304138629059928945685062967877624].map (PackedConvolution.unpack 809 94))

set_option maxRecDepth 8192 in
theorem row92 : Irreducible (OMA.S_oeis_a220947.f 809 92) := by
  let : Fact (Nat.Prime 809) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 809 92 (by decide)
    [true, false, false, true, false, true, false, false, true, true] columns92 trace92 [(1, PackedConvolution.unpack 809 94 2083029201123450587336446701718522821482041810670084540041677907660539036404766144429694536765868779952884690522227390098827644700667909914175009766024500503826033706555630205694851039929537007756922943999230022233737729220107750829156393418050728086878332360371232035), (2, PackedConvolution.unpack 809 94 469020289339273599388086939021872531849397421141993145614481725257097596927701051145633775274884827594537529477624835599877270441794456714195898972414840552971401060484789496615056417626898647706168682621552641715932848521231090304363600524506965723730549892554786415), (4, PackedConvolution.unpack 809 94 3374979332238304457206704735956575064010957279442516206949127390231477921288951310366747605689881726967181800789573171614314200778788285730994279214376742063038114117702602446890295902511912865267259240863603523509270191389931942507818618789708091026391383864585443902), (23, PackedConvolution.unpack 809 94 2910518150190422451692448726514023721746191095217574115121367805563292684616193120580099887151245524816142882912911974105264325716345204613424283272679599367682731384500174012435437685632692948005465770023494770914757991865693433508669548514779898122716014595075305880), (46, PackedConvolution.unpack 809 94 2683480038831350341310152398391034386547041052470494831533480475225077904968338312847985654627736623620392841540532489716172561033609259381270878080043826532690722706000887304926438700111104689678671019651465865978478391945156260305636365664975003448169601257524245900)] (by decide +kernel)

def columns93 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 719 93 v (FibonacciCertificate.makeBase 719 93 [true, true, true, true, false, false, true, true, false, true])
  let first := DensePolynomial.one 95
  first :: FibonacciCertificate.withCheckpoints step 10 4 first
    ([4618390438389040509561899822125668966474521373994931345439836895110000587795089922981551700921411531481613275774696691491266289428441809142656301502730995081550717787381330257394225824879800363369367359912901692931684936962184242049581437160678044194171332622716868273711, 8820853808398062429011450086136044418026031404241381469710021790168431060255027552784608008982134068770775218004397288560452160849035552554733976671434801520467002676052858099541966938543642797049597866222976121971061586356666811667985391153112171763883998430602037671731, 259274964599562144550475422870930192899609997278591729187952181559110461960879154825926202857111394163574698686628669312061249168955362725584115618992430941755165365943035214594514099749766324482504487399745345975200329915118471950666860657865956702831951483142258001758, 12395124720652489072619998937452836628360963296233661828330644061318227299893185929826618030259764504362277299705978222273817250574678698964035675841196671147730702190263289371460345193797437557600171409048170519183634110344440325995629247723589807440087007806335800610198, 5778741990217472509409412660112623444538609182286955967410495614979716658793629589681871881753987945592083120374291311266972485668439562300372054419247667285561905060998250866660137043535969260172902437744761067526356297097598819591550099087416187578205773240834233471729, 18739637852801931994030193719187174980284461574714814648799760958120858316613046531358380092144308961322649721781634245608432088124970268803343774021122820398086767796082421587130667700705171430416132583358191790411845707462588310027938936405087145721893030925299916796854, 6408208304876950545510375818148110566893442446238582774766894468153872598424106276625613432764213380891223658362775446891144623810437765044547263629647128647901139653022367362120148474929292612414579775682717249836054881233417300878011950446092501246911888323033816496838, 11512499927569074312557970156335655854186786441486425690510954029360587467125088203041600653216769248997500118935411279522759177905551593719666481945804296471538827438975396029990948136142350699789039117279998589455455293057448733115482744175955981577816060505314073313204, 12386804493094668881112126066373891738784075413982558896529584487952030237068393323788171877158054777486708124334575212055327070077022033031949396613186386596018715126675421873430831493525762306570442898026134169166225671738500718681219031319517434392228910700273551937921].map (PackedConvolution.unpack 719 95))

def trace93 : List (List ℕ) :=
  let packed := columns93.map (PackedConvolution.pack 719 49111296)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 719 95 v packed)
    10 3 (FibonacciCertificate.xVec 95) ([3647577949570962591869159988252024331170531498300820421254183839433117068629332184346892370184680186312160113964036289397674681890794439123528747422967316116028909519845929313987544576466252478688693189239485140943608232122165768705493753568655499730280764134217711780251, 6453122308231595316114390891957037965105324985554167997922601306609727935101086402754341567525607140962747411796238417631810569692441620323870161976470364635294325148437429575066708037656217994484057824576751941274055144964825226234308476994635577869760830713272843140224, 10864740597066905084068680436939589024737585343606150481025225285375769428771014750547397921649906468577099023478925430012832329114618158666639345956533426135426736151643309085259284436081190414269741162445800525074529417628754272392395444594321862546687927337971885868917, 20343439664837713324719301224606224074116716485958859018434449777871131838867694069125735759827817634076524234675654617232338768623174875549861117995296456032062835301837759090505132423923126869959833180428719488859567802301865720754511429812224269184257581333061876962635, 13301811322048714872190782925424691415349402197707166992834855745136169953677304124127191293015422286025908321165017185986296585351123361477836513701124476426155450291156712920742818863903300764478828135525359452890488992804238987007722536373671111435131917359360775107251, 7719744455833389393148421667229806727015567866449008537726342030482938149431019455043310697893089173023967561486519088480760786733788687926447466051420123301374642856527845481798790321213383686295659342957596972347375417846734323062838069204535320857766603911425901263869, 4150581855245453079697914358986119323795540792696024643594604945123009394687472613594293504268466517493489733918900960058598560377912985679693450648398771534560297108525725548033081891260302826348285468241929190925987302378768496485212284545259293483914476854271571372468, 16828640561758475378225465907028409027471809976874268996961558494464565675077179518868615704631050758297292798512261311872625270574137449324495531019176635171174085502783275872254028034544435532947583535796866991700959198063374694230864966451121943297652298211514032726378, 20879369810633771765568941927610031721885024424157012070028693951323672645997629973217138494102859031433091288017987725015626070123036771650396815558130675024469351835307943608238421606809678160515589036069759570775882327125994830638852261050550063450218862973660539958994].map (PackedConvolution.unpack 719 95))

set_option maxRecDepth 8192 in
theorem row93 : Irreducible (OMA.S_oeis_a220947.f 719 93) := by
  let : Fact (Nat.Prime 719) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 719 93 (by decide)
    [true, true, true, true, false, false, true, true, false, true] columns93 trace93 [(1, PackedConvolution.unpack 719 95 11282791159654643553539319124584081948851130252195702315285088064875825212460383498623229836162090804826505317498058082027865482631364681352525682725334984777356992735514522852438986857283032165076125857258668020680370177313083686371770495102704029455698150620135557), (3, PackedConvolution.unpack 719 95 38280415190151113573352147728151903552066628408899060836793196720225344123562664351116433646082487993832379454570589486807174846948478145066430735970163404574889949880018298717596752295277319756568421518815401267189463473050783338316041659297254902132704630307281762), (31, PackedConvolution.unpack 719 95 8099337579816233865450883236250182020114032901275699516725346616848902979414969674468907932371516525104558251447334203383996986397178879213618546060396467709980567656518380706940673843016924990425890845038432142763907231694148494542769066298654351823187863690781075)] (by decide +kernel)

def columns94 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 607 94 v (FibonacciCertificate.makeBase 607 94 [true, true, true, true, true, false, true, false, false, true])
  let first := DensePolynomial.one 96
  first :: FibonacciCertificate.withCheckpoints step 10 5 first
    ([13970653576727561287114879550433137786242365963295749315805706437737177492716004042846867723749195509854946039421732918159042157240546823237716359322590176060140969561034226890717090077270061411965513010171357094956785293394194899225042608, 390769140210364845590786051795081108997981849916402955328133478394209977448768997567350707776104839717320486791094067071075712409703701762080785695529808716446721285660425737054819508897030694195562789936821006577588147571465999158440515786907993026862477809555288808, 1086947582242834401349721910283551862078486079672825215316018786478363177473791955686953575589559795801606084893573218286924398804551716768914699721324211688005213066794991315103559966084052389170119834128645707869804155028876955346334028053688053622780843247065313, 235941802761742121936677773029988029624628675837441286273910917432805247586859876099461652979411447226641593501490094081581275787190354521981486611364491949367724348879981516837386046361456101951633549561848540758032024591841492043926271056701329848560914891538479270, 751112131251182768233182520418329635716974207841765925149317643602100902982775933607539832010604027295054500441773064408597196720108144112005858440708849750262586038100012844143121517094218835556023021531579957085797338387666170138776694070713337906050126401048316740, 444893410021156895169838140895388376161440644343288768135827060429047721708935555092045461274377246356287619216616576600569678357708641192066864725646497891232274939105304527047056283486294641101013554649984237108145660445198688250600859801424511553418823200490614150, 1125273488124616247095652515089057432078818390473748956114555251990720019285210470522901088239979170055256193154218606392167867785165436051359882357722662481883932289007072046005203431561568911264322959548770588084993960225162135101345123427232563871241364506695349930, 174987634207972957572224328248584932503751719150775734643103128095997564640787945239379474975681928298871368409822771764242999767376372327272777518672542608073400521882362212684462379797336549170125956403281430501297185704252512868113606780382261001550594468757357717, 83971897936040629442411036379736550778592604132550484401848868277657829910135602173094851231884095224425002750436156766108323750104793688786365929673301571265450166815689079358182402974715474115065397754511105033335393536169771930997826613873894061339488700529654427].map (PackedConvolution.unpack 607 96))

def trace94 : List (List ℕ) :=
  let packed := columns94.map (PackedConvolution.pack 607 35371105)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 607 96 v packed)
    10 4 (FibonacciCertificate.xVec 96) ([1353006913160626542047868142235934772965199311287234791530295445290738572424574714564552829350453294431813245494795220017474703930289886069934734500134521752917133510919165947734480356364220154987201198093917136262010007450919939150044946153011595965203747429744042434, 777984945671088621234090218220679320672844178008846301608490095722064924219472462961307859961087083053200115938174874181067495390585470478638566914795914418805783191626133307978345591826092230389883523164645768930702001861909020428792845168305329143203835707048644971, 953195867637402348585202430205630846204402819386715953357501953908494041445333789081712567189618696877861727853176956200223862242469122760742954423653002069274573266598855852422404726806810432642211431675837240708029989864188873772733063401031526009914455323925905919, 839804531425933790481721863401019331984903993216630675438692170938162440719129387952489429452750837390939728653146351625805078188624374923275287217544970384714853651709915537440923942227237089221190962390221496927219571316083749895240755381291537621955093898944250327, 341309118825218150927276444930318402984864566664356849638044314604617060703106981596402138035164426952167956929641131131430756444872000369854808836419403884947889958766555388351948940299653792390359897798806091989684429857926656954156287275147489363234782719914262053, 268391333579944972447720394372702746311101645644709903733432165729353349682529210031472978780545133463041029579869735023292411063486390109102260096764569084803417184699346532686125276723642579047463242969660309990567334282507942052961797436608365290671276971376091628, 250968064615763727385175014284319784567513355681643675313896211973758220701704538022531895074113065195832464623773763435917214190663801823154223979060353345870766311272125062413677433184312808779116891237414714879908623048788656171640156042637669234190811483722542667, 114395280723885122293926100405238850509456072429238414513389999469197046988117869117837975139079428203409625292202445509233310027310321137251711840062133763122338301774044952190443069704551212260968770067635497814154276795165482798627936260417392853158361025943100553, 1453382635361081157972025528333936485691485566275907116797516142042523924760351581462192340992162498215019727643105792814220321990043050769954357582601164078733618637141454520339090607139295648393302712107623395949699887007051572288368204621769536777697364319991603120].map (PackedConvolution.unpack 607 96))

set_option maxRecDepth 8192 in
theorem row94 : Irreducible (OMA.S_oeis_a220947.f 607 94) := by
  let : Fact (Nat.Prime 607) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 607 94 (by decide)
    [true, true, true, true, true, false, true, false, false, true] columns94 trace94 [(1, PackedConvolution.unpack 607 96 2259497283536511702214429480550492505241552896232713736437130163568505624283688535790517379210021408940896644238357289777716817629551175306857032028569894606873643445151594570473673496032538828787665101191698665020310411673061337829829422699750237552983731160135), (2, PackedConvolution.unpack 607 96 403662535323865172982819482841234770955927082495884595476774541084956887791596795262156581387469587502876513209967092511848350169895007373108714212595172761167030573100972495960364221092737355574860037838085178568172566049706846369974841410008567021597626153690), (47, PackedConvolution.unpack 607 96 2663907590172118263917915822128059187517009783073712507313098257633075033357466987869698493784072676969644880459198896619634854803461668550895367933390093168263866479344363623673071806941768751203637026728003473942920304888469497168969455065874123986840325232059)] (by decide +kernel)

def columns95 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 1123 95 v (FibonacciCertificate.makeBase 1123 95 [true, true, false, false, false, true, true, false, false, false, true])
  let first := DensePolynomial.one 97
  first :: FibonacciCertificate.withCheckpoints step 10 6 first
    ([17221933243081146020371062040657727070538838623736486838234209494817012858381634388028345206343657304284159094416304149738754246244146550541196945193219689135374541031492620780537062144987297297663912082834967775006548866342353740153010919632021352362013343964568226019136570749352707550029144890, 23664772734785733340043509745559986123359441472538287316136321914484789887623269463196649943847843960910393764890443391293800013901440271363505519424425003190699917106886510290146529312436410953352345150976745786924378363635700053843279450519251456351118299786622476548018021184848575010814741407, 35467472824384722700791486987199980862700419536341365569438019041147019267799100233108976720070589574972241075362432857458467998155138785725937867665793930956205641884351549678202827938303667304206334186432381701091663716637642059239938811002453692705492361539950874014762417908696600763893285199, 20719216978148429590154721168776132947468716384695895417635841124098903209715508924109703384508590442767466321692580033448723694077390473353153977308743730787953468033969046535917666258751828021233683028886361794889083464880000993507521497326960361045525384071902582073984299711553171838127020971, 69535497235161206873900260740565199857273942481583803364754604845129660204846491412706411797092374322684350161719489450109820633052468534516379525003012486696372015077074070719834049890989013486959907969173604980383112642533846668340587769051078552562688899888884103144717665126273784630156844791, 9672195738464772437556362038447061009968506998362985132090163529803466805857142933986990053924724212077068292183360670893492758907648187887182437944971615261139621328292897639525797751675105740636136769904452788229270477452379146115065023495660721205420620630196752529893439837712045141534124591, 69428268112739614556321468789147702503504043017132294932135404205618135550979729237372820128584236336334157158654792093034262068944027725012136568637215188923494408738364449122207178438066135420213887856064586726459125564362291774777709268474515090488548528928794422174828090019892558468627754973, 34339147420395447236510412413572788710785456712154968295374065182580177726717732269427439746345150045237871178799868038343041378646266319413211391827651039983683492995594073617634439724707719482762346941200148031933636160723293845611733147208213218961398539518852310102791163027042623314906514903, 50626252838162382289672913874499426355077083666253164396508722468811288282909540677432581120748003993194723365817637862189415342886030479024859376753834574510237703631824720774395593378145826033665289797005395613792349296826671041290121440110005187478870475747290832235639405908191227317884293121].map (PackedConvolution.unpack 1123 97))

def trace95 : List (List ℕ) :=
  let packed := columns95.map (PackedConvolution.pack 1123 122329514)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 1123 97 v packed)
    10 5 (FibonacciCertificate.xVec 97) ([39931392013152316980071346892586073556262230870884308818800980404833518734742811076799472037326922119143951603594548404250446439694884160496145837897109771470089103597573660774149927210666603739665704646719708362519616917010300396991278219558397749634978799678411999536957736472463438743387555784, 7463066468812142279407006520289702712428081486694709221593560106753912118173240851208319522855895892270902296070231179060549244764047964384662390335066279453028520698286512631885505740029487743478759041078352602483514869338679611410218147381665791928730230364319832201185181733507225929253505431, 58844823517185130109826243296294591779257633729724113163376197662611355546116673685490484596726672363927791074791268786866124235907246329593380398259003927397428578338367629855577104238415081958446346247995296976470146869701619725522707727401620421868598269590474753194317520091022299576603414005, 18456567217463502832823012545885647809718054019750858419205215233691203512993515596687697472951912508625320700045902328046505341919812094128679146573238004038757768657468144886523998466162987717672738446417524634909002901781336221396821090825435246683758455862563515362808181513096321795649832611, 16557276048558499614939413494161289865470855366131675695660329514388096865632870736004716901311494392374482061293672024687979539218501635562949752667624128063950680841299349577296464422063151981968778418328219924903558953465775613350595962137046614661405271580829071138677906614287559257829763534, 3559606976499764616425395396430419465499503058888014885442402558997957216705975334700434323017218580307559737354322711357638892185439295838222320005762193415357916799076843033871449411610919397033326443931240813992468572752632952346453956524436356853895125529985793108103803768670574264066393441, 76544407458822131388510225899099102945830421388496521144236473419145469105740021311588420656050373312265034242734283775099587244657505123951380556485251974458785982094055554193692217062769386383406949051841860431742583986934804881471102071382973583943710868343955561344785955423870473226026929931, 69351314945219028370602773729372468241685367131691399696307732036125462277869203112083036431930122052662544032244495802926383686839833784498856665583005988223714412115734828733331861090686329754754866538542693266033883520476671108097468581081043297922386647389615674488539676729967955553460557624, 17311641733586414719513645297895140846474893371438590191907646012971658642463238097620944598635916528288917321009099226874786588951111048316911259245186844625668880542887512710903836037445016729959229686471055727602318126086188064280161867172048108492638215924494032778413379991698053164078847981].map (PackedConvolution.unpack 1123 97))

set_option maxRecDepth 8192 in
theorem row95 : Irreducible (OMA.S_oeis_a220947.f 1123 95) := by
  let : Fact (Nat.Prime 1123) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 1123 95 (by decide)
    [true, true, false, false, false, true, true, false, false, false, true] columns95 trace95 [(1, PackedConvolution.unpack 1123 97 57364130403935480581589615885745869045946021251970810657731530781065287084984461089067344263702605052078063182971354336681031644447690027571215430558799274536631409713893099339433490647784073293167593935518456546286738787045337091465122890319493971767775926369694693100312535510195918464177), (5, PackedConvolution.unpack 1123 97 23215303434923729203835783852907580512134455293811712434925572215648998405942148760129939956005795804127550523992624503601136299675486606047113977783409626850194719463279583695808079310886699301807891306704949103714407173241614633514680943414149110900138268415051975555270316586182355359095), (19, PackedConvolution.unpack 1123 97 8481195674946531226201282827406345923603838512410131958647537432636470131173618164865523027757755186628148898561495572455705210638841125695317991030300113051692214788590680030035158855236560140678383848065588138704264258110124123970161286248258773896816336865128636780901924103458848502480)] (by decide +kernel)

def columns96 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 2 96 v (FibonacciCertificate.makeBase 2 96 [false, true])
  let first := DensePolynomial.one 98
  first :: FibonacciCertificate.withCheckpoints step 10 7 first
    ([1048576, 1099511627776, 1152921504606846976, 1208925819614629174706176, 12, 12582912, 13194139533312, 13835058055282163712, 14507109835375550096474112].map (PackedConvolution.unpack 2 98))

def trace96 : List (List ℕ) :=
  let packed := columns96.map (PackedConvolution.pack 2 393)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 2 98 v packed)
    10 6 (FibonacciCertificate.xVec 98) ([22605959067074560, 112947365610266312480633336684, 56608017076072659617788686762, 38475195030211965228362393026, 114305204928625327811719896852, 37724265002585447218984584430, 78910903525245138491115143379, 95536894051988933017004182823, 2361769976023780164627].map (PackedConvolution.unpack 2 98))

set_option maxRecDepth 8192 in
theorem row96 : Irreducible (OMA.S_oeis_a220947.f 2 96) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 2 96 (by decide)
    [false, true] columns96 trace96 [(1, PackedConvolution.unpack 2 98 22636617861218382169583985810), (2, PackedConvolution.unpack 2 98 7545539287072794056527995270), (3, PackedConvolution.unpack 2 98 34569023622084129319048029947), (4, PackedConvolution.unpack 2 98 25050261579011379367217558420), (6, PackedConvolution.unpack 2 98 10590222680789411089783414901), (8, PackedConvolution.unpack 2 98 19261770262304096016448792823), (12, PackedConvolution.unpack 2 98 24132120465691639755297882933), (16, PackedConvolution.unpack 2 98 274748124165043350032007218), (24, PackedConvolution.unpack 2 98 14770819285829991878497682543), (32, PackedConvolution.unpack 2 98 52399544841417239552062704907), (48, PackedConvolution.unpack 2 98 60245129606851210915566803520)] (by decide +kernel)

def columns97 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 109 97 v (FibonacciCertificate.makeBase 109 97 [true, false, true, true, false, true, true])
  let first := DensePolynomial.one 99
  first :: FibonacciCertificate.withCheckpoints step 10 8 first
    ([122973647731400478676976531, 834980475072413218454636462224725530096919313660176, 1032915770523001608700414899502711658038687621102419720567599161948032215498, 1043392360396220062059090837192886601958363921020828755899707795167765018115273660315600841016674287, 6029497456657303631018862023427675084289873456334067388850054144815231041853714083501411740015172602652816808912688173319563, 22767359741132887132872938661652250410150635911365770090708233736613349735533945214509057496116990045457766202166067045766854761847290743392552590253, 114774532651529905914563506701557006414251253058510850555211116173149529450078741080253566052023869333423941723931397477952503703724335792060356320739303488345518713581385799, 150533779408206180977160059281016649820071561201634999184748116529533370628130394323086184736210648896989905055305345933301217388546400661051481762766096601165464133602042310884619474491247374783830, 4030944515286063338469606753987066273812955124079386672399516725121907156115680055599754593181752135738375132944925030523716777363062452543664813984763507567725216086554302054074624347558438998362954549].map (PackedConvolution.unpack 109 99))

def trace97 : List (List ℕ) :=
  let packed := columns97.map (PackedConvolution.pack 109 1176220)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 109 99 v packed)
    10 7 (FibonacciCertificate.xVec 99) ([2555918067748304406276546627725541860220781966122721022579904589254659840713706210909936461613450426326884214478304949133179714981692011911406624351693163389890544609123861812824101700529876514136636208, 273374879918134973922969530986869384140067159610270236575169710327689065973985036877202977739723839753320232653576651368594938618655294732304494729002363553880226750250488649569925663139891404272175775, 1742339098844165276752708557049288466897295116932009350846027495894058939767768682651838860224241035874907628860111952698546571112443773207219106251029930387726542166273864224477516771731669100963220145, 755215225018730453819238763646137381602557812842675141273778575150937735139764960878049080465131476324334667930193744101713610208141028507417973931831207182414749639396576026020643610902347510853379577, 3650998317366821081586443830532574441763102438007791901601374382608642744953502212939335945164367158437781013740045507407548732178818008547210874570252483410780226485849448542559347037564395713095674445, 5022513905016337447187354513460588144008901042348623497704072772742459760655287406135705892321963217011198408477977072441140185880052978180433505137872641505965698152673820790592154617182257894948397981, 1777197553128424930789399942742275205275706961871856886557938432468829641517690272127039561815122731897140200985064962472303224844453361568127105063804476301446301557644376767065108103144485636824220812, 3435384866943353900633153393840147396806133488140931798913730035617176126702813259097832823107985224135726144698232630242957648473926291242009124655238020063604372631933474642800563127638896708921982690, 1172640810931204453408944293614645466960937694518466101608470809712418643451461761955663499749739373497386244985438037245725383368991427108460734639957173623914770808671289702636896058151862453149424509].map (PackedConvolution.unpack 109 99))

set_option maxRecDepth 8192 in
theorem row97 : Irreducible (OMA.S_oeis_a220947.f 109 97) := by
  let : Fact (Nat.Prime 109) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 109 97 (by decide)
    [true, false, true, true, false, true, true] columns97 trace97 [(1, PackedConvolution.unpack 109 99 358357628806660152299084437527371041441582656835609139382563344827202134109603878627605876163115832552593303910334124440684122022926964573937124446589660110623553829654775592428820700000699484011546)] (by decide +kernel)

def columns98 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 239 98 v (FibonacciCertificate.makeBase 239 98 [true, true, true, true, false, true, true, true])
  let first := DensePolynomial.one 100
  first :: FibonacciCertificate.withCheckpoints step 10 9 first
    ([5822471335993820276465249288975004468235460364081478284653542224907087059061581140386491102255422127166365221560142493534359442917808517011705547214442569812727715175360927355810947958771956791783086054966933702359242099692682250930874123, 6286803898247856744147808564063455276631095160280964964795308468728320206473933140007270706790269945788941413705030437170789808694220642559432357225577277220495523416513689764663356098770299923178955989094287907683960587513143356379723093, 4651798865469627698362853161028999123188352476577053389038788979182302552240890463185901037253747281834051797289378347792425444277593443870666072813846421174750948577356539762759290718755259115029068521190836857530865764936520212918933516, 4983555884796826310811012134672805070676987269627314753526870753501429063868280692587795993805266317417307574615902522028458413361091499852787025476784485719253696167067709782257827439126742721875372207365325048322906219737966211292709805, 824668494147022496028437432718981707368816066461407905198849332066831233092148353315324148027889485160207775770817236469192110585440045727940252836975032499786085632776599197568339737983091513921025232692495813223506149037277171468250969, 2392831105692250952623359323919505227891361203031618629830201323707529788325757130130231633162579932888030426320994698257404566557665202630471016247068185602673572538816475408580935924805456826398514470123982862892995889231813226541103956, 1381086489358689342209380656936935519865161276810850798987873133271242861513790166229314390423339282855543519829555254365176252841853945367968214587354867114883733088221701651941521490026090097960208475754334057969106863657124081903164220, 6560761255020126251370509097709305466695036344027839564500945068482584950629618810821536001705804979982432047322172543584969113403277744200762291265778592869158757360292131265213893873107945862936023575567272959990461178666006847344260598, 653594352901718709568036744844964399619612921969436337922167752320688369917773572665151948124528981800785519364027233408451527694454906296381749816947362970293486872122086898309853379397805856802479968494355943988774874413452854268414149].map (PackedConvolution.unpack 239 100))

def trace98 : List (List ℕ) :=
  let packed := columns98.map (PackedConvolution.pack 239 5712101)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 239 100 v packed)
    10 8 (FibonacciCertificate.xVec 100) ([6764444565374030981344327976456448902750231806502881663454052130991233756280037914902572722963124894696323983775633758457248395491696918612967422045773127004769609362702376630024283580410739231500197246235179334224513748016646247354998062, 4684912031573212807536936498071409747073219578464740417789196641800715867546657631065319745767647261451128597348056903812957250744388035674261707238589492886206513074792352768741664029503963005446651652011528475673193550460500868595349615, 1045062979933205065965079068343099380359110554189810294513870229094550527487692431276439194181091852901325601150783139259578993963922604712119286982863128912897596607326790869079162525358194065664625511208904483619027712891011037358411150, 3093507409393109954698497767293146931036528989554171281334818996494372761290855439782465078228250822830534860255282193348689906704035727357188183925383256108600243233229083314026041834930456320636088700906554286307241336354090053029421820, 2300458367481677210164529313488598395463331373956403448970690883685110047187121430807720027933203977853579459310843164764120654399543024447287389361821254413580753510186812582729107157557526446888388341206772218012979040686229261357613447, 6574986190734917921191260498648443691546783348245354492807978263537299552992069500145561773515185952714858893892000486390780692672394768070551648808906380123248303142737161023152153510422015275167195743426040154578743242988883831909127322, 1422363572289681454510099353181893645931831157719500690191077704909486586602582774230499896049686318802602026639387481352293981460146050407797917709273547896698034124447933618464127428744737316295730974274501969544124049997313636624985497, 4342406330995633249701281799764351472826137025676197122603250882948432124012382275304242835959873483812662235439916185347026914165498842620797563790105320496685437564108224958328462572065410846013238234361082979623054243671664841900954344, 4686737828785556938141751279553163083610788699987314548371224795054447324805820649953633189930423067979103139376702133043383398687055418139899148375908711220354171215418984588237112886283478587403570277637250527838477616032623501729147082].map (PackedConvolution.unpack 239 100))

set_option maxRecDepth 8192 in
theorem row98 : Irreducible (OMA.S_oeis_a220947.f 239 98) := by
  let : Fact (Nat.Prime 239) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 239 98 (by decide)
    [true, true, true, true, false, true, true, true] columns98 trace98 [(1, PackedConvolution.unpack 239 100 85436184003565686139705898552086646174594967426548286876658209975440063051026898436498438301991079466643996653979494715285997216565901991048181634752491794821759170085191487315674939149096130421886215144783327741766665285720244061536), (2, PackedConvolution.unpack 239 100 17653907767880883463898737943031975121478075624869630665720160234679821827053158257221653032469379177498156848618555382707722742207370396882509190487333361414723914790291080812996951301182098908268176600325916041856369981571752650305), (7, PackedConvolution.unpack 239 100 106720617788550672641319230011679789486536483195031962080038878783906806603856019619516593665409705370213199691469467298171495027280716632676173651508960455527520173523088705609062459524468073410338267964845069258103929470834506793945), (14, PackedConvolution.unpack 239 100 57789304272767955342642064845440735819397361525683861106126742128037386084121255528377580623091320207979652720887133374215228698597782576986859258578446737783938988444890211548005254404203031952877467765583972537406287107215449725777), (49, PackedConvolution.unpack 239 100 71398975942618111359640071131487221960847998395027941910328048077468322911723552982301606051375887764668358225707105255360571603522878381312063963583805996775272690730924723201752382541205593959674790241896971453324347555115949080662)] (by decide +kernel)

def columns99 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 419 99 v (FibonacciCertificate.makeBase 419 99 [true, true, false, false, false, true, false, true, true])
  let first := DensePolynomial.one 101
  first :: FibonacciCertificate.withCheckpoints step 10 0 first
    ([36946777496859849346853109776779179745310130381047241324368442410230146433620774147889677820673268921430288892537740147734707412975964043859510994517612611282045102520181137567154993443203762573310528233412374641116629252671915535351227935, 3167025899443698243855163030166941484347240650006638925317236198357786506688215762710013555907618287441854428547051883665039118352071479463862487747796511513766400703936577891724568237343459786655236107606363581944136434912501220584425259875990932021718829552404146, 3266817299596843882298146798626931160019081629437064482435872053766669457426694251093514384931699541820701392497518481667236306121185623352189463108970632766759168096356079501119882760869083871028332778398680403823552489804334795633853070307356248631449523522120217, 742015643237787726335711094958414496333892937360933811067824570228345490756433592476371116671513036293664974172434307232059164350866950574818066078641574625144703279616653052040473662887801318315122304658653293208464595781377012774730086068461908134442431086310699, 4651309169590905902876763094995461885400046775857254659416656289155353047992956110373327564874834303755808137465064242208227115992763159074588692576893005034625977565331316756612408407473288339507839924280560438147127744690592281166166741026358971616240632479864476, 6522828671568166422386781565767861490680430103886292494208141704097013482493633773476128258772481151975485937081086871296734402885791249732965622215217188124141713313501575952739914035364075057087620485023427842591351116940297065685087613990050516581910494815280424, 3854292995472220113211482593008153562336760885941396689922168825078651013855493311456810360116392737705451365327558992734031942920503791577876783335200162894035676630714731015430977654546320144839797886455321234448063514240056054904732598488991557744924370430720449, 5828476637435157256053832550739299420207764821937079609862502219131272310961966324153899883408152044476040940817526689859854427307347071332923724545573161671688791719417588149664995320196006871723736364060900838075428439825753039528651810487867521300785596849684736, 5028899949050420519240780603697255732579687627233163326176848333051984267145702470956282117448338325951127186340453381072788914689716948210716070269124407762620758274652671596260109429168215097042473398196436301817051598899010277494338883596763682268666734502770230, 2498663658869515024210105193860308583639013077963180124136245474122582188946035429848885055017417582185040878318662676969915147866500257656046693984482953827927309566436809785362507025349925781679208145976079519155871877695299620230293813415587461124616102873983541].map (PackedConvolution.unpack 419 101))

def trace99 : List (List ℕ) :=
  let packed := columns99.map (PackedConvolution.pack 419 17731662)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 419 101 v packed)
    10 9 (FibonacciCertificate.xVec 101) ([4690742765160295269655014830700393028460319368629480127625603650541683774621484769861247931181447440319169400902996333114696014735931324796925719058736604388687302286742259002822787074318591371085138989061866352390160638634601443963048762385015684600651931174443157, 4362207425462158776681519077889946189907394999086762722803207046369129064391970033320730982431884774490439580598318311333536228701275389492885593050184862028252091006691182973421919478971340672859630059334448333223443186301119030804518801138100625773025331279649525, 563955683558087590077299511950664843185408678606428379082291474886092215031760002680834799409800677603805540580002477456505477744670296435194816152998070695300042753428486985940682246791735127661303479933195029182747675555442347087966956666643696792475312235259190, 4360422663537715812429772510932687602108388658805133445551726398438773035782852671208271780446073549720752055044613761711177916799712692107038411236505327725901616240565254290919745665224921191674157748409887981873770522016663169230027197129154162271835160749521265, 4070990208847193542578191194855216154392688914510867814022479115631128465200402274620628190282018694828952249353067089330290052705594505069931076175635576448145282978545536445715611738635297045016902102096612224389085631570825794927896215265504531715741430317242894, 5264153741884928484362772100906093468075462332746099089365467725841284461062899308938570473386570376987095477522567637675506648739100857732958362696814471430928120856176126585930662486356230403976708958088549930401879243395019899017564557731422641339027830984443635, 742950188008419670217299396819897155471109337894419226997977032630115527586283392150306874969180373814072617266168411255843289119507496680332683885965364945470420914519691633591090547871538744912593360324094726325731652446885695269084345005361372311931988957008935, 139768842494296720922332625042660829422422413165099210135460641398511688056175980069026556967621647700349832439673054888193011056570176441116934762999030099750899147065113060711829193901926863920371615169060540978595613561726738921008769267420457563507681454913476, 6698711766774034761998922773809459587484833121549463247939939202584936933340970180881633347346116865956042701053736276678364828103788576285421680023742051250115482235723114952019163735301763780510423532948280163067712003993427206983386948285177689811505294181505620].map (PackedConvolution.unpack 419 101))

set_option maxRecDepth 8192 in
theorem row99 : Irreducible (OMA.S_oeis_a220947.f 419 99) := by
  let : Fact (Nat.Prime 419) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 419 99 (by decide)
    [true, true, false, false, false, true, false, true, true] columns99 trace99 [(1, PackedConvolution.unpack 419 101 28609263523647503056336861293243021900283425561209815502064510325265208705713592599299634130302693999964937959984267705775974266391556778155052951130865443335055673176787411262244773416401742146765250584060434417908619105378278521373007121315060314802360048542), (3, PackedConvolution.unpack 419 101 33250333716325553540669286608241244614813367862263230151387953925545670480866873712164179183814843274168422972128979914167692084954623551513254079524460484255487310375973502087496446139762265780953601522330090352302422924032068860859345738224552687856832548608), (9, PackedConvolution.unpack 419 101 38829965293273513313861762438555240573880431882275071591381509082674130814520343988191653291060453909055765424855442241294904184894104683126097749817509316652967281916574944825204406052531982276276501782816453643924106544742388666257783121127162001263737034829), (11, PackedConvolution.unpack 419 101 35092250934465886105423723746905574138928092647503535920792612929373781375145620887273659066784164813997211773405795361571945846454239840469600801422644439085320210228418391692650690611661007146533960863142228052659963915783397858084428181685611738061128821587), (33, PackedConvolution.unpack 419 101 8553137193873397288494699814640795992438048697278261578626683998309097574810573259728761830359314057531301632443924950678626354646851411321006281127085169586897656297080500631947023424110108068755748715334859365051311399437727043752846290864971953484579816717)] (by decide +kernel)

def columns100 : List (List ℕ) :=
  let step := fun v => FibonacciCertificate.smulVec 479 100 v (FibonacciCertificate.makeBase 479 100 [true, true, true, true, true, false, true, true, true])
  let first := DensePolynomial.one 102
  first :: FibonacciCertificate.withCheckpoints step 10 1 first
    ([654499613754312894372959760333781380147312600051677199619470445353419525030697674699272436487329007655437830774044377442428697831170222590552414125515772947050957521820223059845328462676306508614305703347825257501477369070367316951152334044953085851306233942655805474671197, 2365127072448520965517396115043715594109608947823208888072949824228446970790046462732071326693942484404212819290677089818859479911370910397295189130269241698015665403938337110102908413198476038352372727917843556366894599701513258881605890317219379453364232447119528215469182, 1796842416142863238992386766106929279303299984562713346297537218170874453681142576761037846801898830310144591056226673488078719288695267070406387769959872809914494047042888978242750445913008568383726802418601029347092461267869172566129100074946052461725867847255498817568981, 1888476654510203490043455335423656583431389884223329871090510555564548194001719894374577296019966516791116046533645116279909017149911576096376995867847949362396454135466673182946069795626308575876349068162094105807209525667009580232149406929075625559623426070418933130842110, 1431846122137838631823983392715442327753569027459594341306241029572188532499703770646872577414892927883085870829840603177449650095917491810003119610464762146102844593727762476856400358159429439202254242574906412301366821669222963479721446662381028849782279375669227964568393, 1508875329535832365890165719019217720398213229887790678550179794262780219922188135316939334545527032954204901422046899917497575507495747044627327954431409327994133635496869981750803962430161220347781183411092715086122214303426867267730218421096978446812695449531537357149289, 1649680811951305795374498030366104718028849920095064698116638130358295606561471380042543492445984513006222962960394045373416942205233108641201373110651240565315073676841749669604150788887987885174314124365219136352943351811639161240921332225408040162977157836015201631003887, 60770572051605203548087979992462576045359145915294805886131937469454190831240899952247595095538584733780919883443957388211496785207058885697263264042496529385450897195792786555195150324020232704738250325474489347355471097373723095313850070997267431397240588657699520433125, 1965392054860322089840899862585893405365991469911664576114346636614526971998640309243769439483175467941995517257517974335251414322521793143453912940358344642974428848022633489844619577561095245778487066803089202064860925339495517462783676776505286016212352234582330713993584, 300761326161543708026220804736282357627503523674409662714282035874931309717125954078357192717848280738491686302402014597043215142819881419972971715236211483819273073333630249721236347546563832458073584848786491167098107780948083555496822876763772538521107164779538924422196].map (PackedConvolution.unpack 479 102))

def trace100 : List (List ℕ) :=
  let packed := columns100.map (PackedConvolution.pack 479 23402983)
  FibonacciCertificate.withCheckpoints (fun v => FibonacciCertificate.linear 479 102 v packed)
    10 0 (FibonacciCertificate.xVec 102) ([1426251192942460451222532110477460197340007139302143035831261618171176696688352113909123193988948729452789467524137686008617990054431502463273059229798505438811027304390480009896716025452736263707349784984449108340131739036073662797148310031811736098082702043227343434641737, 2083024841438117150280113581587210012414710265798415617324380431921960057866539045541565493083318999024441527683713550927121400308859374081999144398557635497526253171414216161825565006632167885920398984536118915443345744676354898897607179094832711209950234755083672209717780, 726878248451315754678850092205907458550993964851091883085595411934264993650403410278037984430684896755150323205011621884669211239905131804565813467065105486785951765175620087581494584706420845649376530138854836622873468424961783551795759929977822375655454552472310416057244, 857384919272017382447429969960201902983002435603026548991826227147287304116563973935398816492491597168555755169970522028464902652768901513822656867421333127824410799805225582971982527997103725152186770921826897372356255037599026996404092115395337567771831485123983645870176, 2197088703621522548571881503018521138165550582221738184302897477814641913955566845471749761594502934544154155720542018882420736434731086326831925266365357110558057946056977213027811142389202813453389677961531893091139266772124916884686513404366448942412745679348525607991743, 462607950936399388664992084297255354977679791997076417967035513966885750225035797254823814654942883814592213842221493166466948210079422244200660174885414951408149597321474010946807150023064906229413054140301505828320040610289228375297592590587623778374043133352558663917832, 48777463613032684372942730934962042397817289569977990956555352861448979663487587524692462570139388679885317654309536294671974584630023084684228247486723818034405881518524389726197464645448684104149531772326314565312583030361080944160477042539562551655642560894795318401470, 2003415804688271060037804476396142856598187221766975683541205312088949165910578382305760689422253564796071547280487393643314255954581572134671851185097616948138878002964769392201804202034974963356419089837225755258442564227420015844284170492991540375391198314699762700976728, 757046864750320760006195007213843081424118772601930660532446544823007166079947447166900441182744349876081364666544676043603221892780518244723698781941324886660905524235154193350117086459219238602478831010718012888313025049621142776545209697749763091956974956115564780242491, 479].map (PackedConvolution.unpack 479 102))

set_option maxRecDepth 8192 in
theorem row100 : Irreducible (OMA.S_oeis_a220947.f 479 100) := by
  let : Fact (Nat.Prime 479) := ⟨by decide +kernel⟩
  exact FibonacciCertificate.matrixCheck_sound 479 100 (by decide)
    [true, true, true, true, true, false, true, true, true] columns100 trace100 [(1, PackedConvolution.unpack 479 102 9156546418937079805677576321996273766019762877652732688922505129203502886241286275484350468880768844454319660927651887614075442668640065287883439225035725940654655528119868065400730229438495236007641117652207956242774319979405671906112622985437320795692107427779494168), (2, PackedConvolution.unpack 479 102 2740018232899570489282708334001373089258745110684480282682926150020234057709098070294887916481946706279520754898713315071811624944259213428725095853770799692081884024251169062029558993786378236805628293156220029005600917451584424568952816347777342004643543771755368602), (4, PackedConvolution.unpack 479 102 10600779174358186473476082634341872110500492774333462664458114696694639533133072387568567757226958160626705666041004837068110552942108244825925929509066436025953662093672767065753439288930538845487630612029851519981030212218765575031002005957933841606962165208472270015), (5, PackedConvolution.unpack 479 102 7300158689786175855425189412661323779653838959397518727578431680047523595536409611969266799478386869970113881915844543131628227728222218935402409221550113605101037676018298263602867555777988911048536101087654567583657324145876144459973053597675513577464456112285270667), (10, PackedConvolution.unpack 479 102 1114108432743296215973815032996429493167339617112403849515055184796185997450487526739131174068802027582255303297243760414428805925283815254021722073471846139841125623469514913337871279087284104191454153124191909264478863101938297758676929392983747626411931742259465043), (20, PackedConvolution.unpack 479 102 9740826666314556576231678524097437272745267025971095181194833747180606332627544612751423941116107193712992716876584318976624497588020396890004462289105738471752858464690120212615250007634975510693571710859093635943233730338018316080618201599188895583050312925911346868), (25, PackedConvolution.unpack 479 102 14808708600211888006385460896978549150584160532448770020063047474048811055259282214665932522610204443523676073582548559719140114662114559436137286716759277649911881382700054309609494258983571417644616353282933874535322569791390235993304903405284399749509386213526500), (50, PackedConvolution.unpack 479 102 440859269294841342963066565002337381394557533497859236996929372318210743345284152440234295616967366091123990294304024896738191175801581388864888916992949052328742477443220900997629367940418757960755234389354300670583683809787135821191785702168856678998872552362583329)] (by decide +kernel)

end FibonacciCases

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a220947_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row1⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, FibonacciCases.row2⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row3⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, FibonacciCases.row4⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, FibonacciCases.row5⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row6⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row7⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, FibonacciCases.row8⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row9⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, FibonacciCases.row10⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row11⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, FibonacciCases.row12⟩
  · exact ⟨181, by decide +kernel, by decide +kernel, FibonacciCases.row13⟩
  · exact ⟨31, by decide +kernel, by decide +kernel, FibonacciCases.row14⟩
  · exact ⟨73, by decide +kernel, by decide +kernel, FibonacciCases.row15⟩
  · exact ⟨89, by decide +kernel, by decide +kernel, FibonacciCases.row16⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row17⟩
  · exact ⟨7, by decide +kernel, by decide +kernel, FibonacciCases.row18⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, FibonacciCases.row19⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, FibonacciCases.row20⟩
  · exact ⟨29, by decide +kernel, by decide +kernel, FibonacciCases.row21⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row22⟩
  · exact ⟨193, by decide +kernel, by decide +kernel, FibonacciCases.row23⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, FibonacciCases.row24⟩
  · exact ⟨89, by decide +kernel, by decide +kernel, FibonacciCases.row25⟩
  · exact ⟨61, by decide +kernel, by decide +kernel, FibonacciCases.row26⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row27⟩
  · exact ⟨43, by decide +kernel, by decide +kernel, FibonacciCases.row28⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, FibonacciCases.row29⟩
  · exact ⟨31, by decide +kernel, by decide +kernel, FibonacciCases.row30⟩
  · exact ⟨13, by decide +kernel, by decide +kernel, FibonacciCases.row31⟩
  · exact ⟨191, by decide +kernel, by decide +kernel, FibonacciCases.row32⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row33⟩
  · exact ⟨61, by decide +kernel, by decide +kernel, FibonacciCases.row34⟩
  · exact ⟨103, by decide +kernel, by decide +kernel, FibonacciCases.row35⟩
  · exact ⟨97, by decide +kernel, by decide +kernel, FibonacciCases.row36⟩
  · exact ⟨103, by decide +kernel, by decide +kernel, FibonacciCases.row37⟩
  · exact ⟨47, by decide +kernel, by decide +kernel, FibonacciCases.row38⟩
  · exact ⟨383, by decide +kernel, by decide +kernel, FibonacciCases.row39⟩
  · exact ⟨367, by decide +kernel, by decide +kernel, FibonacciCases.row40⟩
  · exact ⟨89, by decide +kernel, by decide +kernel, FibonacciCases.row41⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, FibonacciCases.row42⟩
  · exact ⟨191, by decide +kernel, by decide +kernel, FibonacciCases.row43⟩
  · exact ⟨1627, by decide +kernel, by decide +kernel, FibonacciCases.row44⟩
  · exact ⟨193, by decide +kernel, by decide +kernel, FibonacciCases.row45⟩
  · exact ⟨163, by decide +kernel, by decide +kernel, FibonacciCases.row46⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row47⟩
  · exact ⟨337, by decide +kernel, by decide +kernel, FibonacciCases.row48⟩
  · exact ⟨349, by decide +kernel, by decide +kernel, FibonacciCases.row49⟩
  · exact ⟨23, by decide +kernel, by decide +kernel, FibonacciCases.row50⟩
  · exact ⟨149, by decide +kernel, by decide +kernel, FibonacciCases.row51⟩
  · exact ⟨193, by decide +kernel, by decide +kernel, FibonacciCases.row52⟩
  · exact ⟨199, by decide +kernel, by decide +kernel, FibonacciCases.row53⟩
  · exact ⟨233, by decide +kernel, by decide +kernel, FibonacciCases.row54⟩
  · exact ⟨173, by decide +kernel, by decide +kernel, FibonacciCases.row55⟩
  · exact ⟨617, by decide +kernel, by decide +kernel, FibonacciCases.row56⟩
  · exact ⟨593, by decide +kernel, by decide +kernel, FibonacciCases.row57⟩
  · exact ⟨59, by decide +kernel, by decide +kernel, FibonacciCases.row58⟩
  · exact ⟨113, by decide +kernel, by decide +kernel, FibonacciCases.row59⟩
  · exact ⟨151, by decide +kernel, by decide +kernel, FibonacciCases.row60⟩
  · exact ⟨197, by decide +kernel, by decide +kernel, FibonacciCases.row61⟩
  · exact ⟨29, by decide +kernel, by decide +kernel, FibonacciCases.row62⟩
  · exact ⟨131, by decide +kernel, by decide +kernel, FibonacciCases.row63⟩
  · exact ⟨569, by decide +kernel, by decide +kernel, FibonacciCases.row64⟩
  · exact ⟨863, by decide +kernel, by decide +kernel, FibonacciCases.row65⟩
  · exact ⟨61, by decide +kernel, by decide +kernel, FibonacciCases.row66⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, FibonacciCases.row67⟩
  · exact ⟨269, by decide +kernel, by decide +kernel, FibonacciCases.row68⟩
  · exact ⟨659, by decide +kernel, by decide +kernel, FibonacciCases.row69⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, FibonacciCases.row70⟩
  · exact ⟨53, by decide +kernel, by decide +kernel, FibonacciCases.row71⟩
  · exact ⟨241, by decide +kernel, by decide +kernel, FibonacciCases.row72⟩
  · exact ⟨463, by decide +kernel, by decide +kernel, FibonacciCases.row73⟩
  · exact ⟨1213, by decide +kernel, by decide +kernel, FibonacciCases.row74⟩
  · exact ⟨1129, by decide +kernel, by decide +kernel, FibonacciCases.row75⟩
  · exact ⟨181, by decide +kernel, by decide +kernel, FibonacciCases.row76⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, FibonacciCases.row77⟩
  · exact ⟨79, by decide +kernel, by decide +kernel, FibonacciCases.row78⟩
  · exact ⟨241, by decide +kernel, by decide +kernel, FibonacciCases.row79⟩
  · exact ⟨1303, by decide +kernel, by decide +kernel, FibonacciCases.row80⟩
  · exact ⟨157, by decide +kernel, by decide +kernel, FibonacciCases.row81⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, FibonacciCases.row82⟩
  · exact ⟨1559, by decide +kernel, by decide +kernel, FibonacciCases.row83⟩
  · exact ⟨569, by decide +kernel, by decide +kernel, FibonacciCases.row84⟩
  · exact ⟨241, by decide +kernel, by decide +kernel, FibonacciCases.row85⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, FibonacciCases.row86⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, FibonacciCases.row87⟩
  · exact ⟨179, by decide +kernel, by decide +kernel, FibonacciCases.row88⟩
  · exact ⟨277, by decide +kernel, by decide +kernel, FibonacciCases.row89⟩
  · exact ⟨2339, by decide +kernel, by decide +kernel, FibonacciCases.row90⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, FibonacciCases.row91⟩
  · exact ⟨809, by decide +kernel, by decide +kernel, FibonacciCases.row92⟩
  · exact ⟨719, by decide +kernel, by decide +kernel, FibonacciCases.row93⟩
  · exact ⟨607, by decide +kernel, by decide +kernel, FibonacciCases.row94⟩
  · exact ⟨1123, by decide +kernel, by decide +kernel, FibonacciCases.row95⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, FibonacciCases.row96⟩
  · exact ⟨109, by decide +kernel, by decide +kernel, FibonacciCases.row97⟩
  · exact ⟨239, by decide +kernel, by decide +kernel, FibonacciCases.row98⟩
  · exact ⟨419, by decide +kernel, by decide +kernel, FibonacciCases.row99⟩
  · exact ⟨479, by decide +kernel, by decide +kernel, FibonacciCases.row100⟩
