import OMAReductions.R_oeis_a220949_R1

-- Credit: @magnusbjorklof. Prime witnesses from OEIS A220949.
-- Uses the verified Frobenius certificate from A220947.R1.H1 with synthetic division for this family.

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
namespace OddPolynomialCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220949

noncomputable def f (p : ℕ) : ℕ → (ZMod p)[X]
  | 0 => 1
  | n+1 => f p n * X + C (2*((n:ZMod p)+1)+1)

theorem P_succ (n : ℕ) : P (n+1) = P n * X + C (2*((n:ℤ)+1)+1) := by
  unfold P
  rw [Finset.sum_range_succ, Finset.sum_mul]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.cast_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : n+1-j = n-j+1 := by have := Finset.mem_range.mp hj; omega
  rw [h,pow_succ,mul_assoc]

theorem f_map (p n : ℕ) : (P n).map (Int.castRingHom (ZMod p)) = f p n := by
  induction n with
  | zero => simp [P,f]
  | succ n ih => simp [P_succ,f,ih,map_ofNat]

theorem odd_sparse (p n : ℕ) :
    f p n * (X-1)^2 = X^(n+2) + X^(n+1) -
      C (2*(n:ZMod p)+3)*X + C (2*(n:ZMod p)+1) := by
  induction n with
  | zero => simp [f,map_ofNat]; ring
  | succ n ih =>
    rw [f,add_mul,show f p n * X * (X-1)^2 = (f p n * (X-1)^2)*X by ring,ih]
    simp only [Nat.cast_succ,map_add,map_mul,map_ofNat,map_one]
    rw [show n+1+2 = (n+2)+1 by omega,pow_succ _ (n+2),
      show n+1+1 = (n+1)+1 by omega,pow_succ _ (n+1)]
    ring

theorem sparse_relation (p n : ℕ) :
    AdjoinRoot.mk (f p n) (X^(n+1)*(X+1)) =
      AdjoinRoot.mk (f p n) (C (-(2*(n:ZMod p)+1))+X*C (2*(n:ZMod p)+3)) := by
  have h := congrArg (AdjoinRoot.mk (f p n)) (odd_sparse p n)
  simp only [map_mul,AdjoinRoot.mk_self,zero_mul,map_sub,map_add,pow_succ X (n+1),map_one,map_neg] at *
  linear_combination -h

theorem monic_degree (p n : ℕ) [Fact p.Prime] :
    (f p n).Monic ∧ (f p n).natDegree = n := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [f]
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
  | n+1 => negCoeff p (2*(n+1)+1) :: relation p n

theorem relation_length (p n : ℕ) : (relation p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [relation,ih]

theorem odd_relation (p n : ℕ) [Fact p.Prime] :
    f p n + poly p (relation p n) = X^n := by
  induction n with
  | zero => simp [f,relation,poly]
  | succ n ih =>
    rw [f,relation,poly,cast_negCoeff (Fact.out : p.Prime).pos,pow_succ,← ih]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,map_neg]
    ring

theorem relation_sound (p n : ℕ) [Fact p.Prime] :
    AdjoinRoot.mk (f p n) (X^(relation p n).length) =
      AdjoinRoot.mk (f p n) (poly p (relation p n)) := by
  rw [relation_length,← odd_relation,map_add,AdjoinRoot.mk_self,zero_add]

def xVec (n : ℕ) := 0 :: 1 :: List.replicate (n-2) 0

def minusX (p n : ℕ) := 0 :: negCoeff p 1 :: List.replicate (n-2) 0

theorem xVec_length (n : ℕ) (hn : 2 ≤ n) : (xVec n).length = n := by simp [xVec]; omega

theorem minusX_length (p n : ℕ) (hn : 2 ≤ n) : (minusX p n).length = n := by simp [minusX]; omega

theorem poly_xVec (p n : ℕ) : poly p (xVec n) = X := by simp [xVec,poly,poly_zeros]

theorem poly_minusX (p n : ℕ) [Fact p.Prime] : poly p (minusX p n) = -X := by
  simp [minusX,poly,poly_zeros,cast_negCoeff (Fact.out : p.Prime).pos]


end OddPolynomialCertificate

namespace OddPolynomialCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220949 PackedConvolution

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


end OddPolynomialCertificate
namespace OddPolynomialCertificate
open Polynomial DensePolynomial PackedConvolution

/-- Synthetic division of the coefficient vector by X+1, in ascending degree order. -/
def synthetic (p a : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], a%p)
  | b::bs =>
    let qr := synthetic p b bs
    (qr.2 :: qr.1, (a+negCoeff p qr.2)%p)

theorem synthetic_sound (p : ℕ) (hp : 0 < p) (a : ℕ) (bs : List ℕ) :
    (synthetic p a bs).1.length = bs.length ∧
    poly p (a::bs) = (X+1)*poly p (synthetic p a bs).1 + C ((synthetic p a bs).2 : ZMod p) := by
  induction bs generalizing a with
  | nil => simp [synthetic,poly]
  | cons b bs ih =>
    obtain ⟨hl,hh⟩ := ih b
    constructor
    · simp [synthetic,hl]
    · change C (a : ZMod p)+X*poly p (b::bs) = (X+1)*
        (C ((synthetic p b bs).2 : ZMod p)+X*poly p (synthetic p b bs).1) +
        C (((a+negCoeff p (synthetic p b bs).2)%p : ℕ) : ZMod p)
      rw [hh,ZMod.natCast_mod,Nat.cast_add,cast_negCoeff hp,map_add,map_neg]
      ring

def reducedMul (p m u v : ℕ) (a b : List ℕ) : List ℕ :=
  let ab := convolution p a b
  let qr := synthetic p (ab.getD m 0) (ab.drop (m+1))
  add p ((ab.take m)++[qr.2]) (add p (scale p v qr.1) (0::scale p u qr.1))

theorem reducedMul_sound {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (m u v : ℕ)
    (a b : List ℕ) (ha : a.length=m+1) (hb : b.length=m+1)
    (hs : AdjoinRoot.mk f (X^m*(X+1)) = AdjoinRoot.mk f (C (v : ZMod p)+X*C (u : ZMod p))) :
    (reducedMul p m u v a b).length = m+1 ∧
    AdjoinRoot.mk f (poly p (reducedMul p m u v a b)) = AdjoinRoot.mk f (poly p a * poly p b) := by
  let ab := convolution p a b
  let z := ab.getD m 0
  let hi := ab.drop (m+1)
  let qr := synthetic p z hi
  have lab : ab.length=m+1+(m+1)-1 := by simp [ab,convolution,unpack_length,ha,hb]
  have low : (ab.take m).length=m := by rw [List.length_take,lab]; omega
  have high : hi.length=m := by simp [hi,lab]
  obtain ⟨lq,eq⟩ := synthetic_sound p (Fact.out : p.Prime).pos z hi
  change qr.1.length = hi.length at lq
  rw [high] at lq
  have cut : ab.drop m = z::hi := by
    have hm : m<ab.length := by omega
    change ab.drop m = ab.getD m 0 :: ab.drop (m+1)
    rw [List.getD_eq_getElem _ 0 hm]
    exact List.drop_eq_getElem_cons hm
  have e := poly_append p (ab.take m) (ab.drop m)
  rw [List.take_append_drop,low,cut,eq] at e
  constructor
  · change (add p ((ab.take m)++[qr.2]) (add p (scale p v qr.1) (0::scale p u qr.1))).length=m+1
    simp [add_length,scale,low,lq]
  · change AdjoinRoot.mk f (poly p (add p ((ab.take m)++[qr.2])
      (add p (scale p v qr.1) (0::scale p u qr.1)))) = _
    rw [←poly_convolution p (Fact.out : p.Prime).pos]
    change _ = AdjoinRoot.mk f (poly p ab)
    rw [e,poly_add,poly_add,poly_append,low]
    simp only [poly_scale,poly]
    simp only [Nat.cast_zero,map_zero,mul_zero,add_zero,zero_add]
    change AdjoinRoot.mk f _ = AdjoinRoot.mk f (poly p (ab.take m) +
      X^m*((X+1)*poly p qr.1+C (qr.2 : ZMod p)))
    simp only [map_add,map_mul,map_one] at hs ⊢
    linear_combination -(AdjoinRoot.mk f (poly p qr.1))*hs

end OddPolynomialCertificate

namespace OddPolynomialCertificate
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


end OddPolynomialCertificate

namespace OddPolynomialCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220949

def smulVec (p n : ℕ) := reducedMul p (n+1) (2*n+3) (negCoeff p (2*n+1))

theorem smulVec_sound (p n : ℕ) [Fact p.Prime] (a b : List ℕ)
    (ha : a.length = n+2) (hb : b.length = n+2) :
    (smulVec p n a b).length = n+2 ∧
      AdjoinRoot.mk (f p n) (poly p (smulVec p n a b)) =
      AdjoinRoot.mk (f p n) (poly p a * poly p b) := by
  apply reducedMul_sound _ _ _ _ _ _ ha hb
  simp only [cast_negCoeff (Fact.out : p.Prime).pos,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact sparse_relation p n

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

end OddPolynomialCertificate
namespace OddPolynomialCertificate
open Polynomial DensePolynomial PackedConvolution OMA.S_oeis_a220949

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

end OddPolynomialCertificate
namespace OddPolynomialCertificate
open Polynomial DensePolynomial PackedConvolution OMA.S_oeis_a220949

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

end OddPolynomialCertificate
namespace OddPolynomialCertificate
open Polynomial DensePolynomial OMA.S_oeis_a220949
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
  obtain ⟨hm,hdeg⟩ := monic_degree p n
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

end OddPolynomialCertificate
namespace OddPolynomialCertificate
/-- Rebuild the intermediate vectors between two supplied checkpoints. -/
def advances (step : List ℕ → List ℕ) (prev : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | k+1 => let next := step prev; next :: advances step next k

def withCheckpoints (step : List ℕ → List ℕ) (gap tail : ℕ) (prev : List ℕ) :
    List (List ℕ) → List (List ℕ)
  | [] => advances step prev tail
  | checkpoint::rest => advances step prev (gap-1) ++ checkpoint :: withCheckpoints step gap tail checkpoint rest
end OddPolynomialCertificate
namespace OddPolynomialCases

theorem row1 : Irreducible (OddPolynomialCertificate.f 2 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hm,hd⟩ := OddPolynomialCertificate.monic_degree 2 1
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd] <;> rfl

def columns2 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 2 v (OddPolynomialCertificate.makeBase 2 2 [false, true])
  let first := DensePolynomial.one 4
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([].map (PackedConvolution.unpack 2 4))

def trace2 : List (List ℕ) :=
  let packed := columns2.map (PackedConvolution.pack 2 17)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 4 v packed)
    10 2 (OddPolynomialCertificate.xVec 4) ([].map (PackedConvolution.unpack 2 4))

set_option maxRecDepth 8192 in
theorem row2 : Irreducible (OddPolynomialCertificate.f 2 2) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 2 (by decide)
    [false, true] columns2 trace2 [(1, PackedConvolution.unpack 2 4 1)] (by decide +kernel)

def columns3 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 3 v (OddPolynomialCertificate.makeBase 3 3 [true, true])
  let first := DensePolynomial.one 5
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([].map (PackedConvolution.unpack 3 5))

def trace3 : List (List ℕ) :=
  let packed := columns3.map (PackedConvolution.pack 3 46)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 5 v packed)
    10 3 (OddPolynomialCertificate.xVec 5) ([].map (PackedConvolution.unpack 3 5))

set_option maxRecDepth 8192 in
theorem row3 : Irreducible (OddPolynomialCertificate.f 3 3) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 3 (by decide)
    [true, true] columns3 trace3 [(1, PackedConvolution.unpack 3 5 2)] (by decide +kernel)

def columns4 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 4 v (OddPolynomialCertificate.makeBase 2 4 [false, true])
  let first := DensePolynomial.one 6
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([].map (PackedConvolution.unpack 2 6))

def trace4 : List (List ℕ) :=
  let packed := columns4.map (PackedConvolution.pack 2 25)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 6 v packed)
    10 4 (OddPolynomialCertificate.xVec 6) ([].map (PackedConvolution.unpack 2 6))

set_option maxRecDepth 8192 in
theorem row4 : Irreducible (OddPolynomialCertificate.f 2 4) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 4 (by decide)
    [false, true] columns4 trace4 [(1, PackedConvolution.unpack 2 6 5), (2, PackedConvolution.unpack 2 6 12)] (by decide +kernel)

def columns5 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 5 5 v (OddPolynomialCertificate.makeBase 5 5 [true, false, true])
  let first := DensePolynomial.one 7
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([].map (PackedConvolution.unpack 5 7))

def trace5 : List (List ℕ) :=
  let packed := columns5.map (PackedConvolution.pack 5 176)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 5 7 v packed)
    10 5 (OddPolynomialCertificate.xVec 7) ([].map (PackedConvolution.unpack 5 7))

set_option maxRecDepth 8192 in
theorem row5 : Irreducible (OddPolynomialCertificate.f 5 5) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 5 5 (by decide)
    [true, false, true] columns5 trace5 [(1, PackedConvolution.unpack 5 7 2784)] (by decide +kernel)

def columns6 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 6 v (OddPolynomialCertificate.makeBase 3 6 [true, true])
  let first := DensePolynomial.one 8
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([].map (PackedConvolution.unpack 3 8))

def trace6 : List (List ℕ) :=
  let packed := columns6.map (PackedConvolution.pack 3 73)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 8 v packed)
    10 6 (OddPolynomialCertificate.xVec 8) ([].map (PackedConvolution.unpack 3 8))

set_option maxRecDepth 8192 in
theorem row6 : Irreducible (OddPolynomialCertificate.f 3 6) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 6 (by decide)
    [true, true] columns6 trace6 [(1, PackedConvolution.unpack 3 8 56), (2, PackedConvolution.unpack 3 8 644), (3, PackedConvolution.unpack 3 8 588)] (by decide +kernel)

def columns7 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 71 7 v (OddPolynomialCertificate.makeBase 71 7 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 9
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([].map (PackedConvolution.unpack 71 9))

def trace7 : List (List ℕ) :=
  let packed := columns7.map (PackedConvolution.pack 71 45370)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 71 9 v packed)
    10 7 (OddPolynomialCertificate.xVec 9) ([].map (PackedConvolution.unpack 71 9))

set_option maxRecDepth 8192 in
theorem row7 : Irreducible (OddPolynomialCertificate.f 71 7) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 71 7 (by decide)
    [true, true, true, false, false, false, true] columns7 trace7 [(1, PackedConvolution.unpack 71 9 8689743153169)] (by decide +kernel)

def columns8 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 23 8 v (OddPolynomialCertificate.makeBase 23 8 [true, true, true, false, true])
  let first := DensePolynomial.one 10
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([].map (PackedConvolution.unpack 23 10))

def trace8 : List (List ℕ) :=
  let packed := columns8.map (PackedConvolution.pack 23 5291)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 23 10 v packed)
    10 8 (OddPolynomialCertificate.xVec 10) ([].map (PackedConvolution.unpack 23 10))

set_option maxRecDepth 8192 in
theorem row8 : Irreducible (OddPolynomialCertificate.f 23 8) := by
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 23 8 (by decide)
    [true, true, true, false, true] columns8 trace8 [(1, PackedConvolution.unpack 23 10 26001818279), (2, PackedConvolution.unpack 23 10 18714315115), (4, PackedConvolution.unpack 23 10 13388614344)] (by decide +kernel)

def columns9 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 11 9 v (OddPolynomialCertificate.makeBase 11 9 [true, true, false, true])
  let first := DensePolynomial.one 11
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([36485272945].map (PackedConvolution.unpack 11 11))

def trace9 : List (List ℕ) :=
  let packed := columns9.map (PackedConvolution.pack 11 1332)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 11 11 v packed)
    10 9 (OddPolynomialCertificate.xVec 11) ([].map (PackedConvolution.unpack 11 11))

set_option maxRecDepth 8192 in
theorem row9 : Irreducible (OddPolynomialCertificate.f 11 9) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 11 9 (by decide)
    [true, true, false, true] columns9 trace9 [(1, PackedConvolution.unpack 11 11 853560812), (3, PackedConvolution.unpack 11 11 448644019)] (by decide +kernel)

def columns10 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 10 v (OddPolynomialCertificate.makeBase 2 10 [false, true])
  let first := DensePolynomial.one 12
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([2561].map (PackedConvolution.unpack 2 12))

def trace10 : List (List ℕ) :=
  let packed := columns10.map (PackedConvolution.pack 2 49)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 12 v packed)
    10 0 (OddPolynomialCertificate.xVec 12) ([2051].map (PackedConvolution.unpack 2 12))

set_option maxRecDepth 8192 in
theorem row10 : Irreducible (OddPolynomialCertificate.f 2 10) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 10 (by decide)
    [false, true] columns10 trace10 [(1, PackedConvolution.unpack 2 12 341), (2, PackedConvolution.unpack 2 12 796), (5, PackedConvolution.unpack 2 12 409)] (by decide +kernel)

def columns11 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 5 11 v (OddPolynomialCertificate.makeBase 5 11 [true, false, true])
  let first := DensePolynomial.one 13
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([969162399].map (PackedConvolution.unpack 5 13))

def trace11 : List (List ℕ) :=
  let packed := columns11.map (PackedConvolution.pack 5 326)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 5 13 v packed)
    10 1 (OddPolynomialCertificate.xVec 13) ([825883591].map (PackedConvolution.unpack 5 13))

set_option maxRecDepth 8192 in
theorem row11 : Irreducible (OddPolynomialCertificate.f 5 11) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 5 11 (by decide)
    [true, false, true] columns11 trace11 [(1, PackedConvolution.unpack 5 13 20236668)] (by decide +kernel)

def columns12 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 12 v (OddPolynomialCertificate.makeBase 2 12 [false, true])
  let first := DensePolynomial.one 14
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([8321].map (PackedConvolution.unpack 2 14))

def trace12 : List (List ℕ) :=
  let packed := columns12.map (PackedConvolution.pack 2 57)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 14 v packed)
    10 2 (OddPolynomialCertificate.xVec 14) ([1024].map (PackedConvolution.unpack 2 14))

set_option maxRecDepth 8192 in
theorem row12 : Irreducible (OddPolynomialCertificate.f 2 12) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 12 (by decide)
    [false, true] columns12 trace12 [(1, PackedConvolution.unpack 2 14 1365), (2, PackedConvolution.unpack 2 14 455), (3, PackedConvolution.unpack 2 14 4032), (4, PackedConvolution.unpack 2 14 819), (6, PackedConvolution.unpack 2 14 3276)] (by decide +kernel)

def columns13 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 13 13 v (OddPolynomialCertificate.makeBase 13 13 [true, false, true, true])
  let first := DensePolynomial.one 15
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([3745913157955650].map (PackedConvolution.unpack 13 15))

def trace13 : List (List ℕ) :=
  let packed := columns13.map (PackedConvolution.pack 13 2536)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 13 15 v packed)
    10 3 (OddPolynomialCertificate.xVec 15) ([29407773129294475].map (PackedConvolution.unpack 13 15))

set_option maxRecDepth 8192 in
theorem row13 : Irreducible (OddPolynomialCertificate.f 13 13) := by
  let : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 13 13 (by decide)
    [true, false, true, true] columns13 trace13 [(1, PackedConvolution.unpack 13 15 207657116700084)] (by decide +kernel)

def columns14 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 23 14 v (OddPolynomialCertificate.makeBase 23 14 [true, true, true, false, true])
  let first := DensePolynomial.one 16
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([4988664567431199528114].map (PackedConvolution.unpack 23 16))

def trace14 : List (List ℕ) :=
  let packed := columns14.map (PackedConvolution.pack 23 8465)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 23 16 v packed)
    10 4 (OddPolynomialCertificate.xVec 16) ([3723317457897674932907].map (PackedConvolution.unpack 23 16))

set_option maxRecDepth 8192 in
theorem row14 : Irreducible (OddPolynomialCertificate.f 23 14) := by
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 23 14 (by decide)
    [true, true, true, false, true] columns14 trace14 [(1, PackedConvolution.unpack 23 16 2830356813916377394), (2, PackedConvolution.unpack 23 16 2339957962184443784), (7, PackedConvolution.unpack 23 16 5328659056903702946)] (by decide +kernel)

def columns15 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 47 15 v (OddPolynomialCertificate.makeBase 47 15 [true, true, true, true, false, true])
  let first := DensePolynomial.one 17
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([4258433527490150090810492255].map (PackedConvolution.unpack 47 17))

def trace15 : List (List ℕ) :=
  let packed := columns15.map (PackedConvolution.pack 47 37554)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 47 17 v packed)
    10 5 (OddPolynomialCertificate.xVec 17) ([325195506674749832374003845].map (PackedConvolution.unpack 47 17))

set_option maxRecDepth 8192 in
theorem row15 : Irreducible (OddPolynomialCertificate.f 47 15) := by
  let : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 47 15 (by decide)
    [true, true, true, true, false, true] columns15 trace15 [(1, PackedConvolution.unpack 47 17 2737807996021341692914777), (3, PackedConvolution.unpack 47 17 4257110380640983497103044), (5, PackedConvolution.unpack 47 17 4016794511278085368394903)] (by decide +kernel)

def columns16 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 47 16 v (OddPolynomialCertificate.makeBase 47 16 [true, true, true, true, false, true])
  let first := DensePolynomial.one 18
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([607357753532698831528050918732].map (PackedConvolution.unpack 47 18))

def trace16 : List (List ℕ) :=
  let packed := columns16.map (PackedConvolution.pack 47 39763)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 47 18 v packed)
    10 6 (OddPolynomialCertificate.xVec 18) ([596771584641190173395930199597].map (PackedConvolution.unpack 47 18))

set_option maxRecDepth 8192 in
theorem row16 : Irreducible (OddPolynomialCertificate.f 47 16) := by
  let : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 47 16 (by decide)
    [true, true, true, true, false, true] columns16 trace16 [(1, PackedConvolution.unpack 47 18 495123066589201545546282141), (2, PackedConvolution.unpack 47 18 319914927847164483309201818), (4, PackedConvolution.unpack 47 18 169182073122706480478278936), (8, PackedConvolution.unpack 47 18 245366817223097963483299633)] (by decide +kernel)

def columns17 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 269 17 v (OddPolynomialCertificate.makeBase 269 17 [true, false, true, true, false, false, false, false, true])
  let first := DensePolynomial.one 19
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([5926929263347397893505842829164613422942001390].map (PackedConvolution.unpack 269 19))

def trace17 : List (List ℕ) :=
  let packed := columns17.map (PackedConvolution.pack 269 1374860)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 269 19 v packed)
    10 7 (OddPolynomialCertificate.xVec 19) ([12122647085191296821204809981257015175639116304].map (PackedConvolution.unpack 269 19))

set_option maxRecDepth 8192 in
theorem row17 : Irreducible (OddPolynomialCertificate.f 269 17) := by
  let : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 269 17 (by decide)
    [true, false, true, true, false, false, false, false, true] columns17 trace17 [(1, PackedConvolution.unpack 269 19 64002113759402204931025672930637314184523)] (by decide +kernel)

def columns18 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 18 v (OddPolynomialCertificate.makeBase 2 18 [false, true])
  let first := DensePolynomial.one 20
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([524291].map (PackedConvolution.unpack 2 20))

def trace18 : List (List ℕ) :=
  let packed := columns18.map (PackedConvolution.pack 2 81)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 20 v packed)
    10 8 (OddPolynomialCertificate.xVec 20) ([655361].map (PackedConvolution.unpack 2 20))

set_option maxRecDepth 8192 in
theorem row18 : Irreducible (OddPolynomialCertificate.f 2 18) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 18 (by decide)
    [false, true] columns18 trace18 [(1, PackedConvolution.unpack 2 20 87381), (2, PackedConvolution.unpack 2 20 29127), (3, PackedConvolution.unpack 2 20 50803), (6, PackedConvolution.unpack 2 20 173418), (9, PackedConvolution.unpack 2 20 104857)] (by decide +kernel)

def columns19 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 7 19 v (OddPolynomialCertificate.makeBase 7 19 [true, true, true])
  let first := DensePolynomial.one 21
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([213407587843407682, 465048873548491763].map (PackedConvolution.unpack 7 21))

def trace19 : List (List ℕ) :=
  let packed := columns19.map (PackedConvolution.pack 7 1030)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 7 21 v packed)
    10 9 (OddPolynomialCertificate.xVec 21) ([395153953156227755].map (PackedConvolution.unpack 7 21))

set_option maxRecDepth 8192 in
theorem row19 : Irreducible (OddPolynomialCertificate.f 7 19) := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 7 19 (by decide)
    [true, true, true] columns19 trace19 [(1, PackedConvolution.unpack 7 21 7945221964952878)] (by decide +kernel)

def columns20 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 19 20 v (OddPolynomialCertificate.makeBase 19 20 [true, true, false, false, true])
  let first := DensePolynomial.one 22
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([9353178725365302076613153298, 1092804765883690202093568773].map (PackedConvolution.unpack 19 22))

def trace20 : List (List ℕ) :=
  let packed := columns20.map (PackedConvolution.pack 19 7943)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 19 22 v packed)
    10 0 (OddPolynomialCertificate.xVec 22) ([3863484958878843871797550668, 10356037687553911482269468100].map (PackedConvolution.unpack 19 22))

set_option maxRecDepth 8192 in
theorem row20 : Irreducible (OddPolynomialCertificate.f 19 20) := by
  let : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 19 20 (by decide)
    [true, true, false, false, true] columns20 trace20 [(1, PackedConvolution.unpack 19 22 34385375384304626990718641), (2, PackedConvolution.unpack 19 22 13527460790709247051612328), (4, PackedConvolution.unpack 19 22 36491004754069964525107393), (5, PackedConvolution.unpack 19 22 16563257132206413696969711), (10, PackedConvolution.unpack 19 22 29149863513641149476373386)] (by decide +kernel)

def columns21 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 53 21 v (OddPolynomialCertificate.makeBase 53 21 [true, false, true, false, true, true])
  let first := DensePolynomial.one 23
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([1938533717407145514565701472783583065481, 3768008918734786892451178952479855371511].map (PackedConvolution.unpack 53 23))

def trace21 : List (List ℕ) :=
  let packed := columns21.map (PackedConvolution.pack 53 64608)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 53 23 v packed)
    10 1 (OddPolynomialCertificate.xVec 23) ([3993873245915053347974730484840767692533, 573161761388361472555225282363127753771].map (PackedConvolution.unpack 53 23))

set_option maxRecDepth 8192 in
theorem row21 : Irreducible (OddPolynomialCertificate.f 53 21) := by
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 53 21 (by decide)
    [true, false, true, false, true, true] columns21 trace21 [(1, PackedConvolution.unpack 53 23 1097192448913144172658743092152022031), (3, PackedConvolution.unpack 53 23 344938876394995796109731800209404077), (7, PackedConvolution.unpack 53 23 84788090087515811803901537784106879)] (by decide +kernel)

def columns22 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 101 22 v (OddPolynomialCertificate.makeBase 101 22 [true, false, true, false, false, true, true])
  let first := DensePolynomial.one 24
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([1140890389983616853912801015571018770795303166413, 1166492163090551047028473474913191991682722748615].map (PackedConvolution.unpack 101 24))

def trace22 : List (List ℕ) :=
  let packed := columns22.map (PackedConvolution.pack 101 244825)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 101 24 v packed)
    10 2 (OddPolynomialCertificate.xVec 24) ([35647879131887697245568441300801961304160744414, 472999679240184340965371993871386171619532193213].map (PackedConvolution.unpack 101 24))

set_option maxRecDepth 8192 in
theorem row22 : Irreducible (OddPolynomialCertificate.f 101 22) := by
  let : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 101 22 (by decide)
    [true, false, true, false, false, true, true] columns22 trace22 [(1, PackedConvolution.unpack 101 24 20627013546966003819616814193748423198449699), (2, PackedConvolution.unpack 101 24 80966053455562662148550100828528222968613263), (11, PackedConvolution.unpack 101 24 20506943417995806732388115464481399283675495)] (by decide +kernel)

def columns23 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 7 23 v (OddPolynomialCertificate.makeBase 7 23 [true, true, true])
  let first := DensePolynomial.one 25
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([1225067113986953672622, 1334293085524193154521].map (PackedConvolution.unpack 7 25))

def trace23 : List (List ℕ) :=
  let packed := columns23.map (PackedConvolution.pack 7 1226)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 7 25 v packed)
    10 3 (OddPolynomialCertificate.xVec 25) ([549925516876729622182, 157623920031344323778].map (PackedConvolution.unpack 7 25))

set_option maxRecDepth 8192 in
theorem row23 : Irreducible (OddPolynomialCertificate.f 7 23) := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 7 23 (by decide)
    [true, true, true] columns23 trace23 [(1, PackedConvolution.unpack 7 25 3927334014872812475)] (by decide +kernel)

def columns24 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 53 24 v (OddPolynomialCertificate.makeBase 53 24 [true, false, true, false, true, true])
  let first := DensePolynomial.one 26
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([378378449107812859720719659376685402285874588, 199543564800420117335155864702108161002811538].map (PackedConvolution.unpack 53 26))

def trace24 : List (List ℕ) :=
  let packed := columns24.map (PackedConvolution.pack 53 73035)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 53 26 v packed)
    10 4 (OddPolynomialCertificate.xVec 26) ([574351579897190951853105096230714327599617187, 200419587881653765323858317616701681045356699].map (PackedConvolution.unpack 53 26))

set_option maxRecDepth 8192 in
theorem row24 : Irreducible (OddPolynomialCertificate.f 53 24) := by
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 53 24 (by decide)
    [true, false, true, false, true, true] columns24 trace24 [(1, PackedConvolution.unpack 53 26 119857749917938445699417391691037089961698), (2, PackedConvolution.unpack 53 26 141952939625900342261677378496399300931600), (3, PackedConvolution.unpack 53 26 30732349214040967589614680458710593408945), (4, PackedConvolution.unpack 53 26 32599456546751524873292410555614671630135), (6, PackedConvolution.unpack 53 26 46041022839691580753821180284356053449865), (8, PackedConvolution.unpack 53 26 38718518240236474125252382351262849709882), (12, PackedConvolution.unpack 53 26 22330984218235996883583116423667601874765)] (by decide +kernel)

def columns25 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 113 25 v (OddPolynomialCertificate.makeBase 113 25 [true, false, false, false, true, true, true])
  let first := DensePolynomial.one 27
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([10273326420329684317919867035531851737257612779956496191, 7274279196617237341633241104945381858095932131123463277].map (PackedConvolution.unpack 113 27))

def trace25 : List (List ℕ) :=
  let packed := columns25.map (PackedConvolution.pack 113 344764)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 113 27 v packed)
    10 5 (OddPolynomialCertificate.xVec 27) ([26811722178427287026058293056526014821876769118494425072, 5965755181434910481281710235361701321219721662852605406].map (PackedConvolution.unpack 113 27))

set_option maxRecDepth 8192 in
theorem row25 : Irreducible (OddPolynomialCertificate.f 113 25) := by
  let : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 113 25 (by decide)
    [true, false, false, false, true, true, true] columns25 trace25 [(1, PackedConvolution.unpack 113 27 408140671743128049821212789126115912091931843924118), (5, PackedConvolution.unpack 113 27 946144353996334784782324783310518335356312307899959)] (by decide +kernel)

def columns26 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 11 26 v (OddPolynomialCertificate.makeBase 11 26 [true, true, false, true])
  let first := DensePolynomial.one 28
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([20033559443252974775939907994, 79269523118289372203765593853].map (PackedConvolution.unpack 11 28))

def trace26 : List (List ℕ) :=
  let packed := columns26.map (PackedConvolution.pack 11 3389)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 11 28 v packed)
    10 6 (OddPolynomialCertificate.xVec 28) ([104643030994985238392993782216, 79692622407400991614240282934].map (PackedConvolution.unpack 11 28))

set_option maxRecDepth 8192 in
theorem row26 : Irreducible (OddPolynomialCertificate.f 11 26) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 11 26 (by decide)
    [true, true, false, true] columns26 trace26 [(1, PackedConvolution.unpack 11 28 494339009259241237223134677), (2, PackedConvolution.unpack 11 28 574522424398643159361324746), (13, PackedConvolution.unpack 11 28 400163739925544337445224550)] (by decide +kernel)

def columns27 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 23 27 v (OddPolynomialCertificate.makeBase 23 27 [true, true, true, false, true])
  let first := DensePolynomial.one 29
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([1535767333141598369809577653732972873194, 3079719071607313439344099364223477798111].map (PackedConvolution.unpack 23 29))

def trace27 : List (List ℕ) :=
  let packed := columns27.map (PackedConvolution.pack 23 15342)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 23 29 v packed)
    10 7 (OddPolynomialCertificate.xVec 29) ([1877639430016138480046717119310534791253, 1666378520045945362954564039958206102458].map (PackedConvolution.unpack 23 29))

set_option maxRecDepth 8192 in
theorem row27 : Irreducible (OddPolynomialCertificate.f 23 27) := by
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 23 27 (by decide)
    [true, true, true, false, true] columns27 trace27 [(1, PackedConvolution.unpack 23 29 5339948110659942691116365838369690094), (3, PackedConvolution.unpack 23 29 3046089711847722413084245807656628071), (9, PackedConvolution.unpack 23 29 3894775777119946097752107116407478663)] (by decide +kernel)

def columns28 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 28 v (OddPolynomialCertificate.makeBase 2 28 [false, true])
  let first := DensePolynomial.one 30
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([1048576, 536872961].map (PackedConvolution.unpack 2 30))

def trace28 : List (List ℕ) :=
  let packed := columns28.map (PackedConvolution.pack 2 121)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 30 v packed)
    10 8 (OddPolynomialCertificate.xVec 30) ([536871425, 545259521].map (PackedConvolution.unpack 2 30))

set_option maxRecDepth 8192 in
theorem row28 : Irreducible (OddPolynomialCertificate.f 2 28) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 28 (by decide)
    [false, true] columns28 trace28 [(1, PackedConvolution.unpack 2 30 89478485), (2, PackedConvolution.unpack 2 30 208783132), (4, PackedConvolution.unpack 2 30 268419072), (7, PackedConvolution.unpack 2 30 236731512), (14, PackedConvolution.unpack 2 30 214748364)] (by decide +kernel)

def columns29 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 43 29 v (OddPolynomialCertificate.makeBase 43 29 [true, true, false, true, false, true])
  let first := DensePolynomial.one 31
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([137953104693733412846285669615557301052145572504436, 94104790002462238693155766617879984347165060789302, 131657960139491389299711575425660728998160376734189].map (PackedConvolution.unpack 43 31))

def trace29 : List (List ℕ) :=
  let packed := columns29.map (PackedConvolution.pack 43 57320)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 43 31 v packed)
    10 9 (OddPolynomialCertificate.xVec 31) ([367274532823357766088716909729440266738753912639393, 56994255171394297599539036535651753930067884486382].map (PackedConvolution.unpack 43 31))

set_option maxRecDepth 8192 in
theorem row29 : Irreducible (OddPolynomialCertificate.f 43 29) := by
  let : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 43 29 (by decide)
    [true, true, false, true, false, true] columns29 trace29 [(1, PackedConvolution.unpack 43 31 232885508111049060185956529674083460070520960313)] (by decide +kernel)

def columns30 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 347 30 v (OddPolynomialCertificate.makeBase 347 30 [true, true, false, true, true, false, true, false, true])
  let first := DensePolynomial.one 32
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([1131873531820791189416793851189877992513486868168939557316789243603939348187270657, 1503157499727481626298744579208862873465083460695458811377979578052629365004883419, 1031609078115734199821922843382028140800045198389583030848856818140437971097795329].map (PackedConvolution.unpack 347 32))

def trace30 : List (List ℕ) :=
  let packed := columns30.map (PackedConvolution.pack 347 3853089)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 347 32 v packed)
    10 0 (OddPolynomialCertificate.xVec 32) ([442727535507156898951820709331436161081000927545862419504257073692683825884362419, 791439056140519856397340034355867928356042726150140530700633330450935016000884724, 1884364200452558017053302575492146713427204091215197506076283785941316054917657204].map (PackedConvolution.unpack 347 32))

set_option maxRecDepth 8192 in
theorem row30 : Irreducible (OddPolynomialCertificate.f 347 30) := by
  let : Fact (Nat.Prime 347) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 347 30 (by decide)
    [true, true, false, true, true, false, true, false, true] columns30 trace30 [(1, PackedConvolution.unpack 347 32 4640838876855348732926861108692457634362001571593586009681572166752091741661), (2, PackedConvolution.unpack 347 32 7398198875019535319787139033339032035432006549484992774364715482534919074890), (3, PackedConvolution.unpack 347 32 14763562804099020172784591629342502951443884045690682810428451937941140372986), (5, PackedConvolution.unpack 347 32 11275338054839105904239640140204949423872523709748173097009663607900330391902), (6, PackedConvolution.unpack 347 32 444485379334309003067097186317581257144786305295500291387622905756620876163), (10, PackedConvolution.unpack 347 32 11635132661606451144812159270005944683746409458251212087191345322837407717503), (15, PackedConvolution.unpack 347 32 6678696301099235983155398977028278834128342597863994365148987062498465083513)] (by decide +kernel)

def columns31 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 53 31 v (OddPolynomialCertificate.makeBase 53 31 [true, false, true, false, true, true])
  let first := DensePolynomial.one 33
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([523392450133621507831402284181594422156041190186071469319, 332318596912026138130647094674257695851571787831700623353, 253502785530531267578454169071287779938275400206656815696].map (PackedConvolution.unpack 53 33))

def trace31 : List (List ℕ) :=
  let packed := columns31.map (PackedConvolution.pack 53 92698)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 53 33 v packed)
    10 1 (OddPolynomialCertificate.xVec 33) ([65333359088541206070932829466058468081512665154184867333, 558360349906618646699309251081037073932957953278345029824, 29860479026156360287741344600671247193612325750760179434].map (PackedConvolution.unpack 53 33))

set_option maxRecDepth 8192 in
theorem row31 : Irreducible (OddPolynomialCertificate.f 53 31) := by
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 53 31 (by decide)
    [true, false, true, false, true, true] columns31 trace31 [(1, PackedConvolution.unpack 53 33 125933657930231501199189548363493565994352729610597540)] (by decide +kernel)

def columns32 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 283 32 v (OddPolynomialCertificate.makeBase 283 32 [true, true, false, true, true, false, false, false, true])
  let first := DensePolynomial.one 34
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([7000008051789103963081606162732849777845276049069976696235930546813249741708931507, 156237866803700884072479154649862350746408658120941937131715986945940698983625497045, 59498113128489931439601596348193929628553897518556538671210844945271460176979470264].map (PackedConvolution.unpack 283 34))

def trace32 : List (List ℕ) :=
  let packed := columns32.map (PackedConvolution.pack 283 2723027)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 283 34 v packed)
    10 2 (OddPolynomialCertificate.xVec 34) ([191757484353845734377858702765070253525014176925472114559742889848033457925950631289, 109527222382999291469741184769337361979555511990203189634972261310491041709133829669, 221095434583319521024578792984436526330106651970490094488612641389938096434375056393].map (PackedConvolution.unpack 283 34))

set_option maxRecDepth 8192 in
theorem row32 : Irreducible (OddPolynomialCertificate.f 283 32) := by
  let : Fact (Nat.Prime 283) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 283 32 (by decide)
    [true, true, false, true, true, false, false, false, true] columns32 trace32 [(1, PackedConvolution.unpack 283 34 316157136739167582615773754129872304492949068654483534259242655476707889614582), (2, PackedConvolution.unpack 283 34 1029819997868776640625091118457046397651063525724065520230844261127525233053830), (4, PackedConvolution.unpack 283 34 1895847010607999034801335645000675459461364825730050187596211465264830445418069), (8, PackedConvolution.unpack 283 34 231709977128161262286298623554865051879518245280904295087132508546129187018372), (16, PackedConvolution.unpack 283 34 528188436252919103008973685713002781991160321699379677144325885457300886186790)] (by decide +kernel)

def columns33 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 191 33 v (OddPolynomialCertificate.makeBase 191 33 [true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 35
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([11003362470549116064689822457214138233539109951363140291851928371182100776581520, 10201726542213946834480537401301607686612578978218052555954524163824018217568807, 58235526083868862104385351092841446395644260612221002024657420994743452187959216].map (PackedConvolution.unpack 191 35))

def trace33 : List (List ℕ) :=
  let packed := columns33.map (PackedConvolution.pack 191 1276836)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 191 35 v packed)
    10 3 (OddPolynomialCertificate.xVec 35) ([51522389039215631596978057211962128021679563228074243178058115247639099314629789, 61528908261132850014774061883621703848482356220444111893203286749371001332825931, 20693362082430572402065414963566014774548615541591166641918897713748002677003588].map (PackedConvolution.unpack 191 35))

set_option maxRecDepth 8192 in
theorem row33 : Irreducible (OddPolynomialCertificate.f 191 33) := by
  let : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 191 33 (by decide)
    [true, true, true, true, true, true, false, true] columns33 trace33 [(1, PackedConvolution.unpack 191 35 533411111530885982561880983721875313788262569865871428515367855797654645885), (3, PackedConvolution.unpack 191 35 1464239221489672995756754039382043499585790511019184004517467040759886812892), (11, PackedConvolution.unpack 191 35 1225779425861301129422438394909662606283595199551417010270811881013998264851)] (by decide +kernel)

def columns34 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 17 34 v (OddPolynomialCertificate.makeBase 17 34 [true, false, false, false, true])
  let first := DensePolynomial.one 36
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([61088574376976279774033430841165337895829489, 8453772071804454126452014437851397408150769, 84885378291571907198364251515894859474992546].map (PackedConvolution.unpack 17 36))

def trace34 : List (List ℕ) :=
  let packed := columns34.map (PackedConvolution.pack 17 10405)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 17 36 v packed)
    10 4 (OddPolynomialCertificate.xVec 36) ([98946602531077410522736764893760768472052900, 43635568845767727663006020985490428193513604, 182059507691989717648793075408570989580109925].map (PackedConvolution.unpack 17 36))

set_option maxRecDepth 8192 in
theorem row34 : Irreducible (OddPolynomialCertificate.f 17 34) := by
  let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 17 34 (by decide)
    [true, false, false, false, true] columns34 trace34 [(1, PackedConvolution.unpack 17 36 65923614143228791353331810044140005144299), (2, PackedConvolution.unpack 17 36 374495232157992444427421169026916819873111), (17, PackedConvolution.unpack 17 36 520326002245512143129460097469915814171235)] (by decide +kernel)

def columns35 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 41 35 v (OddPolynomialCertificate.makeBase 41 35 [true, false, false, true, false, true])
  let first := DensePolynomial.one 37
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([272450827367698981995204218798176314472726954520691146781976, 183733233809821402807178615680522685068173808310476644224061, 126060798064436496050600048361336346827719033889802468837258].map (PackedConvolution.unpack 41 37))

def trace35 : List (List ℕ) :=
  let packed := columns35.map (PackedConvolution.pack 41 62198)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 41 37 v packed)
    10 5 (OddPolynomialCertificate.xVec 37) ([111396717274130210199321841564575234750103419706402783419341, 293838111635829806480755930922319370613870879699892278024581, 327079029207628393687061914290910994129536155036759832826978].map (PackedConvolution.unpack 41 37))

set_option maxRecDepth 8192 in
theorem row35 : Irreducible (OddPolynomialCertificate.f 41 35) := by
  let : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 41 35 (by decide)
    [true, false, false, true, false, true] columns35 trace35 [(1, PackedConvolution.unpack 41 37 183538373936361303619575473366027233121195768463191702419), (5, PackedConvolution.unpack 41 37 175083092953845531811815661167246491139456029864441812107), (7, PackedConvolution.unpack 41 37 68470287052983659188446702192399744832120238284561619530)] (by decide +kernel)

def columns36 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 36 v (OddPolynomialCertificate.makeBase 2 36 [false, true])
  let first := DensePolynomial.one 38
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([1048576, 137438953481, 137447342081].map (PackedConvolution.unpack 2 38))

def trace36 : List (List ℕ) :=
  let packed := columns36.map (PackedConvolution.pack 2 153)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 38 v packed)
    10 6 (OddPolynomialCertificate.xVec 38) ([137472507905, 146028888065, 137438955521].map (PackedConvolution.unpack 2 38))

set_option maxRecDepth 8192 in
theorem row36 : Irreducible (OddPolynomialCertificate.f 2 36) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 36 (by decide)
    [false, true] columns36 trace36 [(1, PackedConvolution.unpack 2 38 22906492245), (2, PackedConvolution.unpack 2 38 7635497415), (3, PackedConvolution.unpack 2 38 54869039564), (4, PackedConvolution.unpack 2 38 22726142677), (6, PackedConvolution.unpack 2 38 60636805240), (9, PackedConvolution.unpack 2 38 13850437171), (12, PackedConvolution.unpack 2 38 22912083285), (18, PackedConvolution.unpack 2 38 54975581388)] (by decide +kernel)

def columns37 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 239 37 v (OddPolynomialCertificate.makeBase 239 37 [true, true, true, true, false, true, true, true])
  let first := DensePolynomial.one 39
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([303622846471599329702192499870375230901496903773665751631057492450955340749097498435536858985, 420410534287004535210707824277725483069162478432783263382388712008129168621261654134219501442, 390809401919206048209445873664816825855173675374198649049816815281508631611127256152791138946].map (PackedConvolution.unpack 239 39))

def trace37 : List (List ℕ) :=
  let packed := columns37.map (PackedConvolution.pack 239 2227720)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 239 39 v packed)
    10 7 (OddPolynomialCertificate.xVec 39) ([227757978509955386106795488532482128824658641093811822115765016673329037133941096425983787275, 422214801472846793525371743998266351642973394758400508278202313208186679627659390338199992032, 442185212817208494546883545704054941958133733022938897722054152730868574683854643951390435238].map (PackedConvolution.unpack 239 39))

set_option maxRecDepth 8192 in
theorem row37 : Irreducible (OddPolynomialCertificate.f 239 37) := by
  let : Fact (Nat.Prime 239) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 239 37 (by decide)
    [true, true, true, true, false, true, true, true] columns37 trace37 [(1, PackedConvolution.unpack 239 39 9846263007156548868815124422232866527185562612849001186530128783178710679081941284095850)] (by decide +kernel)

def columns38 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 677 38 v (OddPolynomialCertificate.makeBase 677 38 [true, false, true, false, false, true, false, true, false, true])
  let first := DensePolynomial.one 40
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([12106969359496319574879017267353486339137061718007054598588578158457322590500540468658891616609865739853343376206, 130411364971426974230763055743433793014668511780046275170844673499685994012196078418775177843696393692613153089598, 24722292507070119232979969499066664558323265801900050929236509916485883677374475109945897527748928250192612711276].map (PackedConvolution.unpack 677 40))

def trace38 : List (List ℕ) :=
  let packed := columns38.map (PackedConvolution.pack 677 18333161)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 677 40 v packed)
    10 8 (OddPolynomialCertificate.xVec 40) ([147737652688773652651089257082835049477180529212713397010346522743031624059482560469182115819626404180681862764553, 108403129382006707489146522175204160289924981860295928849703649633213205335231544492612184110412111975026288760474, 53221799234118392449838251177862498314117852254520314156189420744945704828885184885196008801943988804042316372815].map (PackedConvolution.unpack 677 40))

set_option maxRecDepth 8192 in
theorem row38 : Irreducible (OddPolynomialCertificate.f 677 38) := by
  let : Fact (Nat.Prime 677) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 677 38 (by decide)
    [true, false, true, false, false, true, false, true, false, true] columns38 trace38 [(1, PackedConvolution.unpack 677 40 130008558901268765783265355933422920710511133504347616588052480540899793774849296162585894800757536628043795), (2, PackedConvolution.unpack 677 40 152539890156484982398153440378460684110534259882911523234615426689986004846081169509429300223512596346056809), (19, PackedConvolution.unpack 677 40 251694483982388218614760479225031137520025145976645746750233642869904339657967001620731505060119730570337560)] (by decide +kernel)

def columns39 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 39 v (OddPolynomialCertificate.makeBase 3 39 [true, true])
  let first := DensePolynomial.one 41
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([205891132094649, 12157665462107865151, 34953288194788672168, 35337390262863271075].map (PackedConvolution.unpack 3 41))

def trace39 : List (List ℕ) :=
  let packed := columns39.map (PackedConvolution.pack 3 370)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 41 v packed)
    10 9 (OddPolynomialCertificate.xVec 41) ([35739890152606013748, 942309378590005177, 29233677698209347565].map (PackedConvolution.unpack 3 41))

set_option maxRecDepth 8192 in
theorem row39 : Irreducible (OddPolynomialCertificate.f 3 39) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 39 (by decide)
    [true, true] columns39 trace39 [(1, PackedConvolution.unpack 3 41 311735011770690482), (3, PackedConvolution.unpack 3 41 3529616645518182690), (13, PackedConvolution.unpack 3 41 969421481090357551)] (by decide +kernel)

def columns40 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 281 40 v (OddPolynomialCertificate.makeBase 281 40 [true, false, false, true, true, false, false, false, true])
  let first := DensePolynomial.one 42
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([5141636276018541826210574199251971459329286808636027261591576338107133916762589248267629433277740969261, 5905736903665776542687668954214693760156323515219956913115010276065480401269557453978139197490113842665, 6801690781445143379166688250253307448691053196110071253943825147148568260294439681059891174517325390302, 3615504661141283093295771969083341003991311010337899771766056114332708241075449675871397043629974165183].map (PackedConvolution.unpack 281 42))

def trace40 : List (List ℕ) :=
  let packed := columns40.map (PackedConvolution.pack 281 3316363)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 281 42 v packed)
    10 0 (OddPolynomialCertificate.xVec 42) ([4901824068490095768960905214375400167778833966507090497512851527633076641590377056127642354321580455740, 5126579893350895279396947499134497855465234962519433629613304799012540643717383723926795559357008806022, 3237961957938893271468796409052045766126577144776712563299285559492665639390431709170558964178720448941, 5627365019228652140494782785759055532379882534439965179250180147933069423013898613025427848936705008706].map (PackedConvolution.unpack 281 42))

set_option maxRecDepth 8192 in
theorem row40 : Irreducible (OddPolynomialCertificate.f 281 40) := by
  let : Fact (Nat.Prime 281) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 281 40 (by decide)
    [true, false, false, true, true, false, false, false, true] columns40 trace40 [(1, PackedConvolution.unpack 281 42 7941331247350817975849990765045942314976993841224521660074316583914784703514812947387820964670326), (2, PackedConvolution.unpack 281 42 47445815962490428130042789176958805737380318578164521670970017973999506513514762859353781034265595), (4, PackedConvolution.unpack 281 42 8580130859359545969845696658054725228926048905756881692121180113097337994658767515245906580076041), (5, PackedConvolution.unpack 281 42 84598961925377772674472641493855894529669044620414130411838733265282614235258167424270978568579783), (8, PackedConvolution.unpack 281 42 5055093592577633709292083100867746151750418152440010294728435957980796510298095959971830866363508), (10, PackedConvolution.unpack 281 42 11122397765954272411785966374271640691272154765432130684428343399014416531859904100107623315959616), (20, PackedConvolution.unpack 281 42 16483984736307174618836243552896052354899482626688166768411893891987342382862456674087958204963637)] (by decide +kernel)

def columns41 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 37 41 v (OddPolynomialCertificate.makeBase 37 41 [true, false, true, false, false, true])
  let first := DensePolynomial.one 43
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([21257958052260441052005067066615414848245429620825189866452808919377, 19652451219418119085151070760774790782981692877793461692696071983152, 4158030072433441797482716690146847264588461215882915119325015046681, 21388514838901622459488817037140798333389333514280322990458535077368].map (PackedConvolution.unpack 37 43))

def trace41 : List (List ℕ) :=
  let packed := columns41.map (PackedConvolution.pack 37 58868)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 37 43 v packed)
    10 1 (OddPolynomialCertificate.xVec 43) ([2555056530515724519524238723109987732780546711592627543197134880606, 20478521847568495905153285493338316166735965466436347889475868704309, 17512529863283584350693860736637114735899456827240142445587691705760, 17409615842452377518732358560802433613286054642872315192483971801772].map (PackedConvolution.unpack 37 43))

set_option maxRecDepth 8192 in
theorem row41 : Irreducible (OddPolynomialCertificate.f 37 41) := by
  let : Fact (Nat.Prime 37) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 37 41 (by decide)
    [true, false, true, false, false, true] columns41 trace41 [(1, PackedConvolution.unpack 37 43 2526665679898377971722159469615617990467745925095342077709514646)] (by decide +kernel)

def columns42 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 641 42 v (OddPolynomialCertificate.makeBase 641 42 [true, false, false, false, false, false, false, true, false, true])
  let first := DensePolynomial.one 44
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([3039770474713884309565025742440312603032850173659571184552484238227329798605371830724125581541467353080965465748558226865937, 1204512163710995609941312161398867702351352241046453382648003912020301947068676302379220602271025056850478492387326727247382, 964707361166132159826430893165321329448139032805400227226859548541941174118522953986482938990253586053674224821925316864019, 1217688873168577984819328134798861998910295876660542446870273222683297697463784486837529053413590955046072302784072606799381].map (PackedConvolution.unpack 641 44))

def trace42 : List (List ℕ) :=
  let packed := columns42.map (PackedConvolution.pack 641 18078765)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 641 44 v packed)
    10 2 (OddPolynomialCertificate.xVec 44) ([747674006599327409612694851753833953604588531014650834337472713382930862479355286795037696536442618295546651367002774638103, 2067239165367647284406946518238650997187565824347530538235436314293270258075189579041209203965451725899345213540499614027545, 2267084415779050239246026479129032288079940144545604163191074044534386153037645630596581902668194354707837494318300336458264, 89287163416546116193143985855373895313302194176614237750166501704778064218414169667079803114307328055984543801085178510099].map (PackedConvolution.unpack 641 44))

set_option maxRecDepth 8192 in
theorem row42 : Irreducible (OddPolynomialCertificate.f 641 42) := by
  let : Fact (Nat.Prime 641) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 641 42 (by decide)
    [true, false, false, false, false, false, false, true, false, true] columns42 trace42 [(1, PackedConvolution.unpack 641 44 5169259706139782875000220672290544550122719360481967514667252868525663732163884087196147564684541776822193021061756961), (2, PackedConvolution.unpack 641 44 7612507340681799000139762576464077241959017093195195536562538157951094125178554456186331637156684306698020335222379226), (3, PackedConvolution.unpack 641 44 2458492187985366759014332826816635881203730449513264577249819249449470083882111286413534180192049169559645582303486012), (6, PackedConvolution.unpack 641 44 4679571800019971326805099584904526965188907245421043340907719102710212449633101924224426072454242675840027821397230167), (7, PackedConvolution.unpack 641 44 1142684956527448668640903611898895679328733628674662273686562492548132611807914662905636449552657078240678645379348272), (14, PackedConvolution.unpack 641 44 1524482595257887726855279969139860090554640600985328921575921098916384428454607582799467146629886123118842411673743030), (21, PackedConvolution.unpack 641 44 2259105356636704690854946146354802376216546587619639002787917494771897887032193524734566780629867002968057994537856404)] (by decide +kernel)

def columns43 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 613 43 v (OddPolynomialCertificate.makeBase 613 43 [true, false, true, false, false, true, true, false, false, true])
  let first := DensePolynomial.one 45
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([24683330331626021785093125924318308178698599443875793203703733474730166197582535701091832449620084313515669112434859689176670, 207919687364283607528383628079775970214128316063479706053813985083700312221367838085221653040996750070223510413230681056277621, 256862746564589592163531179806954933054046381449860810505423745186270324911156402261393289462068558344216460658087114786636442, 16360513586333842300002265269965042927833430139191832812847316482407055639717770524876118329633120263000972458243817518080126].map (PackedConvolution.unpack 613 45))

def trace43 : List (List ℕ) :=
  let packed := columns43.map (PackedConvolution.pack 613 16909606)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 613 45 v packed)
    10 3 (OddPolynomialCertificate.xVec 45) ([249570781436622890000553027595566248416040060208851599365749598459229708260056123380212462228492651768926131554480490858149229, 265269323823471270301821655098623765363325152815558147263453977279875218816559005186552430611126641669182487327868393571332563, 241628986062313217474656179733198919446208100954724969601083258600803618977705377106229965941828928753760979577514231990828972, 35551448407145088372817428290346481864832256052280151319163449701272834562892287752735164951234888228201369416158769941348702].map (PackedConvolution.unpack 613 45))

set_option maxRecDepth 8192 in
theorem row43 : Irreducible (OddPolynomialCertificate.f 613 43) := by
  let : Fact (Nat.Prime 613) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 613 43 (by decide)
    [true, false, true, false, false, true, true, false, false, true] columns43 trace43 [(1, PackedConvolution.unpack 613 45 481004273877127774788569068212914595654305662752651133028074002851915192281754209498434940310089942118896206014840545690)] (by decide +kernel)

def columns44 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 41 44 v (OddPolynomialCertificate.makeBase 41 44 [true, false, false, true, false, true])
  let first := DensePolynomial.one 46
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([86466326510064293064577369379383872037931759466907014255921985459970733985, 158081165213340667369172118035868739227295081786864960716847114692115822, 25789832838969654562909866840586526247283393655117877797434744090824284586, 40649243971495885763184713054154147320633829006524889163430690264110152184].map (PackedConvolution.unpack 41 46))

def trace44 : List (List ℕ) :=
  let packed := columns44.map (PackedConvolution.pack 41 77327)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 41 46 v packed)
    10 4 (OddPolynomialCertificate.xVec 46) ([29104648036679381298993790963963637067549111237846918175663292995092800223, 19718255746289544900523017148058833709312111491051274324868131299125750945, 71671149282859452889591328195920323700238002106065028113538932377698232261, 61980844813484114340579050582358012345905338264347541231101874170473622105].map (PackedConvolution.unpack 41 46))

set_option maxRecDepth 8192 in
theorem row44 : Irreducible (OddPolynomialCertificate.f 41 44) := by
  let : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 41 44 (by decide)
    [true, false, false, true, false, true] columns44 trace44 [(1, PackedConvolution.unpack 41 46 4441972966504603281850847767557325397850970536677317749772243997653747), (2, PackedConvolution.unpack 41 46 32746092646310226972605575762583946494879885227553557901228132332077587), (4, PackedConvolution.unpack 41 46 88721227136138606119873094890288149784269103108681223632781617993577921), (11, PackedConvolution.unpack 41 46 66138560169632479829420063971704423595527836234924079794044698214014696), (22, PackedConvolution.unpack 41 46 91718505395795621148718899989387814366280868543358608350817726899211229)] (by decide +kernel)

def columns45 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 17 45 v (OddPolynomialCertificate.makeBase 17 45 [true, false, false, false, true])
  let first := DensePolynomial.one 47
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([5217687086890462812666048286236101810163206538531505067210, 1050410670439306265147185852799876541455794893213195708583, 2221560557181404972857763480865510620798627392344026290547, 4853150443429161052557121727364790545986105601538942256471].map (PackedConvolution.unpack 17 47))

def trace45 : List (List ℕ) :=
  let packed := columns45.map (PackedConvolution.pack 17 13584)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 17 47 v packed)
    10 5 (OddPolynomialCertificate.xVec 47) ([305633313289477947255033179046017115281197217860230305320, 1552329888438392979188784968394342707266022213567465624310, 2983253149095127431388990631613654661958984035028984035192, 737107390655480159623512232929165717598095372887301119285].map (PackedConvolution.unpack 17 47))

set_option maxRecDepth 8192 in
theorem row45 : Irreducible (OddPolynomialCertificate.f 17 45) := by
  let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 17 45 (by decide)
    [true, false, false, false, true] columns45 trace45 [(1, PackedConvolution.unpack 17 47 1711532187955624548437046633457716565609963445719910890), (3, PackedConvolution.unpack 17 47 1478096685704335985604798749998718665092765398606103282), (5, PackedConvolution.unpack 17 47 3471371751357168918980079068593455780433131338227677409), (9, PackedConvolution.unpack 17 47 15728329842426539150359440213322961267115630634407829785), (15, PackedConvolution.unpack 17 47 5090475924959065226865109137986893991890867762688173815)] (by decide +kernel)

def columns46 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 269 46 v (OddPolynomialCertificate.makeBase 269 46 [true, false, true, true, false, false, false, false, true])
  let first := DensePolynomial.one 48
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([177972407720627896806201433689990044860730643284859601563060304760627573331434418821127325745614999313308638439677889, 397925094081574874928785621631247681370138131448352250645861518222763789321014198169674939036310806631117663797030457, 405192585879814579183655346110924316899531721266410185886356410601767581283668115670845486069565071616802642859629544, 62930417227792594578434416761516942899519320261436066127529650786033228921996715835203078858635542762040391870784129].map (PackedConvolution.unpack 269 48))

def trace46 : List (List ℕ) :=
  let packed := columns46.map (PackedConvolution.pack 269 3473329)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 269 48 v packed)
    10 6 (OddPolynomialCertificate.xVec 48) ([159504728407883792042201550544336663499528319161853999557819376550240013337590846756316881256002581565153625158341395, 355636266054820466385332087030963316091932803635697623816902912096166548974531867158757040718286326741401323526959813, 128958834391771971669648744970495838252314846528671279806115667342150914500218673175246698311446180766120518901324034, 133592864193572519360964959437331735538130056299734845114341521503551404671904831819958081375619117554002479656816284].map (PackedConvolution.unpack 269 48))

set_option maxRecDepth 8192 in
theorem row46 : Irreducible (OddPolynomialCertificate.f 269 46) := by
  let : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 269 46 (by decide)
    [true, false, true, true, false, false, false, false, true] columns46 trace46 [(1, PackedConvolution.unpack 269 48 2310674499565928763508059191758621418090058728694002233156099377299742788187940987938491013855387815889969141047), (2, PackedConvolution.unpack 269 48 2116628842516756306062485878916437611799855690630019457706300776937110832295784681806086120132538475505139865498), (23, PackedConvolution.unpack 269 48 5185528126437429305826271860577212370996408628491345912632016094480237167611449143568460202972490883689703514575)] (by decide +kernel)

def columns47 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 181 47 v (OddPolynomialCertificate.makeBase 181 47 [true, false, true, false, true, true, false, true])
  let first := DensePolynomial.one 49
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([316711494883508075861936659626810641665828270107996055558288804646337639709261921026700824732837543749692967908, 127722496752956353640173506711684340795540442243569382677913053642271672785953136137034933635744101408371850120, 149879081080372298409919173930102888067500424059873532814473280122194299976933443304844017646841154581661621025, 31760368971325133999562629624226383964291871657778166560324670155453599049215866661512567364871486137506511285].map (PackedConvolution.unpack 181 49))

def trace47 : List (List ℕ) :=
  let packed := columns47.map (PackedConvolution.pack 181 1605290)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 181 49 v packed)
    10 7 (OddPolynomialCertificate.xVec 49) ([60716204241372815033577536766494157969262528737438332814895489174809235236666644145716425803149236031056656021, 109815275946531268359881144850463499726216216028024697502352842868336824813929126380004401851531266120550595084, 131059999987222004745588391807272274899339960293899281750785313500523609729589192526687741071274283892561005740, 154586229997265076713473542700300379971063901493182312883550454312628230586563950112592184295369565675697235841].map (PackedConvolution.unpack 181 49))

set_option maxRecDepth 8192 in
theorem row47 : Irreducible (OddPolynomialCertificate.f 181 47) := by
  let : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 181 47 (by decide)
    [true, false, true, false, true, true, false, true] columns47 trace47 [(1, PackedConvolution.unpack 181 49 5015772631509005355720405924351649700979992754578693980383175780451558719002265330795705875188813944832210)] (by decide +kernel)

def columns48 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 137 48 v (OddPolynomialCertificate.makeBase 137 48 [true, false, false, true, false, false, false, true])
  let first := DensePolynomial.one 50
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([34101058976352432635172830698020955053447921257226750892635036222510725640058734200891673366572432719260595, 24110324931545417755529365914672979948343889825036787582356129188696848469186502564819566935821005268330777, 23222018931425126984229653519961244937598586685822249427614407216853885168645518609903377924240388519376785, 17084781885988683043474169404127890456804637293232148042843233687729186293559531961331385425150984901899668].map (PackedConvolution.unpack 137 50))

def trace48 : List (List ℕ) :=
  let packed := columns48.map (PackedConvolution.pack 137 938451)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 137 50 v packed)
    10 8 (OddPolynomialCertificate.xVec 50) ([12161733611332760184945448454391903557813010711142395254911743966693097319943870624694083932457947685801879, 24925826692743845758203353827164864039763278530684351237970117189524997318821193367264217717964229102277018, 5614700996578927501919657050428863366455378515427350640398606064141443232389070706723871025457201741327664, 5059448883425750966160697886958418437664602699911061823505004717256761799241912359660467207172781446765419].map (PackedConvolution.unpack 137 50))

set_option maxRecDepth 8192 in
theorem row48 : Irreducible (OddPolynomialCertificate.f 137 48) := by
  let : Fact (Nat.Prime 137) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 137 48 (by decide)
    [true, false, false, true, false, false, false, true] columns48 trace48 [(1, PackedConvolution.unpack 137 50 415139447717737039079467021186409607059865132027815814091884660176273525844826707326477597310704191359), (2, PackedConvolution.unpack 137 50 2326942891536827340303688148243234513080902332022891612013847274555604570620066772898307007538267282962), (3, PackedConvolution.unpack 137 50 1906377763126542108281742026387833327233086285566749405064552904383852406557723996455825056682015202404), (4, PackedConvolution.unpack 137 50 3294296552006607395583831100884044856964261587777598733838347855262947975994590262572003145111751857573), (6, PackedConvolution.unpack 137 50 2179438531103231004337186672604249752296548169307747184267543350706311527682765283065961154304478723437), (8, PackedConvolution.unpack 137 50 999560040608045864724844089103774682328399844776129514026608042226374089620483138160619833543520084425), (12, PackedConvolution.unpack 137 50 1555149754033813255836479974958826665392920036775022840914667752283669167178373634360280703950826339178), (16, PackedConvolution.unpack 137 50 474872150886405291176718700956174255757927788629075913594300959003916297048461351403091489660796227004), (24, PackedConvolution.unpack 137 50 1826890506409118307430708078468493427008444334187047928259017388658988425253182450382608597060917796031)] (by decide +kernel)

def columns49 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 383 49 v (OddPolynomialCertificate.makeBase 383 49 [true, true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 51
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([222045393627986609630969301277596700249058158173474740157753689274838335573907351146112680043630780970183024471108641315504318740605, 438581445745515039005034859212026847482292999405629395765244272195626945105850796227297300605494356776138201653689121766963239257404, 115122901438100103906788151514926463294877802996950585158720619575448319489373123622032585870313147723203070361014629536840438242829, 443349979814596918643849510847839462335745342417711034228352378161138540548204165747377358332667996613876515463402468150824088053992, 106030793500077819364376902794457793640961425092359032235226067738446303531777435485430684810327048381434283117554260272057199886883].map (PackedConvolution.unpack 383 51))

def trace49 : List (List ℕ) :=
  let packed := columns49.map (PackedConvolution.pack 383 7481140)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 383 51 v packed)
    10 9 (OddPolynomialCertificate.xVec 51) ([212376217715141771096265511467557860485512253568595934396429867103905821636194659283464525619185920800289244861295353506043032244105, 140442267327208755175480597656367507948592702078216918851750065108387469869672429500122486246195197748190412813803946600275099001876, 290056509445917397783694201619913511914129826437757495994195985336552293424663781513641967108068993873798518761037711689710116367366, 286108558032939883345006919892744477110871927718647027245559605186587853695350563119363153816386997468234236000249202436979380436563].map (PackedConvolution.unpack 383 51))

set_option maxRecDepth 8192 in
theorem row49 : Irreducible (OddPolynomialCertificate.f 383 49) := by
  let : Fact (Nat.Prime 383) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 383 49 (by decide)
    [true, true, true, true, true, true, true, false, true] columns49 trace49 [(1, PackedConvolution.unpack 383 51 3173569967478919563265640584868880355377523982915697575017557515412573676164353782828626804363735402976636812065148845676091010), (7, PackedConvolution.unpack 383 51 806130713616806177936867854086343745980493994522207328105708114028664730394975355511514449216741403319573311126980307005079107)] (by decide +kernel)

def columns50 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 41 50 v (OddPolynomialCertificate.makeBase 41 50 [true, false, false, true, false, true])
  let first := DensePolynomial.one 52
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([194432020163153886071880101133555583550869599592412733313523214720042621095107658145, 312312900725394415037488808840482684974878833163297639336259902122603137502307070509, 199110654937588302017346591361879803834278304450389618831266133637403083093726138306, 543449682448081745583737592851763647706013221831795935145842296223606826624769073706, 229520091820199750530258746776500446787850318083810791194036713876338261928207577308].map (PackedConvolution.unpack 41 52))

def trace50 : List (List ℕ) :=
  let packed := columns50.map (PackedConvolution.pack 41 87413)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 41 52 v packed)
    10 0 (OddPolynomialCertificate.xVec 52) ([71608973177643412343583627263913535132193296045514502509372100203934299139983891183, 699091244205103963035097978958619135355631552062468517723104783738444529940735127867, 304452205730183951227632960462192624751848792157961150391400429293471919965767361505, 258262619592623613175299458311245296223524782869105838060963895652667754310733623503, 450617306816527791042548970883563234328228945977309903253720780417570028963892190533].map (PackedConvolution.unpack 41 52))

set_option maxRecDepth 8192 in
theorem row50 : Irreducible (OddPolynomialCertificate.f 41 50) := by
  let : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 41 50 (by decide)
    [true, false, false, true, false, true] columns50 trace50 [(1, PackedConvolution.unpack 41 52 216134002669657238957504279166071859403592127624774211841080359995394405487072611), (2, PackedConvolution.unpack 41 52 400004665426816869206921374091819020408092902955923132127820114674893369276898290), (5, PackedConvolution.unpack 41 52 176730737773080105807412449158252232878941670424168338696406701589089066382744979), (10, PackedConvolution.unpack 41 52 112913909666377806535999408790030656056115332825895937496784902404637924018921404), (25, PackedConvolution.unpack 41 52 104761105470448509988078615206911359444149555129859498298676752832476396024244250)] (by decide +kernel)

def columns51 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 127 51 v (OddPolynomialCertificate.makeBase 127 51 [true, true, true, true, true, true, true])
  let first := DensePolynomial.one 53
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([505410396002455299289879357458360903180983404817230512042663693447047133903881331123903721825117300656201567693, 2415648110249261110209479472550286555451187404685748466824702381730050967777250049115420917090454352086848719406, 3147435920921200089163975694786794589430432770084375120643703096106963682701571183299485919565727270718183814170, 1037271919136262232894488540972867422315419666379358068505244424477527853993197805261740566909529264248471425792, 3102788053166329102214698920980589056275324813361874266037850942651281291762935011203980048948982998424556803680].map (PackedConvolution.unpack 127 53))

def trace51 : List (List ℕ) :=
  let packed := columns51.map (PackedConvolution.pack 127 854838)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 127 53 v packed)
    10 1 (OddPolynomialCertificate.xVec 53) ([1666195317713673692455578108007734338036654471162642759436284456928486205988402768543824530596517591696523772957, 2623173191041738793480883463297356800103694074786956979994056016829458956379413690385114453805311402422635583531, 374576102383001736049531882303160170132427477326425562081068300755270408077524428529338333824211416947899693852, 780333613146316395566406146600528957435998269449831068941660369307771746462055572419371413916984383106787233984, 1177951413541297003114863004017903611093158794940421284462169631470399785550261226126108249391931079087852622711].map (PackedConvolution.unpack 127 53))

set_option maxRecDepth 8192 in
theorem row51 : Irreducible (OddPolynomialCertificate.f 127 51) := by
  let : Fact (Nat.Prime 127) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 127 51 (by decide)
    [true, true, true, true, true, true, true] columns51 trace51 [(1, PackedConvolution.unpack 127 53 106605704558721033856772539333730919784909627789679823035612180521721165219094740622285947837444673411470498), (3, PackedConvolution.unpack 127 53 155561643595209234222310258924432299154235093872633407377675947781957063525935444425022118325546787381591312), (17, PackedConvolution.unpack 127 53 112991867995180437476168184451268085701846585078386038561989951438486905330312188668582293661085648796490844)] (by decide +kernel)

def columns52 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 52 v (OddPolynomialCertificate.makeBase 2 52 [false, true])
  let first := DensePolynomial.one 54
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([1048576, 1099511627776, 9007199254741121, 9007199388958721, 9147936743096321].map (PackedConvolution.unpack 2 54))

def trace52 : List (List ℕ) :=
  let packed := columns52.map (PackedConvolution.pack 2 217)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 54 v packed)
    10 2 (OddPolynomialCertificate.xVec 54) ([9007199254872065, 16777216, 9007336693694465, 70368744177664, 1099511627776].map (PackedConvolution.unpack 2 54))

set_option maxRecDepth 8192 in
theorem row52 : Irreducible (OddPolynomialCertificate.f 2 52) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 52 (by decide)
    [false, true] columns52 trace52 [(1, PackedConvolution.unpack 2 54 1501199875790165), (2, PackedConvolution.unpack 2 54 3502799710177052), (4, PackedConvolution.unpack 2 54 3014081706120490), (13, PackedConvolution.unpack 2 54 1598051472020645), (26, PackedConvolution.unpack 2 54 3602879701896396)] (by decide +kernel)

def columns53 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 71 53 v (OddPolynomialCertificate.makeBase 71 53 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 55
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([254315789533117227490441380012980658872383391753969577424556275369129670837510570195338927354580066926, 55360017373584309466741793043386010689856152263527093729028755494649351522108353869058234398131063496, 513815987485820462611924987901709918975954176991313019979938931711913249532054247378701979366023015778, 91155152457837444315411565870636400913667849976411335165862129743635316228000103146153655002394389057, 343877796551493368434092022742379899710855169303739431872221240765777004108934203664828003711414882128].map (PackedConvolution.unpack 71 55))

def trace53 : List (List ℕ) :=
  let packed := columns53.map (PackedConvolution.pack 71 277256)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 71 55 v packed)
    10 3 (OddPolynomialCertificate.xVec 55) ([119952204649067561914279855519337016319627412531990077158502779484653636419757462518375471751775432160, 609908364221590908027138330663376532040616991039734243968863388450337924815141138754289080484190069419, 519268519893526942987092724030429209373779396656371482225572578863608109373729684953307709715798040578, 467160930778297581414437496254538252156729945343655931519946155914790301641260940293617332944932035020, 53348290820455737132594870805910854460105622554874152621570030329203907995684335612346180229243465068].map (PackedConvolution.unpack 71 55))

set_option maxRecDepth 8192 in
theorem row53 : Irreducible (OddPolynomialCertificate.f 71 53) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 71 53 (by decide)
    [true, true, true, false, false, false, true] columns53 trace53 [(1, PackedConvolution.unpack 71 55 118893814488798483310990211568289362061020402315419493476856784937428152096954745062477919087932165)] (by decide +kernel)

def columns54 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 739 54 v (OddPolynomialCertificate.makeBase 739 54 [true, true, false, false, false, true, true, true, false, true])
  let first := DensePolynomial.one 56
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([41184385312030868766857482899907355313240792954465353091807487314784049921327229510995934578789221221078334866389665205542744264147494763313195840034224363208066, 3794731120779144418093072778827953538211311416164517064210154838901479624089534731850982650332253277963550831563698772342969834028489402838924881039073693517482, 23342372761008755294302551245790689350528863857834757956221092264364522476807397433529011128981293799410416255671901921616337296813206888751232039503150660804340, 25927144732855366237271715289822000329637788132092289594867877042365725996730825866870284458474232862023674964704714601809941712027637120133487465961333273944582, 42862007968969108606886015049179570509116871335731189781666843821602708524354853401577981378481696701930517555463867423686003655472328725065678936100206854911193].map (PackedConvolution.unpack 739 56))

def trace54 : List (List ℕ) :=
  let packed := columns54.map (PackedConvolution.pack 739 30582777)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 739 56 v packed)
    10 4 (OddPolynomialCertificate.xVec 56) ([21284919093124034080510707630236015731617965995721214786883508881005244711224165169098465319729628959359214197900870539122539915992066163107450916731894480043847, 11079828787527450743783166766855200101178978966553974695000011314278114920449786871403520299640823713454727716941055788699387430859391069573096772598066094874810, 18420160191432595648793305459013031028284008586934637976409871165877693818911669827531434850354698890319461933142983383830651176140780050573125236044604880224238, 40829391455379233764122552834061366887875265052815229088738764500031328962235066053505911471526573491534014529276624920070922902046760938147051649687648675524938, 40389223433495252842895339139734927967278140514515810948941936737204521439146792936861828002495410848010271482925251417492455533927869900634918437387542926529053].map (PackedConvolution.unpack 739 56))

set_option maxRecDepth 8192 in
theorem row54 : Irreducible (OddPolynomialCertificate.f 739 54) := by
  let : Fact (Nat.Prime 739) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 739 54 (by decide)
    [true, true, false, false, false, true, true, true, false, true] columns54 trace54 [(1, PackedConvolution.unpack 739 56 79132408760348260946553793506065012049317006141411385642550465466852169947804935932551554787027900931533719205549735348779141569904550809449311437515172543), (2, PackedConvolution.unpack 739 56 30185667622133825111481060383028622955425596767145369937909809776278224028824258521596238883321599547708107750190320078136979902200364955564311270430850662), (3, PackedConvolution.unpack 739 56 37987130724221267510193472081211429398468268757179245740192696906257757519692829443751812223174596073919394396863437876565650691500379838019186587429931197), (6, PackedConvolution.unpack 739 56 1497829496032591723524778551397689619578451497000373316138925805252666417722032166098378034867125410469904298746676895378491583218800679726921903468149542), (9, PackedConvolution.unpack 739 56 1015005302870599108911489079977682715344132375183891748208255459976122137566363230102045710631039414147573338474776788414054007576563068003525327730466664), (18, PackedConvolution.unpack 739 56 30805709043741435854576851127923400606316885413922356954340228114128323644098676230421887894342546519009723280060232632297333190157828452427547120103370710), (27, PackedConvolution.unpack 739 56 39895178816907245460117799047033935259966649021638702856767658988188837103769974075741564642252017137411507629584476411943784165679564960167051652452264895)] (by decide +kernel)

def columns55 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 71 55 v (OddPolynomialCertificate.makeBase 71 55 [true, true, true, false, false, false, true])
  let first := DensePolynomial.one 57
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([104100144110093479549600538145856148278882368323196440811237318789676607059325095871223739617175938443999, 794579518180711511185821516458522935741860201033926325540789473523198599825485157897878639635647916610503, 2108247450143795171707497976227025996688129542078361129460935374343912476018655977044400043273821413639028, 1401158642801796811592383216768493855600837525477500402024993862709342035474739106825220040883957187587199, 1099128249405546908873755013899583129860371928044847179091192006565252160563567134675849330987208144484071].map (PackedConvolution.unpack 71 57))

def trace55 : List (List ℕ) :=
  let packed := columns55.map (PackedConvolution.pack 71 287338)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 71 57 v packed)
    10 5 (OddPolynomialCertificate.xVec 57) ([536801599816885308918883914834472462290159802334427514671795033620628714330377072479798043705116885228757, 882572421569570092576339760017303720833316893918390030359429409674098823987928775232069227237334929639751, 311655923654374691301020799596150225034773469202892331644057794459431458110953372037697609527677445438386, 1072668847766467044547346297184136229349501050530798316394805161556605117758779607707340931863960707070218, 2394605997826723255159600719765720600422637620861518533050377324899891430033251602739722814097639384743950].map (PackedConvolution.unpack 71 57))

set_option maxRecDepth 8192 in
theorem row55 : Irreducible (OddPolynomialCertificate.f 71 55) := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 71 55 (by decide)
    [true, true, true, false, false, false, true] columns55 trace55 [(1, PackedConvolution.unpack 71 57 82372541539022371781101458749835276041625318215802626084638723421465725633272460365378331922865611502), (5, PackedConvolution.unpack 71 57 124921309476270677724292699732290908421756568475268328107343570472045998584670424772254894781079693910), (11, PackedConvolution.unpack 71 57 198400412862399532220696225404145764595028792854048889330744633744254255669682051543894936460877559804)] (by decide +kernel)

def columns56 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 353 56 v (OddPolynomialCertificate.makeBase 353 56 [true, false, false, false, false, true, true, false, true])
  let first := DensePolynomial.one 58
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([2244901108474826503005807714438391541385976350076661292356695894493800225039980891647435022669166431242396859868105076042339689356169797149037427101, 4006541799682959179719672439762508915182069507363450491770028467416278964439032967597278888879229497229308431165322274082434165099586132572838255518, 4232449668050121450071041043542626251118977744702534945139890175425847468829221254345898004302178820285868686783729599874497687577417561716349758945, 4574715871248677907119075983086682507227520211219073075183299394070339455116781854377462707026143450331526918725886687961055921845631440245898115681, 2307911784282924983280709849957773604343704547677027893394619244284633972595274587300441042900423002715272829393964003849223591492444726144722333211].map (PackedConvolution.unpack 353 58))

def trace56 : List (List ℕ) :=
  let packed := columns56.map (PackedConvolution.pack 353 7227323)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 353 58 v packed)
    10 6 (OddPolynomialCertificate.xVec 58) ([2607019752060974375717499681127862792704451450361676988251282263625081796044617531255737270469734264632259535733803672884364994523468761704883068511, 2222994805791969509096099908395215455421419787004987188727973896667996036074036776912113928447350319252451810441600721528069851491561056842933421468, 4711501413431944988916265747953449038506226453825214999164627364602489883513224443919876751508313887212477838343877632233291099532573119103195205216, 717720635763073349850670858976559872767190104685399930669380240064890920318758981386984216562819021992557110206876675320251140153020571965531983870, 5235070552036866972176693809000796579468184363999197419540454287415014978087389952272176414049708800794289439094156237592726542979310027315005748415].map (PackedConvolution.unpack 353 58))

set_option maxRecDepth 8192 in
theorem row56 : Irreducible (OddPolynomialCertificate.f 353 56) := by
  let : Fact (Nat.Prime 353) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 353 56 (by decide)
    [true, false, false, false, false, true, true, false, true] columns56 trace56 [(1, PackedConvolution.unpack 353 58 28979285698521086363127127504540633705658779350662313871348344899643734464371674323440683390780937480748603930351231170186135690445989449612112), (2, PackedConvolution.unpack 353 58 13083069895898804445638969767251804690844029524061635050637082137190720222097205800937276015168472894817798077569774159531549734225862104312617), (4, PackedConvolution.unpack 353 58 20112316907904540493730206275417842121274682001967149848842448124567954573692197149694598729765682222350538101019711439403198516184235606865602), (7, PackedConvolution.unpack 353 58 24364792288630703651930872793804282808280893192654177602755799924136130051229319883431095142765712523051944107642132166189531764435274920798039), (8, PackedConvolution.unpack 353 58 23926670549597872965557059206740294077191607637592092213888593860628923547712425478541051486543247991364440263348890474548271451150320469993424), (14, PackedConvolution.unpack 353 58 3977707046732182502475439049478349282859881643795093143019481006855243827759889674253464109739970957973635335939967101705170509945965276355404), (28, PackedConvolution.unpack 353 58 44702855367532104335474340746038906609391041519166670543579248132337150326706086251801062762377000047543467863946864714277068192166211930461057)] (by decide +kernel)

def columns57 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 59 57 v (OddPolynomialCertificate.makeBase 59 57 [true, true, false, true, true, true])
  let first := DensePolynomial.one 59
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([162227237606648636450916889900975859144099629073936969291448396082104084712855963640108506008050939184840, 90159973677737737630542793762395644467938453300205160378621772712667505634575526225843901543560099021121, 224425304500488308075894838497734892489452221295618199689840860754384662358479340596009722873800898075612, 55932418025148474813837017481424187815518592579137349014042334768204363869027254326491923318796525356742, 98907927400972755034024219877321567224018924165152797162212665891685147396083394351458575525182598196813].map (PackedConvolution.unpack 59 59))

def trace57 : List (List ℕ) :=
  let packed := columns57.map (PackedConvolution.pack 59 205380)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 59 59 v packed)
    10 7 (OddPolynomialCertificate.xVec 59) ([179087497364166113803943306940430463826893761363694882776864010468108736637359348502396235122749108623788, 87833189899902288396786077094646698152097312905409551469917640061731188958516824575974563079045575822540, 246107840871029295387285272477715927984408687428785669255498088842331572319203822214369027486882897466679, 160819010590759742420190032340994632755612271359067581737043005486369295296585169178858484828928371501532, 328698372907820647637426779215732623650359265131407098856917477870032453552355230603268828014704102065].map (PackedConvolution.unpack 59 59))

set_option maxRecDepth 8192 in
theorem row57 : Irreducible (OddPolynomialCertificate.f 59 57) := by
  let : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 59 57 (by decide)
    [true, true, false, true, true, true] columns57 trace57 [(1, PackedConvolution.unpack 59 59 17032815840062578813529726310804687427950209363654060216640379799957665008428706854592073909156114421), (3, PackedConvolution.unpack 59 59 75446620418842196719722129217277375508228332327325410860653489788573145007335254665099271083917206629), (19, PackedConvolution.unpack 59 59 62509124808788685876660917204478687302486011625528934006775788763968869655892717561967231020352551212)] (by decide +kernel)

def columns58 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 58 v (OddPolynomialCertificate.makeBase 2 58 [false, true])
  let first := DensePolynomial.one 60
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([1048576, 1099511627776, 576460752303423491, 576460752305520641, 576462951326679041].map (PackedConvolution.unpack 2 60))

def trace58 : List (List ℕ) :=
  let packed := columns58.map (PackedConvolution.pack 2 241)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 60 v packed)
    10 8 (OddPolynomialCertificate.xVec 60) ([576460752305520641, 268435456, 720575940379279361, 576460752303554561, 576460752303423497].map (PackedConvolution.unpack 2 60))

set_option maxRecDepth 8192 in
theorem row58 : Irreducible (OddPolynomialCertificate.f 2 58) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 58 (by decide)
    [false, true] columns58 trace58 [(1, PackedConvolution.unpack 2 60 96076792050570581), (2, PackedConvolution.unpack 2 60 224179181451331356), (29, PackedConvolution.unpack 2 60 115292150460684697)] (by decide +kernel)

def columns59 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 83 59 v (OddPolynomialCertificate.makeBase 83 59 [true, true, false, false, true, false, true])
  let first := DensePolynomial.one 61
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([414631092670519252857029778057169218195809400382951638224457730981795154282373916974071555915351663019788445753148765, 581179874529142899198237041446465260701885733284199879473518047918037865854048964550205170436647533120481788331761125, 11449514216793313692662798331385018362709155264200233783614088939675521900526877153053067878140891681031185881318731, 456041529875827558749015821635535923580060284284283277691555247049777535709419619230217788269946885395643886676572090, 605845657455609368156258464341099445226757747158281870308593380981600825000040874438535193156648394676564613663720122, 166554476837112541777483160260269127830197560234763896222180191459871221614465488588195672998452720551448390691904623].map (PackedConvolution.unpack 83 61))

def trace59 : List (List ℕ) :=
  let packed := columns59.map (PackedConvolution.pack 83 420230)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 83 61 v packed)
    10 9 (OddPolynomialCertificate.xVec 61) ([776060423880028225646215896597145694049508568691216613704866239003921837260759587202857701832903590432747611862598403, 539635408674192448641035394570066781363340952417049780451949005393556225165711172839222478464394570828362966793837550, 264976027092451220870836119576398762769071211636631521019010033804084029953851772607675889361539547391450576871745822, 704343066642865081323136302930329864691605341275766590099428154058889764251476383035478716913646963244015550029354485, 282222510873287561697445773246673531508286556755160118172602482612619899192560945961328621118801681556698113003140671].map (PackedConvolution.unpack 83 61))

set_option maxRecDepth 8192 in
theorem row59 : Irreducible (OddPolynomialCertificate.f 83 59) := by
  let : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 83 59 (by decide)
    [true, true, false, false, true, false, true] columns59 trace59 [(1, PackedConvolution.unpack 83 61 121832781901849435890070791554236762434964063700352341669617758572474439539342058416089349667465407668928462201917)] (by decide +kernel)

def columns60 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 60 v (OddPolynomialCertificate.makeBase 2 60 [false, true])
  let first := DensePolynomial.one 62
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([1048576, 1099511627776, 1152921504606846976, 2305843009214218241, 2305843558969507841, 2882303761517117441].map (PackedConvolution.unpack 2 62))

def trace60 : List (List ℕ) :=
  let packed := columns60.map (PackedConvolution.pack 2 249)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 62 v packed)
    10 0 (OddPolynomialCertificate.xVec 62) ([281474976710656, 2305983746702049281, 1152921504606846976, 2305843009213702145, 16384, 2305843009213693955].map (PackedConvolution.unpack 2 62))

set_option maxRecDepth 8192 in
theorem row60 : Irreducible (OddPolynomialCertificate.f 2 60) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 60 (by decide)
    [false, true] columns60 trace60 [(1, PackedConvolution.unpack 2 62 384307168202282325), (2, PackedConvolution.unpack 2 62 128102389400760775), (3, PackedConvolution.unpack 2 62 223434400117606003), (4, PackedConvolution.unpack 2 62 35183298379775), (5, PackedConvolution.unpack 2 62 1152921503533105152), (6, PackedConvolution.unpack 2 62 230584300921369395), (10, PackedConvolution.unpack 2 62 409098909233091749), (12, PackedConvolution.unpack 2 62 488982272381892297), (15, PackedConvolution.unpack 2 62 1124801467909119), (20, PackedConvolution.unpack 2 62 1152886321308467200), (30, PackedConvolution.unpack 2 62 922337203685477580)] (by decide +kernel)

def columns61 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 53 61 v (OddPolynomialCertificate.makeBase 53 61 [true, false, true, false, true, true])
  let first := DensePolynomial.one 63
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([2934546788247165955426147249073615391768592456339343718614448938421293575707229983651371829205896601536739588, 3088956281508198013370042599280015718147355407768697731191554945881435403653279912081020437016193097382250937, 4097187304534882725725136062271949975218786984231465028804816906719598082738254799223475655779792144440497363, 925529535540764221641431567014716079277974095536435791778859606306401508387446005907295455385711885393307595, 2386912840225714095183129884967237794732988114334566884457875038498988691540703464898746347720145763988258080, 3873287510450813233149147976273004177530398101260149834145633480126833346665904598958696449054338074127040061].map (PackedConvolution.unpack 53 63))

def trace61 : List (List ℕ) :=
  let packed := columns61.map (PackedConvolution.pack 53 176968)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 53 63 v packed)
    10 1 (OddPolynomialCertificate.xVec 63) ([687477890257625287056174165270916510588113005046046119406012408832796709139626964325387297744105409244084396, 3013302485724577436764920802190679011832652546802202619492413108213345993993177421969584216642108675702101961, 2000040157805756912121014614553339570394009743986695226587806848065552958211679171456317424300589739851723059, 1834533973069387464321483685521491260164314547596919711685742369808969628685525292675765164722823199799958826, 253908127541041328087760889264941610185651971112532885798749945475469154969182408646834320463114614238175652, 1201814802696627873567266860891730778801199634558061872691099729927217865397527924075997955774737978121033527].map (PackedConvolution.unpack 53 63))

set_option maxRecDepth 8192 in
theorem row61 : Irreducible (OddPolynomialCertificate.f 53 61) := by
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 53 61 (by decide)
    [true, false, true, false, true, true] columns61 trace61 [(1, PackedConvolution.unpack 53 63 1450338022057724631198562686166225371719714746004370447304314370196583922446485893204387157116541672243612)] (by decide +kernel)

def columns62 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 89 62 v (OddPolynomialCertificate.makeBase 89 62 [true, false, false, true, true, false, true])
  let first := DensePolynomial.one 64
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([3539296086524580955009079870820988218130128236090008553115292871136706942173026832995974844975757831634657045828957085927727, 41261069909175155273462583134721417411687047253496308128169392134527665144207729719236278967509921036520317934821221743926003, 5250022563096294715740474511189917945546981829504921593704329725261597355406654535036309874274568847809949329317126181275233, 7501115697779291785750954853551207029401342578095382363674640189031055751809103225577658932594622695729280719386170518034289, 33551922921748764647691696319587398044797486518075112271808702086279942251843665124344932118933203050692562251573026601136723, 34229044587614443234024032867896152824246499744284597309075793051311473416446450121150981613919678764889451354368634666210714].map (PackedConvolution.unpack 89 64))

def trace62 : List (List ℕ) :=
  let packed := columns62.map (PackedConvolution.pack 89 506945)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 89 64 v packed)
    10 2 (OddPolynomialCertificate.xVec 64) ([25492551036855291668828573823635198811111843387271148298311600033685511499042873462579458169697165177657233841832072324412197, 54592276234562989158980157473043327754511570805922301051978460380508112842342829450637472286401019657078700257400330647328765, 30089739087679473719846491817564655454124302618601155064394228449629102540249828939149624548623539195684142542257987469728860, 18364667653233387828018039987007421197791506426586449275828330832745199779611747608525104526736934955591000059794085576619801, 21469000299439001030199081037323192780187308535626267711003563630492976384271668544431139545153198999283002374982758124140147, 52324001571454942816966685960281148947989085373044460600013204257479229640874213881584570100951466588792447422941104714217906].map (PackedConvolution.unpack 89 64))

set_option maxRecDepth 8192 in
theorem row62 : Irreducible (OddPolynomialCertificate.f 89 62) := by
  let : Fact (Nat.Prime 89) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 89 62 (by decide)
    [true, false, false, true, true, false, true] columns62 trace62 [(1, PackedConvolution.unpack 89 64 4032365359833893406300448140362165561716570878813087193634593529480443512097775379532621787032471874016284141082149776280), (2, PackedConvolution.unpack 89 64 5930505476116275722838440704555340958847659964638780617481472871967577143885610908877630854172145901488830389217013432105), (31, PackedConvolution.unpack 89 64 5115779943563302777629761594846696561136974140004429848665376680814864688851112681161031296692001854349707467917972603889)] (by decide +kernel)

def columns63 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 719 63 v (OddPolynomialCertificate.makeBase 719 63 [true, true, true, true, false, false, true, true, false, true])
  let first := DensePolynomial.one 65
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([249907649408553424101267489526220643475625477945592746295462051301793245551309240058536905613357368989558562162563905142160182821249818690346324412063503249302214655229202530512945284052, 24639159243188138624519780902530745548401930122196078664725552258434848570503040892813789716718308339086222005563895735434034167662794378439221315568507542909522775367264559528455167797, 314575574811105154116126203507254791717246164656107099351937459423321731989786335734428986307154748844487892254130828014328847257921929199488556022560116541294776343565741722148109152609, 190912102125256570008502999169865110308430636976685686913932402964060413169589464286658175889515427813744843990868463523524573606965241828564007490460138575359719123275282049770592152582, 283170579111365636069342279022804109814797753201407995196927837164341731715441296319174003228677702183341958411696705552614070163184745719165241384844163961341396189511676394403748177689, 190298936968229318381294096461517502255636603410175893496990703151238120841203990341020604270620681895965224526531619191127753334844200457664933305595908651344764531752656240217255656235].map (PackedConvolution.unpack 719 65))

def trace63 : List (List ℕ) :=
  let packed := columns63.map (PackedConvolution.pack 719 33602466)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 719 65 v packed)
    10 3 (OddPolynomialCertificate.xVec 65) ([5016292091499332456187970475382013561105176419642805093297686903039501070790046185429077913800239735257598766613535449813541799719750915687248125365626731052342472638598630014438585362, 364718558252955854734317405404892209146725110704302439438055617542038913459952220512759812731454975510493469425187942726777242965619043598764689750809970554772023425236824892449022539003, 234707086362631006165275319394260520321687374105644865666872829920765085125556558041580521320987577109688153654233392003633698568315355535900731427222909257548405317034634512782151215297, 380420954548949206450524058999344940244386445309806874549222278928891159466168875784728139818804845393627746118801359859139493691783845440725839020195440166066175400278653390251228840256, 44578725824729865758019874655417611596514779033051853304494315796756706940101277226823203629223586776714889951694853097645195486107418224563901153052933879437435490250380747730618706010, 194268068781022451600409204698291049422209083289247011188650702505835013489153911465380596467695845263374158836984946144083521999775920882254962914026897154339359084954051248849309051204].map (PackedConvolution.unpack 719 65))

set_option maxRecDepth 8192 in
theorem row63 : Irreducible (OddPolynomialCertificate.f 719 63) := by
  let : Fact (Nat.Prime 719) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 719 63 (by decide)
    [true, true, true, true, false, false, true, true, false, true] columns63 trace63 [(1, PackedConvolution.unpack 719 65 291678952360172269861306116481398198431011330504390978856951196776367016457365525092193784884740736463108572222294945263156710299073819246007687120249594126098636672747116455074338), (3, PackedConvolution.unpack 719 65 524768081234496278378663475193362041346212249723152731032921781272096157889456842758541187527489503536707471853537419228723603471765083645140782074582529527266167706905912367474279), (7, PackedConvolution.unpack 719 65 47994520689178507479521551134374391802547063328338814110824626406862072138632324139738696115495712161073799857441684737178586332837002721907158002155720974041982366858477182624804), (9, PackedConvolution.unpack 719 65 272762544208682075075477699105643535620646320577979885261189024173949567860930616456918781677720133265954564930806965715334772771521921729958885048623928563746122257070719894816084), (21, PackedConvolution.unpack 719 65 897534258707996029458643705981696087949301936300664627901640937257170586520276819594872043817948670274457695666098435970543464076248671233778598646860355201468895137848100837459532)] (by decide +kernel)

def columns64 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 113 64 v (OddPolynomialCertificate.makeBase 113 64 [true, false, false, false, true, true, true])
  let first := DensePolynomial.one 66
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([2067350505614295065193243192799769139277826964404332137796650753418993247171250834264414459100852146488241174255269732087904778073618500, 506275918486979196030513969360960188690681943779304951176154626221115184471158190170791008310967869554554503736565918814802568593690480, 3155915026199696598176846004952806580582129763214126764729543311610682110258152583090080442036175992126908924443932673011185466017105569, 1170053237139187457187144657789188669857634711734842361672256825324621959267442688251138445092250931443502114298366082243085083334883598, 171599244067917161965776538221189840067249238714980312523476680356856844577593207234400818109507035542289317039272960413736768102523955, 2108191866936285293397561132578538673944112690781046755308046732614581019203514771450764721645804038245947234737033562908371268471438648].map (PackedConvolution.unpack 113 66))

def trace64 : List (List ℕ) :=
  let packed := columns64.map (PackedConvolution.pack 113 842755)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 113 66 v packed)
    10 4 (OddPolynomialCertificate.xVec 66) ([66135176130785010316766655333534448372100622908123537734746101463392761335061223810292884574776529491995241040152694771929779425370512, 3142647338688035427031354891500712671313711628977575326314380644246537392080468268800961004714239113347776202428780867104827656402389327, 2212004855832153151597445871350837907265148006951853355509839169653763730657987301823116891575918822286293475169471854658242708294930928, 2390462144705408006842976388862664818245636696235219007776320582085889006590305727449014841769514459147328020292989359050800692538402195, 2416701745803738850116775958505008083817315534062596953522632692885310260353755335600146187561174816053209165439520613027274286645094196, 21690785356415815187719479829279571830312121124472475337969274623979245117201609612327501983271557613923294532706375625537811219430867].map (PackedConvolution.unpack 113 66))

set_option maxRecDepth 8192 in
theorem row64 : Irreducible (OddPolynomialCertificate.f 113 64) := by
  let : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 113 64 (by decide)
    [true, false, false, false, true, true, true] columns64 trace64 [(1, PackedConvolution.unpack 113 66 32048998469660364500703565696454277822083643429381008158880888610004568456981247441755998794945669556979239981218823633937837176778), (2, PackedConvolution.unpack 113 66 180250168675003211189110892507841329060795481418411006473101206191824958315936029377828435651188227166459911093707086333540416678698), (4, PackedConvolution.unpack 113 66 207598685778965426661602039632005632059823866136026117613193100934954730281653674840431339507888928577906054448423115394613952655786), (8, PackedConvolution.unpack 113 66 158741090041833805737089887562319495108074091327172695097229269380839616076330013762777252489117536158051568659610141898993348448244), (16, PackedConvolution.unpack 113 66 38045532147059897336484258488687330828598850142335144804970139369939364025293855229088080852479175543379059393419381272675435741532), (32, PackedConvolution.unpack 113 66 86124949655815903836867662892051913661029400793304181710835697592089533108711812393385668546623318665355556699018410100897392829515)] (by decide +kernel)

def columns65 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 97 65 v (OddPolynomialCertificate.makeBase 97 65 [true, false, false, false, false, true, true])
  let first := DensePolynomial.one 67
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([10889554896458456421527989765653037744132945531607486019082821610594964208418082233588224655849761611978163409003782739081257130644131, 6199426175893922305345098111921774750810028385034433916195479377350413709545227376482413331562836061873982936006636161292169038212254, 684485296717685169034441839732916626363601853520520226900427958314796651016091455977547799303915475981221528025726232628330552331813, 8882781847179096411843655633465690443308859035401062933394900204429416350091704652582366114341415272152723188702307847101817825114720, 2584746862969645287732986559004643904556470830304304962808950650417503329635341769980184386858917684882552712058439455697630818434209, 11708159278458472685703684505985642478086329356053700876727350669409457463815302597357650745169124605562124055311019219493616919350212].map (PackedConvolution.unpack 97 67))

def trace65 : List (List ℕ) :=
  let packed := columns65.map (PackedConvolution.pack 97 630404)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 97 67 v packed)
    10 5 (OddPolynomialCertificate.xVec 67) ([1280451576399228355608910924584910836826108605473963511814077766873395216779279375029020495083789179421933233023317536169365889203424, 9634412657718433308531957143136874993239772517834070631365080960130779657722797060585959069816643952368340582893537436731330364627714, 151740520842342718153012859295014392097063066531369802284052983246962164284257062067381540668415030249947441827569078942934190886784, 9252418877764439872052959738247764267362921626117565863917721619932727896258728743876330718033280660114958670448516686098434795936099, 3674685649289405552124085489565130392648248295905878097372854687025019197556528803435342322996675176964839032105401982379677502695487, 12586535538845339909313943388974859857432248128103540670420641742698375042644390168525348793218156558450498091480671825885987272316485].map (PackedConvolution.unpack 97 67))

set_option maxRecDepth 8192 in
theorem row65 : Irreducible (OddPolynomialCertificate.f 97 65) := by
  let : Fact (Nat.Prime 97) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 97 65 (by decide)
    [true, false, false, false, false, true, true] columns65 trace65 [(1, PackedConvolution.unpack 97 67 1352218286374276898886505825420843453506660000305883275356260663921679095665720536548932245192116264295649444442580261038393877592), (5, PackedConvolution.unpack 97 67 622961211588073580448713522694601481523874286727201480106503938182718329978985591240352663345502379006448929633794283708873411588), (13, PackedConvolution.unpack 97 67 952803937145939877234060148191214851446779747198854587514729617013692586770809488687685825495871567220265644234655819216111756771)] (by decide +kernel)

def columns66 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 66 v (OddPolynomialCertificate.makeBase 2 66 [false, true])
  let first := DensePolynomial.one 68
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([1048576, 1099511627776, 1152921504606846976, 147573952589676421121, 147573952598266347521, 147582959788931153921].map (PackedConvolution.unpack 2 68))

def trace66 : List (List ℕ) :=
  let packed := columns66.map (PackedConvolution.pack 2 273)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 68 v packed)
    10 6 (OddPolynomialCertificate.xVec 68) ([147573952589676937217, 67108864, 147573952589709967361, 64, 147574093327164768257, 4194304].map (PackedConvolution.unpack 2 68))

set_option maxRecDepth 8192 in
theorem row66 : Irreducible (OddPolynomialCertificate.f 2 66) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 66 (by decide)
    [false, true] columns66 trace66 [(1, PackedConvolution.unpack 2 68 24595658764946068821), (2, PackedConvolution.unpack 2 68 8198552921648689607), (3, PackedConvolution.unpack 2 68 52051277851397494482), (6, PackedConvolution.unpack 2 68 52084924443415204562), (11, PackedConvolution.unpack 2 68 29630990480063220889), (22, PackedConvolution.unpack 2 68 49984725876040083786), (33, PackedConvolution.unpack 2 68 29514790517935282585)] (by decide +kernel)

def columns67 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 311 67 v (OddPolynomialCertificate.makeBase 311 67 [true, true, true, false, true, true, false, false, true])
  let first := DensePolynomial.one 69
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([9014945189878679513949746568265052386762897683018690190971749530978103261654710723942198931614822219229913081075944769095812510590432173276238320477513904323116467127116296, 1098723512631788058947982408913565414585530818753176588620149426686611682629564061199308218493738734889268518598965992964754786989844881384404489782507554566781441513129559, 5585411944757293870954567520648304610897008767128440690624978086910644471546501365872833056850302167372001579014074846654604973182729035195381082108457625080514161494567103, 7183796185412111414861068689659726417490127234618511226119180757581821191404755199410380694199119590397655287449248202806574028495323432155050453869500097990302499641133873, 5234255504922036216749541745825756261690319255657698785512824672655447061901936103189260933605383731259141759949498684215420236425909022543606979270113234033663039438147156, 7671418239835404117910154091874929740300934491932785333300852350472829769938413616267264092149489322674763871312943675298679617065642176428851719215673558280094636838699604].map (PackedConvolution.unpack 311 69))

def trace67 : List (List ℕ) :=
  let packed := columns67.map (PackedConvolution.pack 311 6673750)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 311 69 v packed)
    10 7 (OddPolynomialCertificate.xVec 69) ([9652832970281910976889057587974892229457886851281617038193517902678838381754709855323639948111949024219456343255496157637332322256353423811284317290967689703877654207298386, 757936363847548421396559342818284425801507695425819670486906315555730946205640757671906022472459426759097390613370860868718854326355808238265463655146270909157393899182941, 4340461799365519443961156205626644282639494609562940532502678241016361926507917635232156849296582550716982700085367943954914586753237042076867236794902220019720041795879867, 1082004964741214155907056847582740237274115557975872189066555205673820301971812556181740570056110511547896596461690682082304135904999516517613450266041215260608768450051904, 6998079105749814968479020971290069612666899178942834845188127266590890756553671083948610678658360382834418319190590496033874762330780109946264846430816101069001093073225907, 2191574679436094124941798874302580972912090494429026272043975016501416860227844889344565507692244744965029879728880319944230363515649275371392896889092909443714161437089407].map (PackedConvolution.unpack 311 69))

set_option maxRecDepth 8192 in
theorem row67 : Irreducible (OddPolynomialCertificate.f 311 67) := by
  let : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 311 67 (by decide)
    [true, true, true, false, true, true, false, false, true] columns67 trace67 [(1, PackedConvolution.unpack 311 69 1557020080388260546696594520261273824196369747536744636150163001727517073872689675520561320924275912837501567712476023752302045369815198593406541832603838925631341814)] (by decide +kernel)

def columns68 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 191 68 v (OddPolynomialCertificate.makeBase 191 68 [true, true, true, true, true, true, false, true])
  let first := DensePolynomial.one 70
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([297277319857243129337198003954480911427953850692285125495234778984670418402984886711180271711830534064932303010431705053259272896591887223716698170099157908683, 4062968328396781267921123966457900395693785184211595193297931543205547967977472644261908241453333251448796354199674035573210731027160639625429572612602965603215, 3077626526129895179701733342936104723931463059674400972726515080693602784953256319393332501861897641775011626494856581739098113901305208745812732329455038251266, 1449104816946758492068576735729493331088498980155766195111138561566470820487325714178827762911136427293581896704644155993725879496646359845317544218801305922859, 4443897345941470236974793985003149179847607611424210045685781965573961259474229369101687167628394886709461781312994717074192888621014930542495927394267084887622, 1828655199127098364364506583734154354230285253329075034116364377204856080653800002983279950805874412539347136086463706045185189399412730530546147142933307494782].map (PackedConvolution.unpack 191 70))

def trace68 : List (List ℕ) :=
  let packed := columns68.map (PackedConvolution.pack 191 2553671)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 191 70 v packed)
    10 8 (OddPolynomialCertificate.xVec 70) ([3254221402797464783192949950398344657771954079420495049879533236180484151316987293141995310435100489082452764329079221901374945228008184828684281964367693541358, 3527732686986178562609906991576632902097588753259229320304923311900122516892894839299008720801715121206780238152481973522991855964442125567244472559768439526588, 3819553000768278729786546915949725624410535998679582835953209017318883306425949626735501632184639341238188896052524585034047791811118499580753742505823414502577, 4044611879487940695973719780951734521257784417827327392028197855782852326820517143668126682712218555857531428953061706707769917499936810242722872135824445775526, 102560691241246781553087685028155011002104098961937193463464206995262670898773497489707550619175565813216459286582280066557051197136483543460211431850593324768, 4244650018457989509503615847694428958796433923618355051947316728633601671166880663250652137601440002273508737667896896555692220045004946168887470518914669222155].map (PackedConvolution.unpack 191 70))

set_option maxRecDepth 8192 in
theorem row68 : Irreducible (OddPolynomialCertificate.f 191 68) := by
  let : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 191 68 (by decide)
    [true, true, true, true, true, true, false, true] columns68 trace68 [(1, PackedConvolution.unpack 191 70 61224919983715082160057034861527548875038585403533860764661669697640075734984305826813322784246297803907084922812457221073142761043559389403532625743837841), (2, PackedConvolution.unpack 191 70 70809771520461756417922344380295145367920681659511277152112021366002023360891119159218918790672948557557512934064082064655712919416119799490915626128644060), (4, PackedConvolution.unpack 191 70 116876134342355241015559355758388235486315209661676009955839787988861169250328353147080391027747870963799923623858480895833045336297080642208412363935204559), (17, PackedConvolution.unpack 191 70 76097658547145453503558382873028868598203386536704696288119474572443213527700941789862917241236435161712830982136340229593921902172394297885944598129573385), (34, PackedConvolution.unpack 191 70 14556388596556509521439064311393012657803041560007649322977596442696093675733065723719087213851758671199098808339621027427275292666576997525504944341090081)] (by decide +kernel)

def columns69 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 293 69 v (OddPolynomialCertificate.makeBase 293 69 [true, false, true, false, false, true, false, false, true])
  let first := DensePolynomial.one 71
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([4730488198165212837047560996206326377770818864604329051649875033409958946324432950533194116415975152655048389068342569436108305765574761037153075834333920121149830869233134286, 2866230825967977139084038900348041323152486091076489590409915001951292895145417088599902960577587121710599920892478251705889964266488509015584911324621665024071761790991347392, 3003115878363738845941033277461261798884364692552295790250647685774715566806847108770370365993788160014686454014214369931114472386970631442595803969880943638070225573128602245, 10303558462973394112342744318687216697942895895137673896811876773465496749636948070830809879314984155781035957687139784445420210098965733533870632067760259647628877392419839555, 994822158209289398862201123598511275277713770839431999776824088608948114093271605719984959871303343710822920896332959086247197081607556940099850352307792023665676329634999664, 6349422750906252091514545326665495517198650453542288129732544707748993000601360683971613163385350222793659552583698895679952648836049449155193570383859256838062124653905501649, 13774228572389055425711631378119491847571775174052273812508452978894813851948912772981935098682369279872133752155057523350612088521852907818863260170470918344683638010671115560].map (PackedConvolution.unpack 293 71))

def trace69 : List (List ℕ) :=
  let packed := columns69.map (PackedConvolution.pack 293 6095280)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 293 71 v packed)
    10 9 (OddPolynomialCertificate.xVec 71) ([1945059801173207442376869523946497578249760155809745572009732140280820608630325415605786722738264234230464727705405177692896187131052915192287027789289175113764350487649279469, 2750677501780476975280270785069989687388828750910276400301492311099055530360624017562191654381567386447389211359713896096651952396793944951473210361689629971128676666062859084, 7049570654795116335120779335242809341395037108341957923081392220356869207226485327384468380161697995537409563304205988195094102003680071871509733387151668427388605601962695046, 7339790288919503557397840168323281565351326979003411169967382956387974952083091204587682719058999865423477320051980093094249102751705126874032846114838770473291764696599112232, 5136877804087360955669402254702960514500334123825822337683371501583626891506963990802267398874621802167111950227103409514503543183917524666037688620513102798176465323941177947, 8602625658119278274525850879052809862166609565006899140357866067274356758305889944643799730527626917138024555836097008243584805474712008925198957018328903863499159824043124490].map (PackedConvolution.unpack 293 71))

set_option maxRecDepth 8192 in
theorem row69 : Irreducible (OddPolynomialCertificate.f 293 69) := by
  let : Fact (Nat.Prime 293) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 293 69 (by decide)
    [true, false, true, false, false, true, false, false, true] columns69 trace69 [(1, PackedConvolution.unpack 293 71 65234470551899076873757702996657737997203092012726673568162409582635363782125897429876836713254674395902931674588581726860669305975457376164759252793099516049824953154503), (3, PackedConvolution.unpack 293 71 14055765662616009220621904561917755773744813636891281636060238693003701533790752703123661093079848876250702239528524643939227412906881336542184332981085028873142257302923), (23, PackedConvolution.unpack 293 71 23186445687499188913000961375213969654781058297576470012239633582573049987534309832952482214007039020236611982206936599181488064605708935010241598700027931506315652141210)] (by decide +kernel)

def columns70 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 83 70 v (OddPolynomialCertificate.makeBase 83 70 [true, true, false, false, true, false, true])
  let first := DensePolynomial.one 72
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([1344460112327678033138864528665098890238335831723606278420302809167210112957398990270315802499331717795966082411821756675998152650877347328, 262203014137119639258397503982554538035316492087285452165127770515518053235555401184160374646412399302282075395529053382532973037704239999, 974374389313188924874956461453738142580484197557224257147292660470568125285341776275164686654374024503366400418290148435288495564479435366, 1034894192312202900448124862046934946116977708536992588723815160336518728243037193479843607704248203890677727629333181800387617824602470912, 763905440765005694295437095899247247456558003438475972752388295879313310550601688199941593507927131752090762367206359949356900104416620959, 1208476846819462444033192912659615217709836552474425228443139611093256922476610798652608598141217127623664970612653819074253202943717611274, 1018314756865851988676632192123388356186099644847523419971496976467207560897525086924338353074786169051373451156698103092428797363595944896].map (PackedConvolution.unpack 83 72))

def trace70 : List (List ℕ) :=
  let packed := columns70.map (PackedConvolution.pack 83 496009)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 83 72 v packed)
    10 0 (OddPolynomialCertificate.xVec 72) ([950292538841726501320392254297798233107923941844658726057898953896748288833557963086815900445909893530863070370114619862104391744607729094, 1155291183874207282867945159049769471288728259018408212436047630289646752495304673276405245140815176419607705720632094154028900491494964182, 865762303161413243794557089677034884200590290714008050247925801572666786691739288860573200788351994821177676806745247889055180778172275650, 789050897018880454430398603442666376580060139618787587643060517898734883481513469244506079243868402958745812082274611889466382766455287162, 74232998957098159397727298809752612786649747593325058512053758130396827944772148082519215646768557529760431914399797437730526498855858262, 1324597453639254579151030523428450344669940428716930961383231337456769590033284466528819812296903382233540638598132867619668790655387768522, 625876880699243558476836932708157152118908717360548531862981567529409505813025703546073601053193939266549220434359118958714825650584083597].map (PackedConvolution.unpack 83 72))

set_option maxRecDepth 8192 in
theorem row70 : Irreducible (OddPolynomialCertificate.f 83 70) := by
  let : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 83 70 (by decide)
    [true, true, false, false, true, false, true] columns70 trace70 [(1, PackedConvolution.unpack 83 72 77797084316993231501414590434122100966106308151549620547458406814559387837195437622128178248460030023511626607233020481440211636761550), (2, PackedConvolution.unpack 83 72 213645778991562095053767874119631695988338237132522891055911221367574790773227619604757678536622204224424879883405850572127625620677001), (5, PackedConvolution.unpack 83 72 134832309297717238435984043113443678823545208776711694348053416398702917433178179968747266385644330032465219889053386583845219148286601), (7, PackedConvolution.unpack 83 72 167375666101041792900764757404365259530862204945578225216250543123805966445208115706333027866245693096332174860284254404605452823951140), (10, PackedConvolution.unpack 83 72 166098362303086877307321766225832224706005442412866329527495686996380274992144137388038696817092922604598445960122417115156716637267367), (14, PackedConvolution.unpack 83 72 48065616845304134059807672432574758764475396151775312763472783993594082654229580585104526903352382079811571787148262740305453700122725), (35, PackedConvolution.unpack 83 72 35883010804366986165146970625140388209721494312763156846884822393831251362745429349073424331128093277750712558830556376064662287527325)] (by decide +kernel)

def columns71 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 521 71 v (OddPolynomialCertificate.makeBase 521 71 [true, false, false, true, false, false, false, false, false, true])
  let first := DensePolynomial.one 73
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([762091829635246584591830508960261858638954874502497540676118096635903153140238694081866314058928268092906189349770631030286922267676098026186133647993104240346970518878379188175989194896034972521956, 1201589655232742029005874698407142580226485057093260490771538898609323329024357584103090285993641209390394127687887887362954826073639801042176595346324539365352201537046146174651443369100026063188437, 1253376975060792773686988902964463021333067660091528275586056169808242938264331421188797479228331138775167362344673492144890873362989509831795026268329898134421615119645200141919969086161702179055236, 1538094243579361578016290977121463324678287348403849100731281695686141432595782368603893328466033764085968551163704987216973298857607474001670768500850450897425376454139571324303949306682436078854557, 1137760439984429344504874513077360076236849009666895899810984260011731691218144704264695891820458792164948724204754896771827213917845101296553328839404212729136770395612289694239591319757983032201315, 2023937499074972225212382605661247698622965466924145750535179813770346077514812562038578976115625885771483373055702932004031206994354971401853013774547778986095412700406269097654045417741188894982840, 1919373691445059904163987721233018077654208262769251911885620878731926207264547632282476937075231898502950997477036578836714135049659739865117756091618677731207884260358633010440213744990622993043713].map (PackedConvolution.unpack 521 73))

def trace71 : List (List ℕ) :=
  let packed := columns71.map (PackedConvolution.pack 521 19815194)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 521 73 v packed)
    10 1 (OddPolynomialCertificate.xVec 73) ([1107064520926070081098129174708373655876399539408553912013736082768527269018206949202800429245804567203775274404650641864762823333560469075268461757873876704159574649336781903504071209335956396403916, 585929159617685243190845674042797926897770409902630215009984159327886807921736996229678995290980843293587292200337185751775416556947703927240580736857472365406018320092734881929473391518112076414198, 1378032513235481134025869257261226325919656430593153652153144115037662408760516324778725825296187069800949209385265200801680713220803388663983881937833774193782339462834084019310210615623169155326678, 1929241155819813083540546281384322680187728233453566283531215789626743879170112067774284569359767169527246305595945513913498328785493912127672121322051026266266232961601194289211417686894459041244235, 1778739284036121389220588419422832636679085996643017344835076132004315267357852503099694084936238180767547393240393766856991828488958549500397185532909033875386070403107873128502654890888560870269838, 961909857494378788247064986002645598646319443346235418738817233964400906793361047504088947596176015008136787521140683654097744116692078304854021245634140794783629979730173520438625467538767893137598, 10526537013208619381742146169850892964201766863010723899791789842599988885985318813213817001863819325449360890788394101186424454175348176205022774694960084900004180868954267867141095366713418552877].map (PackedConvolution.unpack 521 73))

set_option maxRecDepth 8192 in
theorem row71 : Irreducible (OddPolynomialCertificate.f 521 71) := by
  let : Fact (Nat.Prime 521) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 521 71 (by decide)
    [true, false, false, true, false, false, false, false, false, true] columns71 trace71 [(1, PackedConvolution.unpack 521 73 3572752633633279947805128827480056700238490840495825370419662462080722179123436724018184563472583035236770984683234272053882440238275178503155766098659152239280023595357330179983443561896185681)] (by decide +kernel)

def columns72 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 647 72 v (OddPolynomialCertificate.makeBase 647 72 [true, true, true, false, false, false, false, true, false, true])
  let first := DensePolynomial.one 74
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([9358810957817610624321656081721269342236322276213484147899234344142910534888822421570275001059698247411630774032911249787598908804162616011436072914827640928309232000550134503668312104935017081617258835219399, 8749401613136682173719939079344631439995767084405753423426453859505409438124789530638670259540410871558165682167425013820044073784259732393491275199413732781794353098228482687856909784978275770521962859364800, 9547844022937135193799731914454299062272176548638982273296262629127710437612124634654725466130430790721195948261414107662385196738621253131092795014684205522025749422587049536995663145040273310984794688480900, 3842964792808294433450591065526233342488439956687558290041031000943587977644344185589793405709271989362996086660086395254611615034085617346664461346526732376071657913091311275410268114236678813263222860476577, 8100528971565498693021266833553456641679697955305792318915777088423861315900894615778376332573396095843111478159621056615008477285700468475851430161864787765034671742893123953549619290631980859206601318659388, 464338229974225761757274352365911544555314512023039695591918727279867845810371395528300950101833321651254792352744927379551067677831176772395370639523607003992408992018093570190391283792911246479578370590639, 8535889388708162006744952095906753902666204347809617012675272700062566044181030074853549133249236661963653931394640461372962431960150750143076545328978220028388747798640369423909478510462064460313502695376870].map (PackedConvolution.unpack 647 74))

def trace72 : List (List ℕ) :=
  let packed := columns72.map (PackedConvolution.pack 647 30977067)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 647 74 v packed)
    10 2 (OddPolynomialCertificate.xVec 74) ([2803220756014684345376691914971407620786938755279847608563792800534825814650589680511850322746528764772206355722771234786957495004687609568813576868920890049452275156658612420930255922641041377190344075241010, 9503897247753572375087842513608176829791168188679274998304190499165116275422380478805408362507714686602246618668773590667915951673310473819871209094332451569283218474530172237359335312477409757663002686047061, 1146659180114087310089950428032663487736380765275278334992236778618755668454169057447974830990757588974894811267754053399527629034933756457502248150862172479481234613225272980983709668519198525393712008612428, 4741895323472537262837348466109248845357415223392403053607997557831486604835840263887278870492495185254924335753175821338687746146428610144714345526880574495028587359591440149555085951472859637415874656098734, 3698870041365325437777989397754942536517459737155010740899620393678168459638677284382919143211372528593110314161913035497999221812338942982428348040295156024912035058719300951392041533956299523581520239057820, 9803832397446233814675421317725127740531237804283638100662789529359810840886463188174174251088455241617501820806794636750044629579016284297081007406941736358236947862557693817539092768512000411518039213124693, 8273602444589588881370793483559885585334593038029173744989005532677155079645596665382686107771652212844432754860368836571861469114877418210612888689790270098124883945154475298497027512675659321793986210492506].map (PackedConvolution.unpack 647 74))

set_option maxRecDepth 8192 in
theorem row72 : Irreducible (OddPolynomialCertificate.f 647 72) := by
  let : Fact (Nat.Prime 647) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 647 72 (by decide)
    [true, true, true, false, false, false, false, true, false, true] columns72 trace72 [(1, PackedConvolution.unpack 647 74 16848177389696286279280696656663197137346428218373121908211357450636807006898541559372242928743800929845061903695231713550155227571558766975315825243339710353808689950895105937749546656947248843177539417), (2, PackedConvolution.unpack 647 74 6723555408181222192534549013017608636797843280590399108108560307263282514129120846044531600455005634655155653287612026972649747118639838657401512701660473180241885488175766163784277699647049958267402222), (3, PackedConvolution.unpack 647 74 5897858143643043990891479580398355011497656694310042389920794666653157937924112456909965316237077550135998741551966722762878179921596934519334920120352124357740911387593023461194259476769402729441132200), (4, PackedConvolution.unpack 647 74 22376863645923980710622210432103707900938810170919558538799877026860354080801375792817714375997584995851748758013828441481023070454952098704103821194754023161401466106282031150123166033018075149342851875), (6, PackedConvolution.unpack 647 74 5745197580564040713245548111720840589493003046467470072943074756824453041266142827713636524537681714420389686138770346662143417852029256205475924842358436289006150601690999892134680545371211829421504047), (8, PackedConvolution.unpack 647 74 19762539116624262774957109062129536883019968690466674540139746777496401433923773524682306362057058349689625688924467607334038472636779382258998989428290982186259647705139827959616978293472544886536214769), (9, PackedConvolution.unpack 647 74 18701770496908369083378180581188292886826501076578967683011939432109569584867990341935944295789340897227017018019490954530485283419880624399503245203165875037424594208915486116441739689761821041295459768), (12, PackedConvolution.unpack 647 74 19646297900094580006004225792959564066750259092144593751658404843732099893820196960483078686709913326262984454618004953117378879030133069049414647320965287194426673624357360824053180368653566401959718709), (18, PackedConvolution.unpack 647 74 15402468248644030740125753252193516755008690567924614931725074687872332524783122011262651818400181239875380815858298207735716911905904732950965607602442152146602104856941240796294696474182172309590723896), (24, PackedConvolution.unpack 647 74 9621867742009979754996623961613841058219944180109182251773011280173259520835606536439919794183269127111703444660967769527578169540740324770066963052671957662299645637599077258617464349934827205931604460), (36, PackedConvolution.unpack 647 74 6922570009341265567010237527879401367116793411729148116725632749390944010182871461640804631429312473509917248831375778856116945986193311126405752826500899993167176594240773497910972503019475164275100959)] (by decide +kernel)

def columns73 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 353 73 v (OddPolynomialCertificate.makeBase 353 73 [true, false, false, false, false, true, true, false, true])
  let first := DensePolynomial.one 75
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([46425012525530055046475773984135837067140715190205490590899820951494500227823539202091228871615394562657139941150728267463557583105707467573406731231668304221974483004770568685856271220873129, 29250005601526282249659757151029530245648782259757971254875593875865690803070177889183507323618767735112246016324834857415985720622858053489880968123167636546357309077157751482065332452512225, 118474914400994563971681968482978507912266724340347774770945347500374148571640937692315739833115162454211589060821012436188249838167191071798337694614050138139140223203191651109845877555917576, 19450667607370408512994398868903813257153387064797213771176688798556787244907130954637183237411917519070502761836431363890453547604427524019884427237722399508252970763845192953508867840592771, 103590542733824286877619895104080065033271197921614120642241826379796298297673778814717504405823586447016515358742296586436919612137847618033037908573697204511969579818934139064662658907874534, 41628838391442093605132877266499193235962865843192639459798091397953787560220968437950631532062228531123922216009011520177298708273550950565835390396677121471202373076356733816582015245373671, 82663379575048969611510221969617967397885980555985384386403316294288717179564072233234592368682033072639883848665481416302763566172723939197060788339101802238424993611209442633716033641455141].map (PackedConvolution.unpack 353 75))

def trace73 : List (List ℕ) :=
  let packed := columns73.map (PackedConvolution.pack 353 9345676)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 353 75 v packed)
    10 3 (OddPolynomialCertificate.xVec 75) ([64505484953287568127933873065372244946256302868607165282875984230536253099549739626786243388134427602133464573669361646943410610119110074097166529847786756395609613456390269333506199679156005, 15572718983971160457022271479283323746227875269020546410155373957489457637016042524434601392149440699467553533564305103981269829406098048727573005539726885719306375239929061307149576102969033, 95488881303129356019278632793226784676351742649522163112385038005272657077414932654253395169935242909391832852367789274356584416108542166050284245989836051661150807918693400862915834376322435, 71438869007641163431580527062272626652597026665220114807238046724034488440452187882481608216418684187246464361621931128019553328623203336394618209854226382101977702037812616889720446495089156, 15861126118577705711380392990402270039878764262874664618989019557544043326939153807801662823158795809498320781966670329537614462610462978699060244668437486392817790509384035134580432784308004, 195468887055381812320794010273954150269601079832754132167761626678508253909734428546455320737944722259569574074555075054003685819823172654373674235885255762691677592982497603081398032719559, 45962303328055056733519450693858151354833142198015378268746213299093341477313635919969036750730480960832917137446353546039639363967474573928834726559433113310048923756107114896557956507417671].map (PackedConvolution.unpack 353 75))

set_option maxRecDepth 8192 in
theorem row73 : Irreducible (OddPolynomialCertificate.f 353 73) := by
  let : Fact (Nat.Prime 353) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 353 73 (by decide)
    [true, false, false, false, false, true, true, false, true] columns73 trace73 [(1, PackedConvolution.unpack 353 75 21894122779872906682771587213514858896090396758590937175916898489300080625993706662750357616736403254904555513003484885402517493272542559223242343756908564845386595738206217461593998311)] (by decide +kernel)

def columns74 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 151 74 v (OddPolynomialCertificate.makeBase 151 74 [true, true, true, false, true, false, false, true])
  let first := DensePolynomial.one 76
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([1609065578315503738386436123295210294387250149045628307419001174108991591321272847252368737446385306124252439855908197656849316774020071138901004429883609716650967939, 1472753460813017421526093157941461098315830859856602894046051108102253201187341767898240531492787821042057980929372238386677334225576877511467399509857748107450762392, 1004933989033892153274382311468075901365582453587008869705829032952398172130693228325816682510816487115249136446381486359098661840566577519468586659379523484384372137, 1546367013547373528758202666360408277573747896788317518208405987057556691772185794898553338080044120539656851846131872164242526038543783501179315364683250889285459936, 918797313391590158067248225207261531596431428013463130593271545761804210200366955730500647188099703225344333738082085009223186858086187075464679609680636340830450338, 2750015620966856809317770991409951404990092400066590606198074404248150746776457604781721883079955888191204213655188001364682298806301796571744749928927946269681381040, 3510502866290341167224785441451034975836673591669020757774417296263838490322455779346399008159574784201091885858691391076065667422945376824905104101337802624560619339].map (PackedConvolution.unpack 151 76))

def trace74 : List (List ℕ) :=
  let packed := columns74.map (PackedConvolution.pack 151 1732877)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 151 76 v packed)
    10 4 (OddPolynomialCertificate.xVec 76) ([2260909143541326318815004933104374210762243129065491697078466683169948863492477580011044712518079013799269245433413284244941859777569259260230005798253050444914410983, 3370979001268350941363974405697124765879979741444914051046864326169168325980267028413919431996654785388549131065797795398606015436172094266097807435395866117893036492, 2738903551255912303473320475203192853034764702247969253169471149515099029986652918942726627443944051921273856176531374991619264950102409933805063007510759858009176941, 2376460339545300711230971730184131107331517740073874595963892141631762545032488769694469536181061527638257183462857849866935257757597340134393447381766681760972849539, 385166721848721137198837209901872452959876021241505802025113856416263147032002686826726491612673677755992606945310191424317800113441432971795352969282246429762977887, 2948749615855745197311206970919829938035351459290535351298554489923579607249622209606094362015711384447813733139018451124408943904496880777467177445955025940756264733, 307922666540978797649223011926301480846613120741773940957818901178231602529082298303297282630396830887621499331432299901844112570586040559821440749194552206492272439].map (PackedConvolution.unpack 151 76))

set_option maxRecDepth 8192 in
theorem row74 : Irreducible (OddPolynomialCertificate.f 151 74) := by
  let : Fact (Nat.Prime 151) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 151 74 (by decide)
    [true, true, true, false, true, false, false, true] columns74 trace74 [(1, PackedConvolution.unpack 151 76 33252762459167327008675823677817955891002120374354260818979424674798999477368991626230202860692053181634966477863751411572588915838292884451116148714816344337066), (2, PackedConvolution.unpack 151 76 9641096406929095498519528864356136615184445465020845283631846316433386576118771774383116351286048496092783395856343982806124298001764437636996823984172313090526), (37, PackedConvolution.unpack 151 76 51016243862285925483147676796902513469120554574839449062383049541208322935600587789716555544510637825967559033119219531555978611900372107105273911499631927273619)] (by decide +kernel)

def columns75 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 75 v (OddPolynomialCertificate.makeBase 3 75 [true, true])
  let first := DensePolynomial.one 77
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([205891132094649, 42391158275216203514294433201, 1824800363140073127359051977860769018, 1824800363140073989033591388516412691, 2002211509556469125852293142370418468, 5246301044027710241157275159093484355, 5246301044176519252196647556122289878].map (PackedConvolution.unpack 3 77))

def trace75 : List (List ℕ) :=
  let packed := columns75.map (PackedConvolution.pack 3 694)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 77 v packed)
    10 5 (OddPolynomialCertificate.xVec 77) ([4697860887961175278115377377087252735, 5144830758959569490404690699574249483, 5431977743249149485571080981505188151, 5056301987104221592347659264051704251, 189222568392267805532786099685055415, 1578320656948636717272260590716007131, 1582295808773854620949493332942384352].map (PackedConvolution.unpack 3 77))

set_option maxRecDepth 8192 in
theorem row75 : Irreducible (OddPolynomialCertificate.f 3 75) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 75 (by decide)
    [true, true] columns75 trace75 [(1, PackedConvolution.unpack 3 77 46789752901027516086129537893758562), (3, PackedConvolution.unpack 3 77 257343640954740160258565726225447522), (5, PackedConvolution.unpack 3 77 358777623178248055205039242530328521), (15, PackedConvolution.unpack 3 77 59676562074675595489448091903019634), (25, PackedConvolution.unpack 3 77 504093009406347436105248411349197409)] (by decide +kernel)

def columns76 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 673 76 v (OddPolynomialCertificate.makeBase 673 76 [true, false, false, false, false, true, false, true, false, true])
  let first := DensePolynomial.one 78
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([12085269613940024299744182270054731754476038994506921144912727568909650418021462543780719684849811125741902428254432650344123613065434953185041339579460790820766145743374366405657205101698788893718631039898081633118983365, 19640491520215260770243800423175622151634754879453132496067847931368221900135233657007000405659085973108549630989217302820510748944972256575646201055570821301806358990816453138450979397764492249664593247505632733820063112, 25526249029384995284493143398858620399038707267717178184221562599881991402471555448824309680298686029395548565775063148719978128422483461952765736215454645172295444442188641556255899486003276583265089959737878293661053255, 35748102250165072831674135691034626621511493975624471247248046133081693258293866635844318612346901002460654639406216598294539343189732998101176681113176901857295465901772714931576343612890673130033931453310521749584816741, 13673203816618687571596267577486931021543039192814057685694578106356635001426424933550132940996642583934949825096081726663055688351993477552548536322131562104861887975898224167715455714450056302266093654933830884697999178, 16403276786088132690233456811672795417107616876376656180198718898805241207576196744789523270947453967494786227917900436196089591167845662269954972845331349820289818536560518316700171794942532257817794956708907222408137704, 19432485269049345011633665034795692837017037487052608774684548080742589244623576027407498989746915555675232801551215514277080825767528819020250249158459716227249065736938664612135778638217865347115757371574521409573335016].map (PackedConvolution.unpack 673 78))

def trace76 : List (List ℕ) :=
  let packed := columns76.map (PackedConvolution.pack 673 35328463)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 673 78 v packed)
    10 6 (OddPolynomialCertificate.xVec 78) ([23003898678077108017897287657326222796324155118262030985973225045448613870509653422918716176032488864943617389896900361252018802114229031763901533812909628705219002223962443472044088301816178364618118344808537592338987720, 32401136693017303330253224420479501769756796374834518242737492254554814785951907452066659624439480863969710327265610859578458103472106619359205682853891909417573232896054192328010365417352274176482877631382318811002162348, 31843054479692328132227813164875108222706450139350391318992644742809988548838716811841409801271034211231051227167658877147119722286767907197845929476824673221125921725894845465160139244118232741784213258187039038093124557, 13446893423979828834209640839628365621051471382973013794271432794575824272328808746964378677657970748632731771232993421714098203455406806369703494875035155598647994489875819849881953674620182319347951156630804268597915977, 23136509853826243543284177164142928390929912992195797384772239755208632189872162185628242751953563062638706493942702408983171388928964116417758152620950594463830270938393359276378718855662521718544779862774730843276402185, 2748796365821977188185765406523712033667601585041759253016481575814060103782623876440822094074356950234363924324056983488788553882039182922336534974229420215674317110854519850030193278100231489918231318503720344034199559, 4293159736531024921131375141289684396044189330465440951020158077473995149558788355163068409941934616820666287204954939581564746492035989684411857289696088963067903708660967937866515767597205382635608703634869598855385671].map (PackedConvolution.unpack 673 78))

set_option maxRecDepth 8192 in
theorem row76 : Irreducible (OddPolynomialCertificate.f 673 76) := by
  let : Fact (Nat.Prime 673) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 673 76 (by decide)
    [true, false, false, false, false, true, false, true, false, true] columns76 trace76 [(1, PackedConvolution.unpack 673 78 41591707777212355543468857160512390692721178506360884196497851771681719578528213960851343668053326747653491508123067587093991737438535867340973730811169803034825160419701581013538105262851840215275279493852640928819), (2, PackedConvolution.unpack 673 78 57744605017955394050548569393350381977959308167457223584239891324315337287516371914398364837979761951019175613018744151129810347380889782141921821696549750521265036002708037268669800601559703387509177337749936610526), (4, PackedConvolution.unpack 673 78 71762664907857155075071732818751507004529366609381243672176421792410562678837328000262335515937764411946103855729454458963103014955670584684060375988484953399509313812801002706691489522354244421524960909801963444130), (19, PackedConvolution.unpack 673 78 1406066526991008607214436346854756297388887990097734970200960991710204592636075092845515983223299280539639971132656506802750179475463015788886463093837700146967026911230860211907569082133018026400653657010960511507), (38, PackedConvolution.unpack 673 78 6614479673350759150726571604507910930738404760189749839581373988041337312475796618700877901193487517574182902725448787540611067254252105724528717634267526865916035108795487858146280220469964720297647935769031652131)] (by decide +kernel)

def columns77 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 401 77 v (OddPolynomialCertificate.makeBase 401 77 [true, false, false, false, true, false, false, true, true])
  let first := DensePolynomial.one 79
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([33602740730934936828851193355753519249831326798823654219086747325295262278371102065809699218906235111648551574842737400722714059088102443747397273214537951091363466815983247584560247943023872349754740233644, 4239501490077171060910887550022480574262411512769749827496408362458009792909750927407286645451227567819239451335770610158599224150993553865412250117798404452524276048808625851738453773623080405737674562040, 38398826812112426420753229560091169229282700288702201775967955497485091215259649086187855310251485310076103795634779728678098593611962502283335823384218034539306453962802972118460171109269989833309617911639, 4169604900250270629222333419474101659647689630632670821280694193277140728735500384967698424376267846286552855748335029772449732783522328555877945202665196677598159732723738440618933674609280203711856484041, 38316396287596412769799066408904212179556185201015750928743939602332110457218451037897928509469534871026013496535282852707002950054388991974875830920476238842030381809016274067887513536779345675071686145637, 16905802709942313396235161319363522628598430796745455278905962542400964708522463236973739752848637675854454476810721100203278017531036399100915276367983440818461931551405224645799056636454607213736143684042, 36429147335303541500274198386430548418609867316125467536595625235952979273101139383505835230246730224381691963373086571840043872393432627739414775378662731215288610789806970102128184190793570685149877246838].map (PackedConvolution.unpack 401 79))

def trace77 : List (List ℕ) :=
  let packed := columns77.map (PackedConvolution.pack 401 12703280)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 401 79 v packed)
    10 7 (OddPolynomialCertificate.xVec 79) ([22377315060885785312815429723751882425668604572383345625792459152223258583575563826694907410480205632408126518763159978050223727355396478389256844649424959180806346179407633021640598134046888596401761119240, 36979174331100548029180838261826764314134306592730138321173048316128968425611103343446481941061356060763162722906085671128178064196269344386438403423907990408989089789275508289242754648962248867456742283641, 26578608187225925032085865020979822515842818265562715479603378128726456144667285026762010865598031412000592015443204948446782887579650668929534648077779688869121334982654205144342020184725755733910082885243, 13481062986536342983697997908157261626641433702116834145100690212276245254703712981593088099502084368756294667192180289069447162498198192831949010233009850415170772092956168093819343358663536303642372836443, 16924687822782067755160278235176881261360095737143903386938225408567279567803127347796262223588506180762498540518232959287167669221917378492036331782268475097927761992090395375657961782540939725781951740037, 20426492111000906108267434290659180368889023163793571467977960932901305448011815359585985315303409885907723764638047824749859176595927766689788033925557444977125086345885766333450328704839685562672327441237, 37841746739373853237876987298293684105066248919605362973840046613522027858439666615002112041754527225917970882383604862719972418457410901162696189634672750699473191764910208111703622623417444335870997133241].map (PackedConvolution.unpack 401 79))

set_option maxRecDepth 8192 in
theorem row77 : Irreducible (OddPolynomialCertificate.f 401 77) := by
  let : Fact (Nat.Prime 401) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 401 77 (by decide)
    [true, false, false, false, true, false, false, true, true] columns77 trace77 [(1, PackedConvolution.unpack 401 79 209721756268434221083033849616797292205623597852374780190050965878723093214442089164146672491055840149089873929309380177482320149477316442585718612806638359419751863789197711223904171247343894666609137), (7, PackedConvolution.unpack 401 79 23716834123943016401720136821876883415529914739375838845365644738125265060174521145779440601125157277633598171618374045072445407514196553481830182659110612772107582195916057346845003654964553020246906), (11, PackedConvolution.unpack 401 79 21244017286310558518959135820100118705837121128657734230854962656987120117057198050229855813121245748316450709518908534704279922285562362900155925636271695458439812610038153947106844336661214813281758)] (by decide +kernel)

def columns78 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 78 v (OddPolynomialCertificate.makeBase 3 78 [true, true])
  let first := DensePolynomial.one 80
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([205891132094649, 42391158275216203514294433201, 98539219609563948877388806804255686737, 98539219609563948909302678634279969836, 98545790392764556136592260180719007087, 43110908579184227633857602970870081829, 43110908579182993993222159971932466038].map (PackedConvolution.unpack 3 80))

def trace78 : List (List ℕ) :=
  let packed := columns78.map (PackedConvolution.pack 3 721)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 80 v packed)
    10 8 (OddPolynomialCertificate.xVec 80) ([73819913380737363191307152610404625807, 88535218142667281628317576407344328766, 59814532037824037482578024564534981400, 138333904451887851308641978782897188751, 60012381475187530154656146367497400354, 137713811476401875490668163561205743858, 49379423485597848906959077931739568588].map (PackedConvolution.unpack 3 80))

set_option maxRecDepth 8192 in
theorem row78 : Irreducible (OddPolynomialCertificate.f 3 78) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 78 (by decide)
    [true, true] columns78 trace78 [(1, PackedConvolution.unpack 3 80 1263323328327742934325497523131481176), (2, PackedConvolution.unpack 3 80 14509445577761873670247407217618308992), (3, PackedConvolution.unpack 3 80 4721559842126402221272536), (6, PackedConvolution.unpack 3 80 14431555167990606980644979860035319444), (13, PackedConvolution.unpack 3 80 648735912729969515310303658279490267), (26, PackedConvolution.unpack 3 80 9457828768947007122621244978221743250), (39, PackedConvolution.unpack 3 80 13264894947441300810417723992880552348)] (by decide +kernel)

def columns79 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 1049 79 v (OddPolynomialCertificate.makeBase 1049 79 [true, false, false, true, true, false, false, false, false, false, true])
  let first := DensePolynomial.one 81
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([42281718617955246342139201794857463884243398882739928481150604395217350903240441537337623147990796099764847881431609937432101187516465799607244219045550619052301947148449389024832014790068579160533967357026460616894266118365499195335075971699937, 8285947157568756499809645673486340266252984064571309274314309331110224720778216452771437357053887738839032471464807080500070903293092951721422540698897546907027910242661136452212299289501886302099764689867189118841410923105026994243365076547779, 23005322277003355601653274377983262228916606536885567457846601380705609971341350745778706532961186284293012908990731757154651094982960712790130501031655673860274317950871765127554779888259540353598291179157961719191426370341290052901220616413954, 41625788581716523967053403554686049668557043061482568201730721147425504269351129146683928411980899756341032525384910637791691390260335298699952448207174716919081772943083077976695200965817576114017820107460106764522798728422152680375092232884574, 485294377248566066301238349691410251389260502756645240951695552964221779096317533347443086054825145792816483538072343641504229877850280938459487090225680357728435186921877756244970555517396788998869952170336001767699951909553053231361701279544, 34505149746992187157772150486387083685215290024951236190164211075991747268114570769970809531352115141262964737604123134398402601146558674690048697273520006631377731882111775473582032362531176464524680675432868235782253729472035169826524022323599, 36615431967177947897200810178715620574897333933365504625701908351033766467419953801624521395816690976757649509631990642435740309543813100568678055501714605030759895017113886712886823397509903997427075640780593220059318413958161134655345472334491, 32492432786212259796522318215910644705116376035196998927480985536461775969058481946535810968366395480473323316363450056215200582859699720816781885742824052258334290936557165550503185218256976111920032658518217837727566815690442254896302457637881].map (PackedConvolution.unpack 1049 81))

def trace79 : List (List ℕ) :=
  let packed := columns79.map (PackedConvolution.pack 1049 89132482)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 1049 81 v packed)
    10 9 (OddPolynomialCertificate.xVec 81) ([10716771968854731022892031558464884872855473523567074547356169383357796278673695494736138340511756492033817322734503120788256800766100441459442187781688779664739811904214502561227289559055220215933147965022118110872969955257928150313466674391444, 2860937861444900275243192638439379573389549476448076972907351255422023051655123225947858704656418370941149135768663290026201108637814934297354209021991686847144840483407308591985210384428824281920145730775251713020341361851801595779530794453175, 16338224056694135443585785988867078662890084077288816943555089929653421867790950066814949027937939198949546508762153082595984904565552229016252466199345267419036841060723742289462209785367295425401509294667689395790972199206840187153481629171868, 26683011155940295804798764011556229966231653044476607988609409627283104187481838660724175639880141763406013547024091367089202139543261991979198079127141570624720711470268518388891240212474763790917893340030014509346081169117398863857803142127718, 30594254165004945166361690200817149345163587039428844881486672245210554784045883348016908743174012013338076970557873728966231865093695485905691850135916383488427114817957327028935380833023188313408934373538908326020320162939877685611474036883703, 14217589801403860386350159596012764622122869216577469864998961374045824964981440646055028216111161113128990340666742729999095899896641373862221253317175287107249958227743072270186885609532687232850441082253737924365465091187000459714125221959934, 7663470726587025964225797285884103390488148385964329828653264195902986278967663526310080591346171640344180579688266701609601995666956692671527147795042750914275191189664602933132032626197850041041253392407881063418358235487780393820752998808092].map (PackedConvolution.unpack 1049 81))

set_option maxRecDepth 8192 in
theorem row79 : Irreducible (OddPolynomialCertificate.f 1049 79) := by
  let : Fact (Nat.Prime 1049) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 1049 79 (by decide)
    [true, false, false, true, true, false, false, false, false, false, true] columns79 trace79 [(1, PackedConvolution.unpack 1049 81 2101719691006528948564663170064584365902517056558981978120135592644630893957266815476797659824389701044647359756382247544131266670557819332977706635595345767136877874615484954351888251954892379631636615719475620398089281806668019949285024)] (by decide +kernel)

def columns80 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 431 80 v (OddPolynomialCertificate.makeBase 431 80 [true, true, true, true, false, true, false, true, true])
  let first := DensePolynomial.one 82
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([549231512965625020635455602582706414066638757347975623136864379339938559448368601473770115902500112203506181269411557608116316022440674482417097439479614502825049356207398381319435047013461645308734509782740813728536, 206448471650943212962983674161510024857872974636856885303027026173273116037443720592806939196559846445758680662792426308126663907157441413571066142387788412639303228904602797314867325364454937330001260057480550940601, 692827815212346118643617018819592774081308230332472179882748208305085011685800705964412454053282133042531599938233491392915131578172110564238766430851601072574637847879665518260839693411195916868697533318698094552010, 238908936623969595619873158797560432424546780277732496956798087626357410194183649272011331802988125885171298986754971327439163409075041973824292036539066818759566954694196936972516173775176196647380378966013667920337, 236358556051465970607191990357115173567724986675318688136598788847678194498342609668592908692688446815907974423948053629601105098162208390893476821818524852988166637292857280125701667972611478957360649161277487588203, 132506845556836722656212599774515005350895384330673724657892758093792783840471604308889778913395081421151744603262703662827992240527323610944689759333711430989365823600012736740096064872693019894768797420675359524120, 257331839231238104460208522544207849579579769103906920293439277530477949641530372518248697792285865200391771138962437161477501400096569911013721861825737675450760917517883985407023038238572140347802046070892573929009, 876662606292743698135376773641261807437386351046052232041564390391249805247335168575865856056468243985826592959917919439423621959563405296678888586734646775906903985917137735205855249285337668390045992363547305061654].map (PackedConvolution.unpack 431 82))

def trace80 : List (List ℕ) :=
  let packed := columns80.map (PackedConvolution.pack 431 15232403)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 431 82 v packed)
    10 0 (OddPolynomialCertificate.xVec 82) ([855309977899582401101038657906428273680047488618638686939024860892757047416127829774820661755946775481244370529197035486616434968313638491467379310551453333176926887966851943854239037846741761649828534460121567685574, 1055003284732373317200423804330182363986429838564683048673030952395904146888684700760836044209956380400772897239436687281233385800397410069380920663994420132637209469131727111776462024589491939960565183847649885720702, 115745369136214297300305345345946541702560888746651795342443937250845121573745386695474903091729117775804545634224992778097507431143413837510529609125856501116171536953506704105771014809763354543054745685110150892354, 70330444037045563079260144127483076520413261029101665004439042178920449872573638335646701766502409337589622669378099241634708961322874698748927316841322571442496886735007613533373849268989462005763181905833486198842, 982555598036054502448190138344753182074764442580500062134296286616635507329592454031888991117431247984198225792822131297844068336307522119445489749966597348820291047183662670172881160612036432596648438366582601951743, 352492017817808823530750328492572702416988077386986989355474317016816458929710290743626424566406897416332246347694302541706617877020410375829537362127653290608122123611603772566484442170072272201643688642056791360413, 777188793811233626907183164211796375596513537247381057297568967303028930114340848109488301469447531086093194599664966696730195275617828470074033916023291182574750207568399105643825838318166147944662021505322309852509, 523548150285902000573314267510909951005052599209936289246383805815010223431460910158221285022556050033236279384798839653472060303690504440029276029811624508118552554763940877052231419491665243926559929898741588766010].map (PackedConvolution.unpack 431 82))

set_option maxRecDepth 8192 in
theorem row80 : Irreducible (OddPolynomialCertificate.f 431 80) := by
  let : Fact (Nat.Prime 431) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 431 80 (by decide)
    [true, true, true, true, false, true, false, true, true] columns80 trace80 [(1, PackedConvolution.unpack 431 82 2083155184355685449206745872496630422249030535150448015733018874733867712936488496375427326603480662865658755463318286505726726331471784731402970430630572997778592979223451850104598959953208527732651921385792118), (2, PackedConvolution.unpack 431 82 3785328754321719837834553476495104137094866380561050844660188559019567768440146605447223701120094428102976400590463684910271010045784256300423807165772784999664098775009152358687712619889987486463793556165381509), (4, PackedConvolution.unpack 431 82 943256283167255564468748132425836688026417429922258283195604606712248932164396215551395556120835010725325942121245689684140238867396509505518342429899849489675879137281163461849278126588987830163524168945809019), (5, PackedConvolution.unpack 431 82 2568248908002964416141686394980557599237294127196889014698226728813941660166790413309516759296404525681063568793105657525293007876455522816294815835846364724019499049997691794622821694576220474620496862134842805), (8, PackedConvolution.unpack 431 82 3174998290012034171208645950650851267577149914517434211641705272632712610818994708423218106584000998133456004461881053207578434849289094897118662111349612740851992221394158128675646250301082690360298096026429215), (10, PackedConvolution.unpack 431 82 708496077477309580066358489685735620162881879413935225385770771103900304925043647421767512076748788385399894743748138695593099765352305369116035546645732934097130678524446534322147946316683207271415928493731280), (16, PackedConvolution.unpack 431 82 1173291137397569329136759053649701344230701245337895918179261546475430976474830070148446549622138608767947029982142565700911273041182604114959375408452728754705225704251385555653190689711232392995750556644861583), (20, PackedConvolution.unpack 431 82 2101039170398583857815153138622722692219803752981247190971822111252355928653341342003581466522148124489346373676630240747612259175336657429915664679594027617268209111330165407801230667633859683050315608018974), (40, PackedConvolution.unpack 431 82 3460542932946317371757857959154088353215453648628976527055279831141369021461615689380845909346720249059089555096840863650438745540422616799885166759001289601780807966893985262949336852248294900956461001498196103)] (by decide +kernel)

def columns81 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 127 81 v (OddPolynomialCertificate.makeBase 127 81 [true, true, true, true, true, true, true])
  let first := DensePolynomial.one 83
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([840530334219944694307268024199858784435352784856497808600586519233826345392368131824640399522267317169998836499799507493150235347096337954457100548331980962227352574800624390, 81353684111053579110714888420270135329398206523698008436391120550563970864236574317312395512197974148541832400628753788175346214091738686730852272718433383633819612821604162, 1073767176074944734778957737897243255688930120524809554134561607321043512320218956320423666690667713601786964843227267120530416328713634905227429425395875764850765996194909245, 1221358418785601927349436975577857707880882647830488792343284234379167138647806759216302007093876727701256130742012110624154466157417029371212551824629250850736760665041438200, 2869253354633488914636966027522352988345839796607917051203392839389116738006814845565566244084776640075249939880891957433213057742319424653817376572616362917433214562944134241, 1557591329543360319689779933281012673630240039880132379911917599028166135819858962979623025148580662856187315003307490503334440810833139525468105506449303783034661169412400348, 2322990786219195986779813834874245575375186163639417770393326771257414627371670320167119293361729341849722444573516903984047169077864271800693853687161420194782628066206668909, 2925256927908532954608266578528294085675003614719615377216724108096707351546896992497381788880320730284010578466886366583076679718724931446665643528641383506632543611940770580].map (PackedConvolution.unpack 127 83))

def trace81 : List (List ℕ) :=
  let packed := columns81.map (PackedConvolution.pack 127 1338708)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 127 83 v packed)
    10 1 (OddPolynomialCertificate.xVec 83) ([3130482257575607967134661888417406666603425008502402161998961486604912508080028085996543676759490515124275445927739479768104024434671853658111030624196926528847249929060801814, 2022580522616260912422991545690267164747249090157681547408278918729364943639286355447000813367985056008159714603008424411782158247336634055630922749966995624371873471415355681, 2018659306186381333991911309354496256848956459616778939516987169445153886003207635523758450177740730538033400585516612323692946385971919283873013673262250417248340498641178713, 1140751866123849544541874955940642526598562328211373890983404743055496309888816392914796168098007389574304293325472176360961084536294157417496496273187373491443379974312146394, 1771412995496041735974128090369128823290591868387179195654816319627251853175058338456338596996169785457586864394924672020592548141501635402378906792445056458144745825804387725, 3344577405035697510035890864939745706552456494978361707914070479021361499601614560568961393344400476513348228812683051537761851549455663741832921963901109527142703701418320148, 612962811205020805374059301544815509983095404946390435893124121538352287331066366510924062266823460222202256104289877779249406727766000032509405563677930295274922809293073755, 3669207578108842217047026159387209607133364542077248897236227333856763919003303554124563802278736816969962682940387014989564290729668859606370704264283379872083724056184591277].map (PackedConvolution.unpack 127 83))

set_option maxRecDepth 8192 in
theorem row81 : Irreducible (OddPolynomialCertificate.f 127 81) := by
  let : Fact (Nat.Prime 127) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 127 81 (by decide)
    [true, true, true, true, true, true, true] columns81 trace81 [(1, PackedConvolution.unpack 127 83 68224131895369944441370306864324930748351322963450495514566721546420312591254703364246044961763137899181769300273677956589987357614844726398024297367925556131539320460272), (3, PackedConvolution.unpack 127 83 125452371757462368139634940746748862284198643770171800763056564807944201642811014792760730071623963531491352419191390163413874747160492460592373951608697437457397875387782), (9, PackedConvolution.unpack 127 83 175251009630765762447863794647991019733723374933484167667717793248642051205120281255488740579203386690340936459297136601749628699776791329214774684197742595890453559118185), (27, PackedConvolution.unpack 127 83 77232596931132296852665553796299709900525462083155793606578888995069508344445452783871194942876364282807962698899363712987372858394413019816046478743673853822825587063847)] (by decide +kernel)

def columns82 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 82 v (OddPolynomialCertificate.makeBase 2 82 [false, true])
  let first := DensePolynomial.one 84
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([1048576, 1099511627776, 1152921504606846976, 1208925819614629174706176, 9671406556917033397780481, 9671406556917170836602881, 9671406701032221473505281, 9822522284368862044487681].map (PackedConvolution.unpack 2 84))

def trace82 : List (List ℕ) :=
  let packed := columns82.map (PackedConvolution.pack 2 337)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 84 v packed)
    10 2 (OddPolynomialCertificate.xVec 84) ([268435456, 9671406556917170836602881, 1099511627776, 9671406556919232420904961, 9671996852727392103301121, 9671406556917033406038017, 9671415780289070252425217, 9671406556917033399746561].map (PackedConvolution.unpack 2 84))

set_option maxRecDepth 8192 in
theorem row82 : Irreducible (OddPolynomialCertificate.f 2 82) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 82 (by decide)
    [false, true] columns82 trace82 [(1, PackedConvolution.unpack 2 84 1611901092819505566274901), (2, PackedConvolution.unpack 2 84 3761102549912179654641436), (41, PackedConvolution.unpack 2 84 1934281311383406679529881)] (by decide +kernel)

def columns83 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 13 83 v (OddPolynomialCertificate.makeBase 13 83 [true, false, true, true])
  let first := DensePolynomial.one 85
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([3725989217506060809913745704292352543926460012446577560726359659345202594904456594472766576908, 28839990406935739453848284705586216155463450571402523681897757494308040114320521815769752908973, 27466045038194212953365384968356136656475382946393625360047634968609996630448554864603582021341, 33248970667752655323857102412272791103992143123721810492388628926559233253780869096279768667326, 23656710761948982876637838073493888874944465181045749256931322943560824615298469498125985849621, 36924171645182044419832581596024974924172797255679714416415680563651803196385136044147572405342, 36925141530650508449935381160123019448054352051639727802353328430189255744147215416962824944461, 24887401646359794178702839712578131589516519648203921086490638745195410285877421407738122225628].map (PackedConvolution.unpack 13 85))

def trace83 : List (List ℕ) :=
  let packed := columns83.map (PackedConvolution.pack 13 14366)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 13 85 v packed)
    10 3 (OddPolynomialCertificate.xVec 85) ([13982582469605576853999069595935878581683496857766174143968778663941591618994525844982050775811, 18220808439887841781279237798805713375974993245136097624268806903830581184684831515604911023110, 4849330498558885819008551324125148813786648145080270113352690598995876118566661469034259, 46228862517096452393492550372056545388556062912400625006985589484719795667548517462885439526125, 20845816425331237449709519369599633011005747473141713029027058402307738315098449187621981801848, 22044811861559349934241347041025559830094372025241033211088810544295028963297583028136166453227, 47439985421952679260620887889745490483445696979484866675552630059320222734710486714383541462444, 31298893729883524543173521566244659646087468870508690559644793122313915032857932649835626613487].map (PackedConvolution.unpack 13 85))

set_option maxRecDepth 8192 in
theorem row83 : Irreducible (OddPolynomialCertificate.f 13 83) := by
  let : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 13 83 (by decide)
    [true, false, true, true] columns83 trace83 [(1, PackedConvolution.unpack 13 85 262053865140543085247085353575144025702805137225213847645650261036262579590855128256493094253)] (by decide +kernel)

def columns84 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 1051 84 v (OddPolynomialCertificate.makeBase 1051 84 [true, true, false, true, true, false, false, false, false, false, true])
  let first := DensePolynomial.one 86
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([29443682636822208121804676108016785149100867872150214411114198917430574325098659904792132588281840672829143989340078702671394088983979853725263245015134821024364321549464231930265783651541991870100876117330209504948098668372023530172681478310985147169847627693, 51242548634371157298597799939821025965062687537047626961248252527399348788772844983239153756329364406610855314959332536596581681586029780500449049017481711181993961297356043381893670427424631092213014186050604863971543072674473903760428621697710083052686697241, 14730683573721804833281776969826740124182640287255999721380246142609513147839351773431943511409693959192678411782853384495926716390715550594539376424382852861050776607142271856027714622956956352345746567155820164550703673093825345763294747065739833980314484091, 3501728626604561343948594209734032393838396861997390598539142359200643164559504251309103452683781717874963277340507136647644315859159483051177565013172768669438917027806009464950452089953692561735151374428968838193323487063610983759057328440694445910597335247, 25814261671571431918403754403647605513670072307714514879077996429813689396092205714276158279061241409007428757986933341744123978416653642129928518480971748610948994260922472188573327493085009750296390925778182965340295542838645629208227685623798928015464273043, 68555506616051728053693744289241379847339172287489781516481828153866472389783615107725526685303119677862016266534130687271975040211946158479225122538006112087355526748831738481178221420038857499707047928321078819982074971870009252659829489197410689368300592796, 52959787836564103611685080230726758084597044362180892705630369476299536304940652400463051705636807401075891907912204196279018760775485185436414654829899876221778546319884535145847366094142072560736549432748108339397736562925592430691321223237200098380435385989, 63513194486658398716408684243890769602971863080573037640699746831994892765754669877226465372442709218878141149019132796454033086287163192835317686833046048278753382751057957695082756595815690466275755903526437060508747192143671782561187079225089728050830252445].map (PackedConvolution.unpack 1051 86))

def trace84 : List (List ℕ) :=
  let packed := columns84.map (PackedConvolution.pack 1051 94995687)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 1051 86 v packed)
    10 4 (OddPolynomialCertificate.xVec 86) ([63062298188784937296040513630446923434089394762302553342353980742311123518902278342265830132043894287210591061963564781591861137501696543468395012129182463821273040299020755810221905784537652883855278921588175976015957170192287862960220225744523165734534865749, 1268978440602341321738452502851886287639812732110733145834367779169205949601680967838268568610147004396484008450678401897731333921467566415549838642886398157171708710992831251527547539064474271488003584446214731943386943461945407051343573302522408258542225445, 51309269822617896094725771336811104469071300623007544148505763410823453300582150397354561559459651499670112429816223642420629174184878299379457572120974402419663774661122459286086397298173110551881030430355359380161173503969559950116459902818886448868873344391, 2386076566916254141131456214181835840866983632027254026463056584108060057419755240612068784377834877056371412652343847778071198176977102580288408728656282813165926319205606823072625124549741730229641541643741966837849014621114305423007258264893296337049569445, 37576620666085418002071623125823427074513746472666742333370180501589703787181402586109661601325307455417323929730484623701875214976027212321369138545019510610953807302645348840677653656399501227476928887988746289966696440891857702349561952493673934517457889945, 51612959148466582557151972336212958978516838857861096939654797001855577473923748613661651956635433790339824865771153426547320446367732191013610808247006391657680922871906441341877652676230937832549435442305925679932244829533792576585620396093680534877152663445, 65457698179918465213533455585094530624314284257893823464628011469505781132100979004207581504084227157418323478180397891120110947452198189853695729631990316303598610061673108356335884291002546807174854431189104204641341964369008573311894757033656300500394110194, 38623634885686402336104304065719992813571217671287980153491844718056005709492312744953733586196244034418056352852679857368904682708623276532879615944820131448272409171157992722280499294919368193799925572863025818952864469919539183815739243377790412774010328697].map (PackedConvolution.unpack 1051 86))

set_option maxRecDepth 8192 in
theorem row84 : Irreducible (OddPolynomialCertificate.f 1051 84) := by
  let : Fact (Nat.Prime 1051) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 1051 84 (by decide)
    [true, true, false, true, true, false, false, false, false, false, true] columns84 trace84 [(1, PackedConvolution.unpack 1051 86 36274573736219434294583207611555338044147658443676113450156184231747804955739176452406485235349545137043733302627364594190027206464781750771835991090510733095047299598709770036769780958569947619543586196639923093708025342755385165540519634076659738007209), (2, PackedConvolution.unpack 1051 86 16259999344175179144330252904248254803462256939323284967163616777596384855481693721002873849768751110060529911478672903534647611248017365234199727413287441652668381994017924236465482759519788150926501005699070458301068806983002078973634981865600197453892), (3, PackedConvolution.unpack 1051 86 4149628684318292056662971055252386534596326356305593890648206898355560273641269763505231751983186835377899904481840919299491082862890278191801476016956026615332228043515928226172919984261809293661545906219585508574760573891765393498754979625817370620096), (4, PackedConvolution.unpack 1051 86 33130863707344601086812523196741909010103064026124370302254003285046167176734828176479277703217353024072342475906513619258032111782953847583933367612697261893021376690943093839030381322793088793096056182082737394381627286665830815831761852967617676994630), (6, PackedConvolution.unpack 1051 86 17397687517422876451721525148617092680315726316974744123170765372010064132947836469929378865691378670609622504450941945006978324105967344527369525205380855363668758236290933688429668768410823242666452182535104125082172424479748041320897382563858958960307), (7, PackedConvolution.unpack 1051 86 24591696366751223563663704057455312600298052066532845748566487004480115070578286536206094919079729691689719915952300276281777089463845390567035576513358923339855185487057676652153365039827333170526910805898534750362567553540207616032684638647455910923996), (12, PackedConvolution.unpack 1051 86 51154324957875058054506244413301283916566334795019647169778473193626592137852884437387353807344258502863038985886873131045196337829108257942072378106068679906037403018208731365706458822565068112917709888676314210833297524469793424718575388230030135227567), (14, PackedConvolution.unpack 1051 86 18668879655927901204179737266699939475563297659747964858353874983635436215943485815672482968982627537693654345538289378709610333104578817699065279295784296971561098426382672816994119116807321279305872570762944057937216599695496200673262749898777117205834), (21, PackedConvolution.unpack 1051 86 10648738911094106592333157914619787270731684171566228134158634340674772177938137001634056373061096202629137118792406456657013382633161965976599087517397078737321055254883893761129935664400739776799204850749986936519223106003201747303851223133382996324148), (28, PackedConvolution.unpack 1051 86 62564475788179616939259573123857587958380434087580014632281010522226596726668598758585468132807205205016835474919411126501995689918843024222842435721889718373805998134494885494950072982415802939680140707149361229705639597532664170655450105518357482958341), (42, PackedConvolution.unpack 1051 86 31666125065627359754087066744976246722125160252135119934763656338724440765885162771262001231529247849208816635593342533050619840356164178827458289848906509928701632731232304260353237642430833448165366859015628628553063056216197589458311265148144742526247)] (by decide +kernel)

def columns85 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 1063 85 v (OddPolynomialCertificate.makeBase 1063 85 [true, true, true, false, false, true, false, false, false, false, true])
  let first := DensePolynomial.one 87
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([52222547572988625786538655010697979017351677812296175177767435258902034160343843021513432464665316972174613985007734626088419323915890746745529751739626834996039877969644425914178780930078504032141063027726663407751691832996082627046250833746464498758142680212015, 201796585716039095115941948829654925882998828412090317085426226061697061442916853841230241270812295357700869160571148151498372849028350806882785042485887036226377972913565383446285435420851118112683986162167350834928934793025212721026800725196726350425178717624640, 183255942980280276882828344749643685370261393037956335750588152698951788206011556910984763401521667055452759272814287640464437702752732754298488081740193071301364916560479650487086578595135540988096205664957201583658941751255735980112212665217510784969659370453060, 79518209331256684572597279005942035029346872868569505889054122741248703517003867886389413294536894496569254726859465065800121134509699480380244901664706784816726789849272328455946215850206513304803035218932445902284162322354420407386700017435027231374248394708039, 181396529865777069223292339501862673632045862440278780852359475053092091742781891751904351594161511186586334741770998700104086133306111193684359380930923042475265605448738967624954385006297890683402473037748973500101177539532047510951491364878822083245996036224054, 67156168292715436796788324440286297011514885749317634680541859027888944940340315667714657452905820092359354471537499817545862037635655295931989466299352922025958750709472225475567185407168913066590776476908100101088049288556467457809125107309117394599084813987592, 156062526252594359522257543501748851091783565924658322590266144225288104624706071506208107549568666734275520730467853605828323503334937138187206295472484080598038459806876343693347856346724550859992271529155448199105681381850001781999250487699891879845653633460548, 167476647119358108263001876144440566154549300773137950777714212712141981917084410799596239222266400526343975191143761302678150738730391630854665120121449912065157339345560264994924679182627601818450304788782919662385458937923209323102100956417554487992668543163320].map (PackedConvolution.unpack 1063 87))

def trace85 : List (List ℕ) :=
  let packed := columns85.map (PackedConvolution.pack 1063 98307304)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 1063 87 v packed)
    10 5 (OddPolynomialCertificate.xVec 87) ([187727078108724613858208393595057187393686730433541653998112517881271926523458180680482704277630362823740407881707045317868812007295509573507814061367162775150195535888445624413150487525403303036697945694025168880049262975721557053320267677698456466191816277470744, 179600930401157005085008030067070008059643286489556231087870407810195758272142332052550683655478752390764556669273063330175079442229396647014481442097696478343957129136743175322335321602149018862672367547260192879078542646613292664923994265699527737331677928836263, 153941918477513072379551597309472908419366352615846788090814652129582324526061222095561159976281749560129348073826706128245076808542199282934214204934807629969846020648972308634257426714384924693144380972999034254401901228548842174268161074945534029581010637473359, 74736393519882614204505925618911762083009502470454745456131042214531067806813637185241655161979461629438476939239898649666941762752654986259889881114626071051428553270515063967680467648023803857474724872833765808239886473552363414839909379146784750974563793635955, 147914520563440104257566372529275623896434357030117403835993000554947525686686756646714673413698471116581453369768569685721351415981845609841708091326939094346623606831555895107585787352265913224944128465006963049681397167315321031819450397372451304532137003104022, 92602058102411210922848670617359286326483300518294796331555708735494019678589602021943395667071620656769793299644831112548883630554811029291188179860286062720714806208870121685940676568879802262650986918819134163903553430810209422926490977440133563149464634446734, 27752785192659127597562600721296632369469197844073789735285666151884214600060287126685286823681759108969745573116252663108178585138323345899904853317199564231420263038133908676047944587816109472461822795073329157178940996447477509715521437518737169433101621125258, 61616739576700660796027483094511676238310002103673099380436708915934553436680206010384356978437700570733070217577626698716937085107729569559640055036906055944700537564982504913544272826031131088768132015399175851543052115041871633391484498651537422870197756440038].map (PackedConvolution.unpack 1063 87))

set_option maxRecDepth 8192 in
theorem row85 : Irreducible (OddPolynomialCertificate.f 1063 85) := by
  let : Fact (Nat.Prime 1063) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 1063 85 (by decide)
    [true, true, true, false, false, true, false, false, false, false, true] columns85 trace85 [(1, PackedConvolution.unpack 1063 87 24238189994373599707093433242705192362183367790900911896782049522683484208033103560240726182785575442412461370318704667092121151555383578253243491814451017380009834915615551100722642085097701242720493427291080655576177688589954242420782189914680394635932070), (5, PackedConvolution.unpack 1063 87 131368169884263029403807548524727207521899936309263775711979527048924334602855193242363239870703939067951885322042620039956803870067727891270011749428645477424089461809130065471972447517049381627411057760622288362437401730273159257382934970942279387236420652), (17, PackedConvolution.unpack 1063 87 1067669696436357524089996798391485856031563401783991875167137595441782249571472202399171012327142523937646064188574811042757234913781570190623834788682898630707242046263982285618805072109998960709941783242544291329729635886377545370566629173202479309811684)] (by decide +kernel)

def columns86 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 11 86 v (OddPolynomialCertificate.makeBase 11 86 [true, true, false, true])
  let first := DensePolynomial.one 88
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([39917525258063668071427062509468987939767079041913948989086696412135393197229889302605869794, 5688247349274072700178356407599330781416809793000201391577671069529580016621203277981108673, 21818808424044277729245378733601048135551485702305739857207042305636704442782584864544714981, 37995937641241702966779987187173100494438612432540488249563418897362025128624572206930286634, 3754602475735700705919565868638788651129926828297041692348315625917780921382408465773796701, 25684344647036498266832630620355726212676701598575787566510996398252450950010100931202108435, 10210561330774129466057220986177267545775815350202314039181554883990143466663138237432155071, 43250154054785899907632066468699989603647414519930265706639267629067872275369263855048165207].map (PackedConvolution.unpack 11 88))

def trace86 : List (List ℕ) :=
  let packed := columns86.map (PackedConvolution.pack 11 10649)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 11 88 v packed)
    10 6 (OddPolynomialCertificate.xVec 88) ([36492010518286652572522309623001427240452465550376550130208634896007432694109948039250185382, 8808092590539433306594766777001271386034153139209150059415065832342722834935549635867832630, 8463899267936120220874268509115102902019497746151824332759256507990492190647966243016325760, 19276733880503616313807645097315597339457904710081989189062508280644464849918900542365733702, 12630383151445003587806351399503405783908538969520053072803700756257984293736848454700219955, 42236623605665023078279560726899554586896971663411939951473526713069991522510098837858123960, 9173192993466189985768987345186722378379446413274309124494758372600020385397243231481786881, 1420240556395085622849253430068417305759117758414523693337856994031300930089642328835342832].map (PackedConvolution.unpack 11 88))

set_option maxRecDepth 8192 in
theorem row86 : Irreducible (OddPolynomialCertificate.f 11 86) := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 11 86 (by decide)
    [true, true, false, true] columns86 trace86 [(1, PackedConvolution.unpack 11 88 161311292403194755699222133750514325530606721676122780849431701465127483988857092110664497), (2, PackedConvolution.unpack 11 88 18059619214795795611360911137223517198805192185917238918366716487569382786840235141038913), (43, PackedConvolution.unpack 11 88 188333594049534265708660350169642177935363787110828497986401517218294710419739300530147652)] (by decide +kernel)

def columns87 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 449 87 v (OddPolynomialCertificate.makeBase 449 87 [true, false, false, false, false, false, true, true, true])
  let first := DensePolynomial.one 89
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([95391258613635376499770191485759977059328755390612110767494837773085371353635643480689552622067181003614931919826612426063382314944018014825632238438180009510935205059697177549531068886109754970860043773980082818704761801762089036884077, 65382645041827840108424385450024466176692243422328433589497000692241024838930968680067803143143626264583918740559546645138168487569443727905685412810309012414155841676234077035513753925928899470479230601377381445076496921209593190998572, 104856576906590559145738892282742529878092060067201594069100571056170081241595890394235295051661913172618164982988982110917504463939281486896040624369711805027793960391246115210603174580209716197913710047910569456977987418282931011319662, 96317380453237568674833241996224297387522764959845374367245947681782808626283050428823935389531677265004937079567615434419112465054769020200136078767091152891516043085609793802825123785213217620466793341276374460625386608964043733968173, 60002724995601619490513182778769824837206139620482483374049212037196175580438199044770138322318954711591838270214737663687863279975322816551447694613224346448536005864979812476825553681316713702744300329451150391401144623846113671220522, 10868551206812930965476571833580740612139932219342074879507008498711035602282689941539814492485025339271764329863598912282155887796581791530595225835345132290812085327546125684098602369198039976238966568447527056490044329988838316843888, 3116746566200024111632862048504081351660037142329478391417820636945021177875330487203200239898950031629910242251820893141182710746113122612075087164784440049456264574106850259936893453903723668697285511495610724696055182473562149739247, 32232102961075087686741955578341165644316402985077907981286329680141852605846116655738919577076183176993959587856165623337364948717395254530746825553921119913475784020367414022159139625635591702058704883661391375243628676284427662296943].map (PackedConvolution.unpack 449 89))

def trace87 : List (List ℕ) :=
  let packed := columns87.map (PackedConvolution.pack 449 17942490)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 449 89 v packed)
    10 7 (OddPolynomialCertificate.xVec 89) ([6017375837685638736404311324517180587078300661131671932283313355685016488881339434771032418059895588205645309159270469891155360376440857620846035341902961185630436485944207385612080501040107797528397491415689342847677384375418571128303, 90926801325574370033492534804560731343350984527369500165202756761659805608243602065557533936486806191041175275312903573793160029904671543131770380021174058276901743756710277932082880860887936317904550507561286032515776911536320780881779, 14026158171919603040507392446557965354590866021581576271945320967394526856381986064928020265867149633573297551101591302958516060962911524829231567242695022263110764807866365557959183536259343063012482711403686846181054915993266429709480, 18335373858911890106392395159104800046078179027111426384221585750195879328186717849664620165019175223469549534622196078102944664829326799488913842384534044916102162754755279383885770302219020681564246211218756226908697845974812276307369, 73432332498865210999742784581960037165874883148062681863028755979137233562043420389952466069355605284081977803262678190549994910638304104745700054094040071920302432319996001582899324349787798109624229156968395184098199270738076219910380, 36661038046948026904908496469304992261320014458243136339377131637214791879588215143634869581115889227774646545882727977882245439345392204577094395130029403501930920380186725575874603103973036939522515938064145020910759616912624671881519, 12380733726860525141901085450443931865072815689275535406926192900240743788125967151319092671231699061155393816424258072695199324720570358674591535798755633429435802069611267363600190078215196965488377277415211651736949550727354483304300, 48482913475689051078289478469844736262847555690498700936146373958744444735345217029393671913093705426999806656841327774203388054836809897287536131547643100322702037817237753708604661533201112182729929135815895443877503417297003669246960].map (PackedConvolution.unpack 449 89))

set_option maxRecDepth 8192 in
theorem row87 : Irreducible (OddPolynomialCertificate.f 449 87) := by
  let : Fact (Nat.Prime 449) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 449 87 (by decide)
    [true, false, false, false, false, false, true, true, true] columns87 trace87 [(1, PackedConvolution.unpack 449 89 380440088891307286280883105411940114327585289525199676473616248615969040451581053635822474974708277772783081642189486926416086020142884613999739701679787188656435244252226094651699171256051137592600895014509922727882653964873539788), (3, PackedConvolution.unpack 449 89 278678725315808019185558526414985318705436337425758587041494112960485355865703983756560351480684070605299639848038351008942487856870145186393681152758359783888857645474894242420791392603974393659551401662148702587518261703986153910), (29, PackedConvolution.unpack 449 89 188206353602989757692776593882078025035528681039508860265202148975656586459638057788678830458863585851334180263387198853037409612110037722307195516357532421200807857738596468656290435929768192540469875498303222526752614722544713955)] (by decide +kernel)

def columns88 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 691 88 v (OddPolynomialCertificate.makeBase 691 88 [true, true, false, false, true, true, false, true, false, true])
  let first := DensePolynomial.one 90
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([1060216676238660151189877909443395888508419650664894036422856687344814704590139361714111440185819195646401873124121635996887359102942571771941104991914937625558812366610983649045396205212829564709207874033259712618745377101112429427505447155154751108259399, 910343026975453278835099710602894577342859227266792476629799229604033763776799225934172524469080541557934990475144661855502990626448063771449240145665085159049561374662209154889199627141924511402847502208227198582422295588872732744025473243208763005125050, 2249385593064726415989503736806499787956351820496353160755175122997367416853414060661505718296869419542181530464650693003628486479468554105747343007086267392123276666627567157104763416619022687754767604032858307890714511272959550239026370824925149928275537, 3428960618906858170967208172901222061825745985011553400028646269066753152599279649168279118963537264650882773936202354699399623066748925850932569822347471387123151283688325106588913329187047600168759896459150634196179364223995977318759961433758645355738407, 2704516155207833222767826232582253406429537924985773751777813215028374655309498937551960784228741210233081308108897535767352378595759101212540362031757868481277028887351561914317171432985179739249261931995608961714463978792315928518906913378207229483830455, 3083804403373628429634820426138323950478569097013400044366643183616192995968620633815772105510550454481661668746623011560369679671681288704470163433302737360023479433318844076005380343415429155431974598595749099518541805518998389806796497875998931051550924, 1248339740779178960286470595123702044635591363879852547781909472097013461562347142752059706234869073189013559254389358501208223796361417944522532359369126809369068904724061120110509318296795000139011719367945474683623009557304687692463346289688779891810933, 1977566724525596241771171676088767013746813417429658302969684408927826970576363994089983065927100404138972664596147089611211994992079537753262154060282782086947507254756055333726279479470499819393716866644671692737143193929443117555637344211136230664202040].map (PackedConvolution.unpack 691 90))

def trace88 : List (List ℕ) :=
  let packed := columns88.map (PackedConvolution.pack 691 42973291)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 691 90 v packed)
    10 8 (OddPolynomialCertificate.xVec 90) ([477104807731871167692159109242467251735728832814647624149386320978953565035787734366382390611227132370209601614908299432839129210031394429255446622319737875410673698526368272157536135161302277779889638231876297778227865935225162891201359658648373675467653, 3217503414918911176958766990758357351637488729076189875455852452025492896515223046890606172765576204289156252264011679977087161661415148528514959228098594406183200223370671336629082110590668433888382516323208677927436927737597984726601631474421594845851239, 2336647498824504810953462839497245528882415306670485349719433268372214519431675346619438159685742058240336453021598115044318322114658724948019332785032707450475766595460407193839446394507202457567298823539573446656055486058464717290394973679138015797795086, 671107236376787596566835207395937795636763992451588238129093630558708749960027596900524399598464932218410371373595753800803457223961926286453837995263784052092090782316100345236988357774576588310155638434312278498927963877487298147698458091797480912386444, 2122631239046572342979478280031944947709736619544306114469104732527723420264776550593820591062953127104184068950630814150347477161006914477463315923932395625548214313020111910671894025759417181141461289547600775278871344927701622495272160291396938888045927, 2441823654985650441770399632662624023092903095626377143318253949434390798880412560625062493613112386712709743509611507959847098649901461109270664119549758255067737097601510697733413515268288231071307205035357999302376640649515980254901979072395125466379815, 3334308545924901561177090182751101847427844824167376137365282249151600237320490980714714508214529026019583035451405614589132300917110967214846354897952425886708752518232072176253416048351515088488912916244940110256607160427462398341732072215213073544785685, 2492714431231655452278563118942222433747860436560207446646245928960372777252068696817203424819114052165701501069927437860246164775947926264863581752299226088624393586854123212701658215396200308230390001751998784904070197199834450300471552443565691603486614].map (PackedConvolution.unpack 691 90))

set_option maxRecDepth 8192 in
theorem row88 : Irreducible (OddPolynomialCertificate.f 691 88) := by
  let : Fact (Nat.Prime 691) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 691 88 (by decide)
    [true, true, false, false, true, true, false, true, false, true] columns88 trace88 [(1, PackedConvolution.unpack 691 90 3214159728494878467665003796638459705872886486198461889377940895735609287249728513184147222428717131573085054844020602517053185064831487745529985279423417785389687753715875206042517629276577592692307542565832727827704897603539785737707665995043381528), (2, PackedConvolution.unpack 691 90 3191990433237687560142302903663124106478979963938607503749923981464663192916827134371446866023905576206829179342813010851492611792135192549665416907692814029662085250891918574663155724722000543395732327089622972208598329356958141724607333031899170600), (4, PackedConvolution.unpack 691 90 5218874310789713675715036876454352581257286962950539973956109311840933520877667884264494049339637016954193216582262795476283032969241661539795239761119233401264688204570592611368872986373821043401182144193302115516879799482212429086792278203665571010), (8, PackedConvolution.unpack 691 90 5435873878183991916962324936775928175316243396481167467561881332046285220689781944557239496348884952920163618331625034974757726212354472930477197423541670442251470230940159475253298735728655378183139196486360582254318502598093578303026427660297781181), (11, PackedConvolution.unpack 691 90 5488161601877108287717014331031619477929926604685996612058578370846054579280190746561487215037521746676347000440746227145474205986649167137117123576418148298412946812711663663037558043469962238700658723501416383137084080675253307428786200622587068069), (22, PackedConvolution.unpack 691 90 1789035764212251401165106663370811561298267722045075844527994702178775916149677792916076390620400797627755530590352776051207431124290248280105854818192100940112736086494947435302242299207284235999979380960704997913078154652145203379991541820259969898), (44, PackedConvolution.unpack 691 90 736143322453564448014056321312782678020002154846279000297694876828261908530140983144617614282067223391444403483825179497812979900969531639612348588721394060986293777330015299935441900733562787623929800963014042864293512162799486885487539929248638577)] (by decide +kernel)

def columns89 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 181 89 v (OddPolynomialCertificate.makeBase 181 89 [true, false, true, false, true, true, false, true])
  let first := DensePolynomial.one 91
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([22586164931651714003646475211140936746165166281186612207758217120237815447216217571429220198962458183408616235642360291153104425476550714148601216090274729457249538445841931069641491616857640799997676228727, 16342112494349904881718319120358216771349181919338642840505055571843341525671322479909467990368809126772601295031183732205934039047017561584975315306105743695182524513269325781315985967310565284958411700547, 7363655998824753565333041935573683770666202468175021215550691974287646691834824100162232309892451741112701631411565667076284124347189682081058624820329040951942852012180208605329512731053158455805991811409, 15655988822187865783423756224092980423855502389382772217472709341179946846139938285127374438362808439579051485394963938324582054981098398794990846347073154995193456591083596676281257113343007550851304877948, 911332637004619859766568870671719956604138279596595494553744264924921004900149872767412321184225675473606739437585472678271788696952621006578873766894828744354323327422674900607738198924045940861215517208, 18541658101151880890597987178954382468309057844305399956605080658752759104621588798118560826410907081936218004821268968965565896757066620382586361638344442331625164128587805058845458919757595646128406087241, 22755388348828022950889004099298227839600610268252630662316269562659909256597429750453658751735472757697741138455544045997719918350167294448665410976089484432466845900302564209126061088814114947494676927544, 12040376548066705845799710812284614176114001534782751080471172833084482867650209312725703363585158698075792823126155873982207636954584939971751776999184990915815248919325734949103108413148506100120561602167, 27045940924773585659796142671901540080012460135796489324013235058738554515116505083577471976368875764722591871387051968610128936526515519235995573714559172882725248286969031846777414993455566437843427345287].map (PackedConvolution.unpack 181 91))

def trace89 : List (List ℕ) :=
  let packed := columns89.map (PackedConvolution.pack 181 2981252)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 181 91 v packed)
    10 9 (OddPolynomialCertificate.xVec 91) ([11388692766356564520236166901264620329527963555119541818674517359689152869757659497965474750655805770352333732200850147099826462757524590105725505797299967294012983334159611282916239956818517239217363718946, 9641518083388893067540937030099983477634755117060046371297081005162079763480712886171665421240456828053925691317648679397979465688445970806897785602062306949565127654065289331525385095975969989578978223526, 13197768660533120713642051608206810936882232597684005918535492706112683371141545296737549817434215162179891964841675621695305836616326047535986387379604585383303880815638595765417189798751982839811201137907, 22788746272581344658229936077889444030841732096585680044724502256283047517863643517910972703323407944881256146686167996877044750190679418747482763637947616372141305244191493493310782599693125509621349420668, 6007466572970674825341541565179583658085847147079337268432360020353242836761175748938831607129231252416367471403324791175724838879966413030479668440064784841809770528267336823702343451702394531754437625366, 3022977940286853055757836446599012686810092335292440807698472400613711258785687538253723651044614620745610171187971153651435996250002893298387853119020710475312610332602215808140658257504161794998635903164, 22650929162357682671135209853259672229712022604689095224150425229669489447585630008003120043931052222617280818375620302112184785286755382980782624680139626989605728321597981895730327395862677974615919453706, 23974796535368118520424003851056417548089770105124480779529319057570235977891420265006378982631399489642316214438937238040607028385604780796417429617269600426763946330247567264863420212707470282641410808688].map (PackedConvolution.unpack 181 91))

set_option maxRecDepth 8192 in
theorem row89 : Irreducible (OddPolynomialCertificate.f 181 89) := by
  let : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 181 89 (by decide)
    [true, false, true, false, true, true, false, true] columns89 trace89 [(1, PackedConvolution.unpack 181 91 159198813189475693259893236019151394528035835471858409000007842287225584181425371765469623233567376525940270161540375089126972078565258910294788996916015247962232518568855761616874119736843730476537834)] (by decide +kernel)

def columns90 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3 90 v (OddPolynomialCertificate.makeBase 3 90 [true, true])
  let first := DensePolynomial.one 92
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([205891132094649, 42391158275216203514294433201, 8727963568087712425891397479476727340041449, 52367781408526274555348384876920415620442966, 52367781408526286919436215148253055709458377, 54913437449218524012900042475041076181094116, 22910904366230245117964918383622041308609848, 22910904366230244218640895145675815786698209, 22725741524965869045437613095218707023978498].map (PackedConvolution.unpack 3 92))

def trace90 : List (List ℕ) :=
  let packed := columns90.map (PackedConvolution.pack 3 829)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3 92 v packed)
    10 0 (OddPolynomialCertificate.xVec 92) ([3889542284764575958008353349431294629892729, 74476027249152858990007085041208160953091198, 32091678213779714138428815799404523813496492, 74101494917503996384327705419431921441438791, 58776550104551857853904812563197069032062531, 49455030072303764137286249938775316028295981, 23765005268407676928055072491722097408417674, 45611346535984670755568425291267505616413800, 65459726760657843194185481096075455050310870].map (PackedConvolution.unpack 3 92))

set_option maxRecDepth 8192 in
theorem row90 : Irreducible (OddPolynomialCertificate.f 3 90) := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3 90 (by decide)
    [true, true] columns90 trace90 [(1, PackedConvolution.unpack 3 92 671381812929824032760876729190517487695496), (2, PackedConvolution.unpack 3 92 8505259616086820861155180035107226661845556), (3, PackedConvolution.unpack 3 92 447581699041059345289056617163142104188788), (5, PackedConvolution.unpack 3 92 4903080090179306113493443897498544760307850), (6, PackedConvolution.unpack 3 92 1986493385630018054980577051057182048145950), (9, PackedConvolution.unpack 3 92 7513669829570953810742483662150581443086054), (10, PackedConvolution.unpack 3 92 8719974845591656969936535189833801026284629), (15, PackedConvolution.unpack 3 92 1407477525272888063489954481530031291787153), (18, PackedConvolution.unpack 3 92 919085852158924649163496697413348861765063), (30, PackedConvolution.unpack 3 92 6962750223458874482754790120206700948235586), (45, PackedConvolution.unpack 3 92 7999638647195587657068276591318794682977616)] (by decide +kernel)

def columns91 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 5 91 v (OddPolynomialCertificate.makeBase 5 91 [true, false, true])
  let first := DensePolynomial.one 93
  first :: OddPolynomialCertificate.withCheckpoints step 10 2 first
    ([88817841970012523233890533447265625, 20194839173657902218540251271239327479634084738790988922119352213, 20194839173657902218540270064076983895044274201306204001108805338, 91718227913696305909203641190211945636671468188675741350182101758, 91718227913696305908809083152424010528622785254586567613609836133, 67569686277989657225889446479851516266055296777954029295891037399, 67569686277989789320758859938397676153201516011943744872062912399, 80167234706854951316149679998378927841642777705776623747551662374, 80167234710825206904721571532438615570665452899622849486077052999].map (PackedConvolution.unpack 5 93))

def trace91 : List (List ℕ) :=
  let packed := columns91.map (PackedConvolution.pack 5 2326)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 5 93 v packed)
    10 1 (OddPolynomialCertificate.xVec 93) ([61688127572860260706393302854221731686687219829824322225599625372, 25984780229877919861004160337829293164269274189441947914491593174, 6899092549911849924080012283084784645187917888686515053808568960, 95784957055272111513166780494268077823853907409080422154024291922, 45827192716660323293800658185483567674284330555890703199478855699, 18067372344135627081147473578972692427898047428178522651709572688, 72217599116718928614741420814578756323615933559620648365731288980, 9426012608883699001999403007428803535131568734981432624102267277, 95925486074865771115205595118147208211230463348329067230224609378].map (PackedConvolution.unpack 5 93))

set_option maxRecDepth 8192 in
theorem row91 : Irreducible (OddPolynomialCertificate.f 5 91) := by
  let : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 5 91 (by decide)
    [true, false, true] columns91 trace91 [(1, PackedConvolution.unpack 5 93 1673937946020884612616791570622630552259336292962363602949924168), (7, PackedConvolution.unpack 5 93 405600469856348868067077022210733726832838547651809224889220709), (13, PackedConvolution.unpack 5 93 234439801933764356113745470789795241129194276892103911104459755)] (by decide +kernel)

def columns92 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 199 92 v (OddPolynomialCertificate.makeBase 199 92 [true, true, true, false, false, false, true, true])
  let first := DensePolynomial.one 94
  first :: OddPolynomialCertificate.withCheckpoints step 10 3 first
    ([176788884841985250888659149504039657410615940823979377230265368451573273135268330444565475712762641211312882431256582602375763682086112403376513856964213466950479459242551065429871263728196959279533414086204764778015, 1232202347258795533514853765958690840029876564071270686358779230898668452818679256099877775865763800563407480148839115080013064136553206532885518909286300496698390172363554391571966474089355263221622917869771884939092, 60041695767537606996644576821709822592697159734770601891670052364096256765288048417471315708048839751103103526151842615437923160019533729849219904574600224949442311364697616354117117266035692120120537620809462439082, 902411857070998776593944402069240683923487366374431432395580324240398828683321287126612946417108559352784339654831348868599908098685983914897112419323680160384566071445140906586549107380090058106612174859972488024714, 244149823758617053428333902155682795259788417081953765847787097193252451649531949979325934118696453231012199777834342722806456830927643691118754891775350170796629992906485251879281853187996216528244422341953717712217, 1203367278814798859950213249793568912874130043703730475407607004682963266523619277868407873385199431710348128669481412771502047211488882938045331114658192779417013801555137487693762141214547621507980286078092917797572, 576065014554362198782102416934282123187856816784184160325469574582954370305718044157547454234145985191568805076867758889837930630885689296802312439260924788635762868653523964302801026339384616412169482006482157742904, 1177224420061474192917201810121493934250645109926196168471004538688857995290942907292090313274064989903976644676601668913420111061414934045886309554974514623434043764089874196506509911395145077765438443582170165238143, 1150958349902176334428810668881518465316736921337416873715618339891881817103867044945971285202984335733649582412026193205767159676103527006709565263389196096224205362572119040157154816859483683287485576793156598311091].map (PackedConvolution.unpack 199 94))

def trace92 : List (List ℕ) :=
  let packed := columns92.map (PackedConvolution.pack 199 3722495)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 199 94 v packed)
    10 2 (OddPolynomialCertificate.xVec 94) ([300570434976908096810220897208706720109812555485853179549560878836896546721431302068735144455791298786239981595583060249940464892683801835684398190485005564012623319642298290037134033066622768673918109068847274043660, 208716594055982354815999260428678211093771201502200189470155784321747346729613257883471282539101683371407652843124165890253105843484900615195483903152388702492045582870707340744802880624234251531099185526850131743763, 964456028774667030128362268117398212772557902112047647231436698698509846620426127013545226094103440432841482912328926675677349152021517650528916827869482368255764461215011790745578121316106876998602748530887637362607, 1235603404082120792822731571948152420160230303717927149710483955340727589853728253782333251028630192485061907382600191856275863448506587307608062919706774070069620871191280238151596518085003684101611001592792120994500, 938885046587184630260414480170425782629070954089240384592499867021515244405241092297014919476729312996627919771173322805796198456493372355700176070988293233756725481434804375587103980674887906865792376266715934630083, 397955981860799486707202410213359468661685358711332517332102879139428641154627749430209525033756112393337088707825236480265266510405736243528453365494150739833240701468368967236902274657446974372020238140228842246500, 480273761879862326135635775984853151674169952626265708962452067914940247077505619994393587963160860604243348737405456484335120784083613778909015708082178755682028343543511713522968072869581473251430752614113452420012, 246376236664009768239737310116193430582839783722100370685638438781151543968252241617931460750599364351751419734032408177299876255203126251111426797307431903281908785115364108187989487923381524977963051299508225688971, 189389239354997017251063368889742364261636814109299641142270041436067083109300758351155830940028402746191605819783984707508225048155424192259498881557181651219478154512369509869783473194617844631495834626758167838495].map (PackedConvolution.unpack 199 94))

set_option maxRecDepth 8192 in
theorem row92 : Irreducible (OddPolynomialCertificate.f 199 92) := by
  let : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 199 92 (by decide)
    [true, true, true, false, false, false, true, true] columns92 trace92 [(1, PackedConvolution.unpack 199 94 23898030880275049869642044403498124623608158698728330649774559619032596336333603086961730135294735180853219866842195264494924423656348006144159279634140517843674987670416650938835275883285702312381165280943732611), (2, PackedConvolution.unpack 199 94 11773029278903041320461833689934655003082828143015433158777504993902188562906200834486873957281123684789474843175445242266668696488886087036502679805252814256260265479967008255599007125792204083998331138379054413), (4, PackedConvolution.unpack 199 94 18294745440406300004140081342931806385124799884654251837648509110710063429359508071188051848729198831042512281991303438249583291037515493099417472509340068850582811397113431940904243646755891171853526233445600185), (23, PackedConvolution.unpack 199 94 8115957009516255100776585430563968541614747254082555511803756451723992597191809681600972814870268741164937729983582721075451246170198937547732356495632040943082210096893606290314128988800400324707245374784953310), (46, PackedConvolution.unpack 199 94 19269397000979051985111208721024793157851015090275343554587512455220758209999103684262915572240961416896845436502367029991297380949840452303763900014833495936720627645771878868860299876566696238989633407217508545)] (by decide +kernel)

def columns93 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 911 93 v (OddPolynomialCertificate.makeBase 911 93 [true, true, true, true, false, false, false, true, true, true])
  let first := DensePolynomial.one 95
  first :: OddPolynomialCertificate.withCheckpoints step 10 4 first
    ([28023826002036522846267874574788307450474764899713290327054269974661751009989749147220638991055447527281242898918847507231408753166388248018014728043072470465546696134251201078669433289303219129387092139391003165364484323023903712235630806664639530225349492791759019828458154181098, 3949775686704281682716552907393461953904521825489750840389365533057609939518907840411270871723795855838178618254054723822636007028103107795677154510791579898103179639722984803514824110793043042281098612803890147888447879425503061626424412559140351324593146736486130002793501490269, 114875335373653670944229172031605618319637099286720795350747765459431320724992126583486650055839892250151862240417394688920990708080841927522219792839490831861252000341641422467868542118485772354465135697090252226170517504792773065677985287236410718892863266730237743635444945964747, 20506366262719263232159824536848751766784581535112848111532623005129102400569733531861644064933522991915597498958180761125285822331677362712338311488380119000062739860550448272568389042726030109533329256632784361002200337295941825964991775962123167319180196169239551253201557578509, 68188421727467212552666048555214605211813596371003274380012947862881589719611029818363727984769277924092334251005174840502896969804206041615203346723969155116432780653149581801573718007290560902431370317080502081457948366232432482094243434993185346762993909099792608746992582434094, 118341282760108760082007047328604929941497414919551117905131377427069132788492648198662754759708210652035565850685021584498744022331486564241131663839705067274847168729356816132726067618602686583008640562629734681446670889421109234390760564745206217876839162967025749512354034171245, 88822703660178237554917493605985521238039896731083739237537988884120910863006170109737445764368753137913558835254591514961174514636769724772177201344242157355347198068616849581677572020792367110480774837477862536262604545471714493355773983650303206042862133601868573795449003771166, 68389776696968722080805485018900956752965077753027086524757538120468654897815488997874440632025670306311760378466557919484770945096589209181718165385894329817975146394043059256171924504437274015801832088781356152871665744778014035576391275241894268486920058692334204043609246444286, 125946187656530949095804044765292442677542857147696061260765260805345183197097297560746003112559672307980917353793184156405284995102128117276028935537559927945424437617831003670304999576010976026912305432035750271444756304319794576758924796490523234847590921293863229018265959221562].map (PackedConvolution.unpack 911 95))

def trace93 : List (List ℕ) :=
  let packed := columns93.map (PackedConvolution.pack 911 78842496)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 911 95 v packed)
    10 3 (OddPolynomialCertificate.xVec 95) ([118637384357426842619673154513368921100606489560617088416562092906613944719225202477791284071937722588899622787866404080789915997177861420020906751244812489347998614155345037343518291607915200810412957435416997891851116633095042698180804743101535635712883526056121342099949595568026, 22454520090433427149439998701023869572029987504857983200615981388072019745401343315472341455619925391274317126669333875705987076042827026287737703873420569078884431230211785856604158669245622441738340992780763721837063823589686175837314886750051959465507611780126947930806111766690, 69330857356677916199537595033018736151534685911393201480435347947339422761531211273017246370708718831076297782451901815718422367165706775501732271731431945828867282995083137190166996436218719139591229076156591350513309697317797108511303037582358271945714289293994530051808562066307, 29262697297940008280761674816822788129992373662771155868273665078865461696013097407640817087133194953070301236472558156616076689110079129412491986331877205411234728955314766281431317049856515355633123799701815296738121744902258967857761020450545987590451372433104021265609403890132, 67196132991158205430322431815444412640928118806563204579747086852291308212177085810220031036094601327107282737096286337867750202992687035939760645325119760906912451091804128198638091034047558122463103268201621842369931749919498344349460066621251384486364842497186839658364217158978, 17560413470945383292342683904582631840730395080949558208994225732291007319327162587716062755836511731273071626914196127696504710126231102837973055059973592865174949409108242923129096159421926038773213127906489763894523742929100314147204594076849163692377084011390648743693587856095, 19452818571279693928811950398984956252226927761406160012307953683114040359244241861076529794917388029977348282675397439041961046087247352344811252296476738939287381216956656880266785537166880433047867580127349444686128771096575986805555618589413264550488248307376703724215981376475, 35766913796424481357770506545677378459615087839044553467119212696577403459548715656196310795688632592275981321290869491510737971581541500540190592330331319425319027714152050035733640251847013482254093962940020061601121019589437153789043984462425721911803140837610984281399764887167, 97385949412915217084841845518694015477419183694362777571194010520852652328295452036675939791572885558540055759903394514319418595679471036978209758390759716158496075884245967467395663331367256454070905250520440993635458380472384190221093358799402363788027530010247271737274382494700].map (PackedConvolution.unpack 911 95))

set_option maxRecDepth 8192 in
theorem row93 : Irreducible (OddPolynomialCertificate.f 911 93) := by
  let : Fact (Nat.Prime 911) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 911 93 (by decide)
    [true, true, true, true, false, false, false, true, true, true] columns93 trace93 [(1, PackedConvolution.unpack 911 95 132617101504780449598595701467677537470931128850188749029028668545426208787779785266945601936014508682780846201505751102606500791655573790355775282799701295666276287968221606921624923674670546370625973068190989975906443273224018554837616164197446796147445366745197647639373476), (3, PackedConvolution.unpack 911 95 6284117834048855047325375407709504097260108443781448355863011255231113134848490805525285168374769773693427653843714026735985496730100561623225828348291022633210113188309472404773629288154418728796325164554223834174845299758644377055788621913323430451836791309218546352459977), (31, PackedConvolution.unpack 911 95 153831557952721389514629529247327729709501592983151474494762461957232724596291073702569312108408622993553578484938958309778099793088970220848713848054641361724488798553186998385435909474961290870245135493315141350677419226161577659535207368561160977013376785955819906879294025)] (by decide +kernel)

def columns94 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 277 94 v (OddPolynomialCertificate.makeBase 277 94 [true, false, true, false, true, false, false, false, true])
  let first := DensePolynomial.one 96
  first :: OddPolynomialCertificate.withCheckpoints step 10 5 first
    ([2126909219099674898227925011838985275544174948654224941251756116188345878229643060658076358527840257478186081183869916317391750569742802689690247628253785623086012797144882871925971864930087744466416517199571172285667102696591540465118, 2820454453236980306633050258488105091295037212849333388908362553875816161930613471791459740901708793960383313911395790388187231819098762163681324316771612348589990210768059424071334344244850357754040156112617297697676084981905813820961, 352923847584734449998646973436206280739694192996503026500459678082220379189080604344980690875130872441246552467975489083114002662915215893123727145361512710171896855848930724276009473089158473469999429274455161497452965977422640607905, 1059827120571387137040670858689152746049909247614081566134249463730160610337404985156139170098469021885457113903395896381246192492762318032414886330362846472152517618542370750343582039880741708865012331674486502556524766042013889407183, 30723968585516039741378984781974587141163874540036502035725063308235584473820490218969633761916930270630971570026004300871392080723163735344579306632236953633516979948266767611769406851884664238251283355169291133865760026329736604092, 2118977212429612720786942951427207423831099669202448225164175903889613429329219982552835264454086879194486935593972843467206225613884832751102672492773033338946857689181904084043179035576141976442431199150629828363799824611330779922919, 2485079908749328218388927004551095762868542753007981559382619477178392650857446138876886737966934506002583845810348532290093272813942823194520682207085660442752550777714521902396579565104119345899091787938891612480128403417261097473, 1967819145806331641570269174607974567752197863882426290209712122220405461694247874378061168932213143981463095551847333783078470091999476154188819459327803223195231571772477103305080451095653545618086499299212043388764025755884801914180, 62729082936463650479276668853696683292940658318727080169034152195586612723923477600310522389184301359601599983290451733517767843164469378264643570750702574799400818995660758359452409653407973730721430421430354359841093363488736333356].map (PackedConvolution.unpack 277 96))

def trace94 : List (List ℕ) :=
  let packed := columns94.map (PackedConvolution.pack 277 7365985)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 277 96 v packed)
    10 4 (OddPolynomialCertificate.xVec 96) ([1136324368293319233803973177467823088266750587459822518442705469543847148174688279455941011564565154293012450290890825105933186694667699451926462782203720608187224269688636204034598931460966491914058009821713637348170883875528976071, 1980639568595635762597951819660813166367237896000345337184807456729970892250792380948049923216517105338381667893682846866106265263010062043480757864615037137504163077392453937010782200299645588723860369476302030819431684739463109445956, 1216907336535796874794179193137924020851412535287973591039035864499808815542912844879967211098797874210532286776247919846325390077890096790617108578057802188319348944542501158709698755510650692369449327858355415873296839088596004289955, 1065381256497106055684008686726544663731176563367391737863460266297974730133060914876157232370876014340728923483481693627610368540324957156848773435788079401000748465877908000373168612973161963554557536445510404936387791582878816862291, 2430003193539627116620583881964472904621169801666971934861091378367796377370850398038429006740345320158742121417861023150079914507606025249515526563384233993907765779099894754734994480152910240955489538412973962973797502016444569244619, 685184340336715494805839004095584220892772912627031915721329794216127055979065099518595743981859633037963411123776336286290682649742770016301272386486167741982783685108821969766171679204634864953792688597454547812415686870470195562673, 1170447098330129122213896182277741058829437002347997802781510167294876507062205826528283561573277421303258342951030097764865587842848612084519125798080321796862207784806014406953628685113882242346355547861307650324158467331604360901856, 344452632305617377701977789473663058946855826580125435096643877246827598076076676013717892476685573542352856704521000306651315061409207931561537489087944363579634933171753577948276486809450810020168989232282295925685055876752178631201, 2489998575383359490307821066228846150039134030485619179133036351191446606822571883529862827875191308740313466362508592550179984714581667820403661922149999707440746569439046209886913290431882866258954096147196692478837612875043265386166].map (PackedConvolution.unpack 277 96))

set_option maxRecDepth 8192 in
theorem row94 : Irreducible (OddPolynomialCertificate.f 277 94) := by
  let : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 277 94 (by decide)
    [true, false, true, false, true, false, false, false, true] columns94 trace94 [(1, PackedConvolution.unpack 277 96 9458390460145333438230445559524381761029049428456024576901759741267436547720241717799287551184124469743937182074194598583112066139420527433229897387761890398257707008631604922955824509049576375921289814709659934600561289235816178), (2, PackedConvolution.unpack 277 96 27521772874328847557380115074478311413336644285054296645561715415264838004307306656044291640671184790078978178567181414809812704278079615308489556276332688120715722811858297230412620195209921965676083705005469442834864035875397386), (47, PackedConvolution.unpack 277 96 34763976071551924046503385596926263203927508619888827063555627425270807124176002508668875437373967667325621568088294579900454418807899064681837267747748057281833376824054425835878325005579210703300140108922383335034311959151792169)] (by decide +kernel)

def columns95 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 37 95 v (OddPolynomialCertificate.makeBase 37 95 [true, false, true, false, false, true])
  let first := DensePolynomial.one 97
  first :: OddPolynomialCertificate.withCheckpoints step 10 6 first
    ([11259120686786456246884237079619340700208179636607258600408035025778832890410163531206355507387741810337404913048246011837489799583094131259387681660569, 20010433400414327047267038831007621505028177144951483949557641936013217370931361578342176223562856193893982181752528908391343684893492534537233447328115, 87770385984035307196722688443070693578423733221154177428794108784253527262728463871520062136711535506187671212470234187976174016851911634001506373042165, 96596294901839069595857834451209912336337860764390242459021339575986211012838913326861067508066445157720685702151152651899983889296230045146660516440887, 73559527119370713652045471208953823139124620803046188312908555560867400480267895288918799694448151652291146331964479265699301208345715696924423459919671, 12485245191085626408479100525312563889375615267226050354897956664143394879809272964584244953650534908486623306377831475516884732077869253139913440221413, 22018746477129817509850027702458413972791343728185555965105647463579942810786003526526602864667531200586950372924046610989073111547182556878751667951211, 96738092732415404671142953165992243633771119727426328421466394238657687843025262062416418869282935256464250589390390275171793818100327284768290120177030, 48950854139617614041684863720619312094082104204029522015452228711636134883612445517582345781647717293515659444906678911292419491250375599347797561340292].map (PackedConvolution.unpack 37 97))

def trace95 : List (List ℕ) :=
  let packed := columns95.map (PackedConvolution.pack 37 132794)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 37 97 v packed)
    10 5 (OddPolynomialCertificate.xVec 97) ([91164740540831849329295016269933976871188915945715088874936854651679387427321270109972029133744446956465343373751860597312576828047814341948258589442996, 125899349338132593788121950301917523974515076206893119504254787912230577404219269427414364625839336332722282958900554592677538373428311968397136814488323, 35705404556838860545705551377651135159382657044711319285628249228848307637201497289942996141207564085016601009467002123207837525869915384821861646988240, 11207739262556527062377276931037243618567072451722529694218313159823559172808421665656458138926180238622902369682506837733284907544229994112921469151983, 85822691868001655742562324539749297116867868549238962849604944481456501695644465753735033211626757103695382737914042942733919136289463316148876716781184, 82651848308670404028237074112085871428248524125973232095879967705790089817613331124306830167199924196441649957453591896180601312488954257417760885847447, 40660590175417482493162663221959599045662376190785354208489697123097787220577311587700428991773535922418783213848643121442978364151208593169503111224096, 14240945358427218011248527546092782804936184107590182767534431799698299112140759968837716254338891360366733735740714832452910609885195347695799449980624, 129528385095961069126441966659604722646513185393909849316946987157392151808798070565557813678819980129248880782431954215369963789414585660724827644888878].map (PackedConvolution.unpack 37 97))

set_option maxRecDepth 8192 in
theorem row95 : Irreducible (OddPolynomialCertificate.f 37 95) := by
  let : Fact (Nat.Prime 37) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 37 95 (by decide)
    [true, false, true, false, false, true] columns95 trace95 [(1, PackedConvolution.unpack 37 97 57910516117552238899590002570143070674649765279050389940973046157559261947863385640028304826203393489390115003826433322744118159246829711833208016091), (5, PackedConvolution.unpack 37 97 94136932716454315149129001825204559091997888666496420514521847802218317052525681857105351481203942131083354977059975410496021527841299710999640725299), (19, PackedConvolution.unpack 37 97 3065068991915105148408783892479307403850671424405382379905930426271417607129020988260549384745004311577502931546141889286515461192240143427249811875)] (by decide +kernel)

def columns96 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 3571 96 v (OddPolynomialCertificate.makeBase 3571 96 [true, true, false, false, true, true, true, true, true, false, true, true])
  let first := DensePolynomial.one 98
  first :: OddPolynomialCertificate.withCheckpoints step 10 7 first
    ([795656996468559064629685267051084547005387676114905527471906396025939598469362182891994458858527063956751932776182127331411225914082553458773910820345974664087733865217007603080267955758773436551401189359062268638608154839033552339637778231641810594924756589656757860914193839170225878175469170920789736902457472813108673963316647241330865093433721, 855456551824864503085852212153573694699468542749800949738284102171552292148989960698903813175987676804243740499324559146039535449243338385462912394922279411823748339689007725055323636807770335111305517110591089717443786664276461083391437236407480611675522354888603379625755092836894209239805174484794218035434865576220545285153307340770189441187821, 150572555007622694362806481211869024358515636007543058411080113001443850144501849721538718715938456254233634730746401113005734647365272828631431269711580445592239949984029360260644628818200199103246036491502911574064361380299513556277461401235277788392113538360230676662845952252150728591383583437037338884222358134317658182185703629285981590639962, 1133886328843025931473078507893955633503089359494717287880163347002099171069631330755106976332702828750676511976251472010884654019092751196001371112848986051441580429572649390815830598762635338810098892068368734323778011394832916000154443951299869614626376274640703519934949075947474812615950209605264105605849886475602281308583565878960235373810112, 1166957991804127265307581643883152366559177698420214069733289384577177554498089340207928464572335880048640008305778506542155304735677995212958283540741700526197255535044120315949375986199021049874253243731277020567218487619597209803818225693304221669075825173412735648519392554313251338598521533895897219590156191843499449291671971044827138106483451, 1453378530347677772417499253033261615023445510750393190191547953707920637319593209123454485189346509480949849079907517026232814878754655942842140071232224652564464790249285072701869078367625319012557558096545509474630923232965856103150060707424500396665520177895579390406656054140985723558675095582344282240008740204846964016808739011624654486504396, 1077037835556244014094230203380557933233465850497471997496484448668287489061799560463519119245647863369613696400984184935513351867322260507356488689145182746927092591430316096087380517176216628865891761245816596817926675652967917844801056800314419289072227576244786515704552671405520556945193155816065604029544637905219067323181177447460237338746255, 1042972776734464488589104522718177552229082746451539630137497761382046219876036223686597558690666222137395563756045805022119671761650378995747553788156402482084022507831725665711620775765000176163377972923650593065894065905309181557851609963254411614069293936455329752936224442126054480946824148646579945798637324545175493118266532406455156234196111, 434675738578732599711668010328520988123925997743338887892779978612864973591813089112334329373968808480471472192421920490351720398511396598383341524379731450717162297276185552481981537621485813088461686394659078359663122376319005045990261303573992899878639094791835519622187123128346254808072983100687677075917880709853608409071306568899210645421958].map (PackedConvolution.unpack 3571 98))

def trace96 : List (List ℕ) :=
  let packed := columns96.map (PackedConvolution.pack 3571 1249700019)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 3571 98 v packed)
    10 6 (OddPolynomialCertificate.xVec 98) ([864478253802380166183859853473118268027113466986743197393546219240107847102093484702872171732603420872298919704335708875920476828679689128206426841077603420665418919097536649230211372303135511938047140048490346575602913770904356662610160528122896642220338811316378969184812342876278180727108444780500026454162734528565976195157908331240417727831470, 1073476283430736698145916177372284081638413341666008381611701920798718647483483850143952660284986839093493566178318418469685538934893634835049140767916288887845183868575098979875676105207054728707224813772392726075167684097655021646341087527616325819505444910096586998653925895924369308189045562343498220973392169238894216553715359356412023692449013, 1211001246538679862334840196877111469856569603068934609263026192248722772800423764376176663343529292597682703893311012420459037102120289071761937362090511356221542948825926420312955081528551666044747668310817030205637723406308488429652579663556871650656561469827916799222592623083485346886186838698364402339234640784177809262038627880813043023610702, 777876515472238433593170239542068751284781001805627813905952459304123239974841719208684191293643212745068233075707995945317956802719296846359958731022093739798136865430476800122478467894417320013672011071564940925917811989418637343220558027633735320765361606773468763114742911011574784308293253365117971443775038711832156992612403287850580817684116, 1261814734502747201785852270383616642502725252159470273704937771766260495127534000930915517821149144983168382998953794562800472329918765466287189514886923752913473333233628076680871152020629220594604853559055211220153826609501120294380852040172699626224453825301323302641553816953022333473001839431364172081086086188474568659649357463668280747685730, 1213709567368569838793735064659570126158244142687115516820235840249391266488797555427670383569228696587216318123875095829079123665977412185066591884592641780327410058874260933489121655546669853968473075545176611244390445722838570002606696897037329667525354700119350409392003828736256655766756925413216551311589007002721870888587140925430669259797082, 605649789119435713293948704999145824691484616743101251357143847026272401588064872683201581137269519484623266298423930188960410874502301406230312715356093841811786483920187059496044593919208053147506138335677006117057046920435755472566242946508901788172972993116961096281481887177876367814550877774939422583756266911021770738968319601247580352938188, 235908661070235603314834027219372606689182846431624181563237409799641536622011507797407395861468229053448588034897118555675207909577027540164162486480932440486707288167796640472027452937867145584186588764639114964404162781509892801677889475334264260092157065849907017849088894665099668732598019548140562095553950584500771671453842071031631854840542, 1382792828044539682944096083364560712970789820183759024946395503044315781993656922345837727252362215990897312408822864115052774268248543984795882399491802349599977159588913393183314572252526829029970078016673946460338077709878201331808055412078083087054018964848461403822320006240481153361070115288454293520461768487310923785948771719805986842916232].map (PackedConvolution.unpack 3571 98))

set_option maxRecDepth 8192 in
theorem row96 : Irreducible (OddPolynomialCertificate.f 3571 96) := by
  let : Fact (Nat.Prime 3571) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 3571 96 (by decide)
    [true, true, false, false, true, true, true, true, true, false, true, true] columns96 trace96 [(1, PackedConvolution.unpack 3571 98 97956562729939790349878160902600875293747447353688272034832117958435778569114615647075791754831950419981346209977721469920006850445123545818580095076545433240287462543877202027563855375303822749370849753443598101311045662052848704721260817072186719594176204813651637289414744370956798327299296090966617962071721874927967334084065298423667405), (2, PackedConvolution.unpack 3571 98 114560255477415579960231394791906773424920109768210222550134755579556586140656875579376843893799898664228388243060410279746328636223281343479723488940008642081087204886808199264305063982005821920062862495147924115096129259755259606567898261214297606497632657635287948275793675145574003756228886694652555422248253317299296311698008096229591661), (3, PackedConvolution.unpack 3571 98 77828595015874162794928295091410545539232979075463820890772304966600806182884394319355055022145333201534275422607796203667942581968254925762596030092375196365187329985481777446500365035126053054109810812448495681516541156313904394880878843411674843953568657965201992082470025167834005816147111429279158335524198115552378613413989583968343251), (4, PackedConvolution.unpack 3571 98 10226183797643753980029003676541584858558441931502855128473590997674109028012469446925505270913706436693760980307202239971804745962270317637543961589178578207793276576577136486430832261865959592239363740574479874634748660201964594612440693474748789684259373616949448641667887286999528243949793387825330211042552904019515435700116120054851902), (6, PackedConvolution.unpack 3571 98 55714137270399741598992221939159155892017154322112500865376207531234798446491132043677807862284856736938355941509670825944362966223138049336759764301936356634475195526908844985975008676580582117126592016027391861280467814895005353980349448978923357158823356558880164381482662420961573361630208882028018668090957164242043079215908310881253252), (8, PackedConvolution.unpack 3571 98 45267411908039091993003194612356977922856229012780174424534818157614805331171833727479844112841076115542127583524285766869974015674263384176623001188351287682483841227008164077241444258539319289348612247982265639826278317378243375192418030838756442272866156387657209413707770791996746943103452726228183682365092572976046761039696836529766164), (12, PackedConvolution.unpack 3571 98 16424140160461431643980144817543568754308838232216533905155027559625339997540331159601842912945576487931479723857724895250521776689391682055017717724596977505715564150684344395417173073710949431650330574663039431790212407656329387970798888614997786440494018881520655227873022287800302998961019690083555491804394497328377958941449772593275332), (16, PackedConvolution.unpack 3571 98 84667720575348028841975715313966918327355287572814894728016332775212941146308264087443937718845461582664451982368675813033500361371327432763945139780695881223684861831755048897594715927256465471048842972868387864057809394025507244769417236741366651937122072020342183952652318766280986266917220238221163136426201013016920472988015975649064125), (24, PackedConvolution.unpack 3571 98 86126584620738631296142551173440619873448543930031221046650977246567416492515448859737307932296979232533647554756661794303568382220327379623179851174318653887188648179341002748283800132190232679866385226054375070061744651551626373199869814385888532467662140325514000032867801023986159457880162211407123052761884079231019968671888083971636998), (32, PackedConvolution.unpack 3571 98 20432286213385729175333453276709322410505575315170546135050124235033548130433436024600634188056147700670816137521812182905824018315258865845234957355786531994536558531375687660444649584674695683211661023319195169896963787581418129118724711078475082322574552421259141494222828620660935527977950794886604365872757570784332434482612923773419728), (48, PackedConvolution.unpack 3571 98 9107346596226217676261342992483027771789742613528104436709232263447805247676718470625804217258388479207090495911039556375330080033097467506161264830396187173765747384152918570920790251860982905525198417915725457437526820675097364414897016148197804765559240536973215564629112769634795407956693296051111131515339508340258025855832310166159320)] (by decide +kernel)

def columns97 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 1399 97 v (OddPolynomialCertificate.makeBase 1399 97 [true, true, true, false, true, true, true, false, true, false, true])
  let first := DensePolynomial.one 99
  first :: OddPolynomialCertificate.withCheckpoints step 10 8 first
    ([194083760339070623021003157209091648596630651484664457954659492102875379531965706201931773320604498006535248639535979112539233934282291387728470628131926566873008702233966256552407338325700555042079025219401855034126163642126532353577076789326565200281117068494829418067184120182614382020526931591380298869755820, 72518105141680806497325253384614748853635259246120640558701871310743331575073668614807773232751211087342652934119996649820609577429489385581786970312529627214066844801436317874998625318370036717345905835725871073157660235108031270441722813367528339344804265703573812955721909223055922261659702730306697966633183, 21079610754539943933321227489471014548754316976933707945358941082747310160632973851361983148830326274449230270357090412404126179294407121858453650819318229975870558193098642629821368243077878870212221532537608827422097122033023439201334940455549633693274563333435930807402240268984541287141858943415890508192674, 223074746420285943093202516043312327676966589070491258500585540342143039896791835110861191178399216477631770953023336642411162254268328292282048950837989178588342352182469113638972499991693867959172035932552084294780836202146635039334555085792827809222360992813892915775911903030424442163164519793257673547421820, 207353034001053558839664708171069449342318869633978684240759878439009629595163933206246633558808441768150673538556297880639219033172791625736588198573407424866460879115704016864696322341876495832461802613545387017729632173105599109994643073768627762382733851070874205419574892137735786822532750527768823212077835, 206211359621473003142249129918035594995496006177482149876798361271089149900049234924039459737823290884294160056099439155810502561411679353892549563742212652362795914870176406198919190194226258544469281190239334454982435995657617677571302257666934642139511316116377749151741990527905479103579832366553838758234369, 77257762034881033761678244908262165100285499288992744606862979253034220825862528933315847981263332048667277017979131665016272476638042856909976858740819922549680281141712947275568548582948622263363520725520144398859518094602485536820932771983214058372387998156078488491475923974105758849286912848447675820869587, 235890133964393545089179680952360115267602121442094374269004489696020980998507131044684776229691221638487499762879180569093932882012137820074734908591433150810876601787585204205070789847669309192668873801782330646283707260351290433218656795706471495388432585152020307303101694178559471243419498318629249207667826, 43901034046969504796215407665552335177685996748035976630569834000843236569209643934192932937736753748073739096031119699926263401893563407871864982336944581520326165270509819819985320871419540549177955297060302210586593049378550290105401080603605850967325972095050831026222929089656238106764155634494699962343666].map (PackedConvolution.unpack 1399 99))

def trace97 : List (List ℕ) :=
  let packed := columns97.map (PackedConvolution.pack 1399 193762900)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 1399 99 v packed)
    10 7 (OddPolynomialCertificate.xVec 99) ([19902329628626551148450566888828426573180514304298062114853804758255697846117679956662999484427152775755531232134700240767239986459799737672182540373621971824155727445095464877749178489400472277398215560281953373193372823269164963239370600207427889789472422670977977662748823947751034247551842640900980861712323, 248595170614243677373135152833705633431996995150744379544033545665710705205113334472365716692630499113563885889444139296374324935165975085952377227392609900706000136058425875346813257077192086497916391536289030920949962325967730053005344382097736817479204525369380450300569281221136317024644584300076589737413878, 59800405312307503459323199100693428877155090014332292757064470134028990015554496027275805926158176824256373291830159929406357619889482496110134224385516438791997010597521241699812883917312453388274968605245207496342081807190578968515197510018356915876034635051233539731894455151940975948908900200221597101859302, 114581691416837135823989632877874030684034985500010956799351182320031905396368496873925558930639609240877065253262319565492645507639751437303963266008683863814672932766393050227944273485242269490637388344805464113709352150968496982139756154851363829084153309815586168789694120947903050431638516987963867591284211, 244756710485327156955693957406140480495927015571651568491700201090234344451617889423878478316830220705152533096850167120242638674752303083984903969195156844794771161968787620420304677065620172417111683478769688349644182479121769469970208600139971093642024614587356062231251763917834912170787500044387246940378758, 184766044732564156477785215258849022812947973820800929977873682583814746584511741088815262671671975052046106801174398467220588420443490877871586810282014005836358354932558872282401693404506082605307443742956998866694425046796615447193077207288000444908997023878288673490398142972412297206847690124958216199657118, 119968439995830144917966664975815437922815193713470384180688869545835255691929846650249133875354475569889326515246979885290168992717614842468017418160463611179083688208869107762765635401592403729040984623995347204447833610578754679913187738373973675205402120536627434000078444548584777847077654377850370824554783, 104120675780400475385500155741480935037891626269489688195863179275905003922711861508318665745448634876014065061565715190571886920927027957898492353604905715826438794660463237106102376225672654712482958764673249682482000665469129611666168248476017862305613347467920120577225378978911163584375282946850414050696390, 10312941891166581677345485751222123386638135981273797470949195991837392291183427509295930941833011781635303817031604255128050125047592087325854155640363315895843775117341140242615530059288652420092769916635036501142928914501403937762032468875300820372538146944739957547418298584620636133304936902854256668540129].map (PackedConvolution.unpack 1399 99))

set_option maxRecDepth 8192 in
theorem row97 : Irreducible (OddPolynomialCertificate.f 1399 97) := by
  let : Fact (Nat.Prime 1399) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 1399 97 (by decide)
    [true, true, true, false, true, true, true, false, true, false, true] columns97 trace97 [(1, PackedConvolution.unpack 1399 99 43930372121800755680851937189145645598227588751423445457308962704862507441981188752536811684227498981451644241512016095690839957886178111604995269687744294817143441166874499994013221087444447610054268890450744262359501384239433177028206553483081877421716960727008724728438352885928630678713354207075410864)] (by decide +kernel)

def columns98 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 199 98 v (OddPolynomialCertificate.makeBase 199 98 [true, true, true, false, false, false, true, true])
  let first := DensePolynomial.one 100
  first :: OddPolynomialCertificate.withCheckpoints step 10 9 first
    ([73188058264967698781140120092052496675726814639276134794644659303430387569269203939996200757292038819015959735132852755297272971792696644842846470417747364212198661343755457558352523329812734214455142315107105914991427102985084676, 56373310308478440294883847329036238042485636069938152023666426484931341185143356004173486480446308927633447957241855830434668851775219792657401309060104336478259034393819314631484634282857722234154090635690671712470829829444397821, 18699107872915267331202456203037800431590610066692847943788998292787481695342048433001667192426117487325423122648136207694831097055349911929123192052269697376392822271997213005377796861157862214943448109570397587152096366374310443, 24670712033520170729091717759018580115076735791149526712886730335792772581367886379839818671505704222506876751201238817159042561918627352330166560415833967877420662789023829621991813829369216712743219671045553333624201344097508231, 35725756331712376230677603940508829503981160420095660930958532152061454231114898074209781319300848134688560511788921950573125438031809850873375041577573664104905005116013921031619586089657944045829556632748092510615270734131563903, 1895458410456264176377198881619690978797028840013430452073063190567801372619054461811780845467313633596298961706116468947187118786571093917510382804710752358654149750167872897799576428408689739671367172405342614701577109035974573, 12286169638775929363736682403347775070950402337302697751510914490786499423216719630267600155171100733817231399334276742385690281174393071273207366129709972820424090612852631932906950176897612996193509707707492176183012822716754556, 65846503257605363352877979076395627711554330934315055518455678322948326199719324803154510998482853194201781304241832596792145746948573782516971160933140933186975596475385749635229152982927303247205850600058603309643444970027412389, 17180877588495724164848845439532286518177729404163144206147797066907261242904850082024841149674469197727841766853732503940228426517278513716029594316079894613335323450083863741873066294150887105536046385936491478628105441649308325].map (PackedConvolution.unpack 199 100))

def trace98 : List (List ℕ) :=
  let packed := columns98.map (PackedConvolution.pack 199 3960101)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 199 100 v packed)
    10 8 (OddPolynomialCertificate.xVec 100) ([73647500928145574770928100815239946869364889933926030669200266204025218207383450536466186892574315086890255427965490325250507389147576020646320173874191957452768411911949225054787761975457888408105450718785310287427496700242657197, 15182299548467895820515750460658452393587247019916903454504529844235157869954183843691198719904186821202834071351727365635061851764832175722719542655881135919789621111453106295576215911893764236975542679079193193815111458363937515, 10720796254066581395822892086633484878630922335627000449954503213373893776389573837607631955493372649209842665011915717635444859612085862813903600913634178338877744252408226426682522779495413295593721007980406693456517652841105380, 11318761937930526713201385099781763779792958811623891470254689110660584382397724765133637470428605035560879798853642327919499989573489288197453851239518842920692718617923639853682077673376169449190919357432961601126857396131170350, 70619991290865034199809225535132829498237740457766164564941100772474820117915435164384983264180790002112357612997625228638064551922880160828461785048035272266580232575929856817955769846254342780455890784870352539740078490346250981, 31626303302639192265920749076005041703610691493447926693584963803625229163425209288133819542897724425143439870317189379387250834537862516948999127718177015433874951483674378153401210360894826675300184593653343092508759254092252833, 51121667457113811231353687276859186402086481875028612557923658898185564437188701915161846442289268610916641180635551376946680976349455676182447256154340643424322649968451780156633885022154064154533849358680683464950121425617482817, 26842964930595339922135359895091734583038751230965837817917328280690290628466019806023233285912568805564964072789138579930653714021275713998463861270034423575852968982676010110353268856577989279663426178216323854252991178531828670, 15468987363618460222054915890093614293685426179927655640267882558417084047902134462715837682808018462453392109921599774149587854916464902481731231112885239966637595793559903883545269640029236429058533488063678512686718605872150073].map (PackedConvolution.unpack 199 100))

set_option maxRecDepth 8192 in
theorem row98 : Irreducible (OddPolynomialCertificate.f 199 98) := by
  let : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 199 98 (by decide)
    [true, true, true, false, false, false, true, true] columns98 trace98 [(1, PackedConvolution.unpack 199 100 356521424038694547655597212159669434929785401310736703109705956964423309826022399548276083931237743716783995239131666210634185340271740545210744376300289335677228334108698907537419104798324197523562758951430380132607621733420), (2, PackedConvolution.unpack 199 100 542471162633449472382796211499437973079815963315612208756847801093235749434796705134540619092632147405986615810951055970072079576738980131985061311199127334385723168595238541799924766206679300079359289407043439116579261959124), (7, PackedConvolution.unpack 199 100 345606829461787419246615004792908216623430507445933285334007516654139838837009144094972543011982471426880731142282687868641275447121677290223693561550827331219524040469075228108018269072789745851754077399382625558838443921278), (14, PackedConvolution.unpack 199 100 1151900025882760743905880330638989602421718351188045892557406501625247998060852339650005096153422564473517103701632777326090011417545533710133077744331866957774628157647190051739397606247914344946556699190786321970872656288711), (49, PackedConvolution.unpack 199 100 1443805765325177132703758817336366097849268508401866212196758758002793100319396430446530307800810775455874088921841201938180433328490236198416401831135627626321265267743073731781837358442103310353495034865820036552900149429627)] (by decide +kernel)

def columns99 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 1277 99 v (OddPolynomialCertificate.makeBase 1277 99 [true, false, true, true, true, true, true, true, false, false, true])
  let first := DensePolynomial.one 101
  first :: OddPolynomialCertificate.withCheckpoints step 10 0 first
    ([41590063438601973437708553964827191527421037386585330280943450708516165395167737761612091410490997309646721589757837243953220533505264389033944227103830370054127438011635591582570680737838729387753709709164032528071866065659066386152494635795164956332977233717104245653949220963949868833350035067685134263087543632, 24216590796221286169037745356950589690799983529384408969214666412990786254699749593697803170225122827474572876210159775892372335460561316046773400603531892434776709345658028315285337096716404577662632201980526779112780338838195654891345929312110466950524696227739471109164044111521041986510512627461924556576132294, 23043897989106857490195987963876247188042884021459327523547629880943596838663962401428973715388765648327283863630736279982307303626399226209685828148179293011484872616606805848928814757334401859696632606296572659143591141856993090259888167624973048629852747075853613215267606300663669408380792481976140173975909415, 21400563973525093650267794517918215487418080749028889422417414365381055409169667891608691326377202145103435050264610656074192487963914003942874003894993619056962546004121591237840525049965271429308218246278015449064137434888953106421490923270539703263358822053941370455699743016223591958343956017454869119797909153, 42375989153487282643485472624654107847529338720108615136615757542114457325593325637987815493565383537937782939518438413908146133042294831853338006345362635509175011005315344686222709825072780266556643807812350939426465923118850614866752300585810722137825946452675033520578043979342464197179366792421571370394199349, 5840136875351137952727690584009689024970871226344327798718416239672144368047535215467954226977508998133772685050046497444881005575203880397367823958615624367915961198528361812303013223205958591355779517176764161757774248517849722815314080985903909767093270669110386072365164563390729870251790089282456877724748152, 45970654502095808681203565315783766151494755067263221962775322577304370376383313252099097078309079994873422574665888503509222086544478027783873647219389551326646678028966207148588122711535942046490110870124995771212638299687643920335896858279915582551554470204342403485053283923409756592312859718209882946274420446, 8805858247210379009493928687608607904613182699821762285933082847920962440298146542555452833661918109242853858316108101588033451055942309896583267914850630127999317409771994312809994007854975152375239437215005963727691901729060689463114689280101405176848070777465563536412129556295833894817169454920776114503248873, 41133462422910158704941976366082724957534653387070309433596293375761726055018713196398397711830442257174379906843250931588291103163842136357330907360136534489509603143618913588959104004903946859725919289026049229671463866335023499561774200637241957130746180704477286462396588722929233890426890369369735360175435664, 12355980630439905258040917195423635510591098692658278056964066276192792119036427277543808508374044653847704617633312300928147526740113659726990782438285393201482425491209677517375561568957702239751506627281654317995683132230909362675970128592707968504937024482447729074247436703337834790082698714987844607612147978].map (PackedConvolution.unpack 1277 101))

def trace99 : List (List ℕ) :=
  let packed := columns99.map (PackedConvolution.pack 1277 164703630)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 1277 101 v packed)
    10 9 (OddPolynomialCertificate.xVec 101) ([12789333417639311573042001466078549038104904508943408308994359471871512477909445876687973351611399777495140312488523872198129355481334670369135988625669628013646490567012224834367605729862812151843491076432942754679394155738701442452392603546875299268892142522381739251405471954724422519627727445863833808788717800, 43040181140293728878130443955237089659592749683885778358472095415943500142050551429351026139682537015244855774606141672841689238280227921427937400761382153890508761638130675618597254422484545333255607398689853625235885436191538586327344866087503458241703233781083745356987848667065339581647791097521692937241940284, 5836722557652571999198289715754821730580266513553350213457673403204730212443737270524525924419536344655093281842114113804891514065281853687459126254381378131304813325642218396361371916701040649078950902519304699944556058207779431762169162547232351720524808189478441652307968501095809716898004897609213620983955991, 19249279461255671164715716760800283358643185237021527683249416193269855297855700754328193110954617363713362210617328939322913557071188852894990891033062277740920231686637560817342782238464328372640446003023896230060465309410478948798613673096110069903670691775698777934453902026101215692908546727708214179677389381, 4529436846152815460318912060672441695768267060842243657952179263759076930817879011206593560089323489790912367220774930744303623336726436878171595940984697798619835746001665684260675665525659744245714529369615343952716057243802780869565760623194218888079946046440265563500914880009967263668109065429320318400077989, 11662425850744508991980132372290167010728509061328532447049128063816147807210041917402876607143458977706144253350460075948641393893566074258758740478517998927569453923958763976007072003698221537002445808344044251905668239028756623285463831955437789421459116088943245452261403307737632178724592741163122115249051460, 47739850078329776151029181569965600056485961820308551150805465456650956872909553452269712589557849697271362198307473427314542103478525743498852105485889914572505211871228754574574193948820325545757141519959954202209193642609231243034543034828482013916403792998192973909943231062088596861113372711531706346949341018, 44082526247692842902283771326636639862830031726616166455652819825914163046654300203994373419498459373171937428657230651946532275023338452615266400786011775398963614002079922643650447633983800546208470638678726840334236501529633631123370547995122751428460589714901409634255748206196897872164956461811044555894161345, 17272721678342668041052977896725673701701936278192914111440765087210528579467404520285890189508160707567306441099552045963792549922864976686609157536240667468560593039888401575529007802553043482596740848770198786824818022340474994894890433920001685095552242820108566325157023376676903931048845290771036986242586481].map (PackedConvolution.unpack 1277 101))

set_option maxRecDepth 8192 in
theorem row99 : Irreducible (OddPolynomialCertificate.f 1277 99) := by
  let : Fact (Nat.Prime 1277) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 1277 99 (by decide)
    [true, false, true, true, true, true, true, true, false, false, true] columns99 trace99 [(1, PackedConvolution.unpack 1277 101 21369904202122958593551144105334227482123559734836605789235921988924904816031243275860441138617082934091591458715939548787194018439842023633281442793023037081300869981801026011281592369610160037101878064219051179948134397076459872994854417322655596491571143928699720969969715795737757595818119879407829745961), (3, PackedConvolution.unpack 1277 101 14628612827819964284644942192104031679828868542158115019479965606087760488471294183158328488593508627658905174591923048097956994058994524640025499057078313300001965278438810370855995372539334567574970295220711829010642691947603196619376382999630043514137645475822981168030735279273417336924309141969017154218), (9, PackedConvolution.unpack 1277 101 8663945918251765144654138340924431645896287577971948265376021027175083974455194264165833069065283016566179130634751605564238472728989220841999570318779428977977085733150826331354151226840387922923208638135373507433556851925099847241823608790017834027507463273027933623198853653355072376553636064256184001361), (11, PackedConvolution.unpack 1277 101 31558998393548675245626976326957376989664738328167421208634595030328084247976944739804391432552990446735352261501343166323519695550889013374454250873773070781834836606583723673009087813646281624461505732448199032246698465686728564582110787198738835841842023516011986625561305037415557323649191595208647937030), (33, PackedConvolution.unpack 1277 101 18068120341948785104165864223024888699021408307528501935535451557042000218805015350926221976581529204028167118793311589065500917377245679169520413267681035697159555563675334214552441555749827528587620247417715506543978516344153816120024215545180236825136679671329230515133057885776826991248047433831654648306)] (by decide +kernel)

def columns100 : List (List ℕ) :=
  let step := fun v => OddPolynomialCertificate.smulVec 2 100 v (OddPolynomialCertificate.makeBase 2 100 [false, true])
  let first := DensePolynomial.one 102
  first :: OddPolynomialCertificate.withCheckpoints step 10 1 first
    ([1048576, 1099511627776, 1152921504606846976, 1208925819614629174706176, 1267650600228229401496703205376, 2535301200456458802993406935041, 2535301200456458803543162224641, 2535301200457035263745709834241, 2535301804919368610307993763841, 3169126500570573503741758013441].map (PackedConvolution.unpack 2 102))

def trace100 : List (List ℕ) :=
  let packed := columns100.map (PackedConvolution.pack 2 409)
  OddPolynomialCertificate.withCheckpoints (fun v => OddPolynomialCertificate.linear 2 102 v packed)
    10 0 (OddPolynomialCertificate.xVec 102) ([16384, 2574915281713590971790178385921, 2535301200456458802993406541825, 68719476736, 1267650600228229401496703205376, 2535455942961369475527768801281, 64, 19342813113834066795298816, 2535301200493352291140825513985, 2535301200456458802993406410755].map (PackedConvolution.unpack 2 102))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem row100 : Irreducible (OddPolynomialCertificate.f 2 100) := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  exact OddPolynomialCertificate.matrixCheck_sound 2 100 (by decide)
    [false, true] columns100 trace100 [(1, PackedConvolution.unpack 2 102 422550200076076467165567735125), (2, PackedConvolution.unpack 2 102 985950466844178423386324715292), (4, PackedConvolution.unpack 2 102 372802002941787870921411357997), (5, PackedConvolution.unpack 2 102 848388728555117358939101648170), (10, PackedConvolution.unpack 2 102 905287887457020655212646216850), (20, PackedConvolution.unpack 2 102 904060893186024069284470503058), (25, PackedConvolution.unpack 2 102 506566029330968864145856056729), (50, PackedConvolution.unpack 2 102 1014120480182583521197362564300)] (by decide +kernel)

end OddPolynomialCases

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a220949_R1.H1 := by
  intro n hn hmax
  suffices h : ∃ p : ℕ, p.Prime ∧ p ≤ n^2+22 ∧ Irreducible (OddPolynomialCertificate.f p n) by
    obtain ⟨p,hp,hle,hirr⟩ := h
    exact ⟨p,hp,hle, by simpa only [OddPolynomialCertificate.f_map] using hirr⟩
  interval_cases n
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row1⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row2⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row3⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row4⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, OddPolynomialCases.row5⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row6⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, OddPolynomialCases.row7⟩
  · exact ⟨23, by decide +kernel, by decide +kernel, OddPolynomialCases.row8⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, OddPolynomialCases.row9⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row10⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, OddPolynomialCases.row11⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row12⟩
  · exact ⟨13, by decide +kernel, by decide +kernel, OddPolynomialCases.row13⟩
  · exact ⟨23, by decide +kernel, by decide +kernel, OddPolynomialCases.row14⟩
  · exact ⟨47, by decide +kernel, by decide +kernel, OddPolynomialCases.row15⟩
  · exact ⟨47, by decide +kernel, by decide +kernel, OddPolynomialCases.row16⟩
  · exact ⟨269, by decide +kernel, by decide +kernel, OddPolynomialCases.row17⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row18⟩
  · exact ⟨7, by decide +kernel, by decide +kernel, OddPolynomialCases.row19⟩
  · exact ⟨19, by decide +kernel, by decide +kernel, OddPolynomialCases.row20⟩
  · exact ⟨53, by decide +kernel, by decide +kernel, OddPolynomialCases.row21⟩
  · exact ⟨101, by decide +kernel, by decide +kernel, OddPolynomialCases.row22⟩
  · exact ⟨7, by decide +kernel, by decide +kernel, OddPolynomialCases.row23⟩
  · exact ⟨53, by decide +kernel, by decide +kernel, OddPolynomialCases.row24⟩
  · exact ⟨113, by decide +kernel, by decide +kernel, OddPolynomialCases.row25⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, OddPolynomialCases.row26⟩
  · exact ⟨23, by decide +kernel, by decide +kernel, OddPolynomialCases.row27⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row28⟩
  · exact ⟨43, by decide +kernel, by decide +kernel, OddPolynomialCases.row29⟩
  · exact ⟨347, by decide +kernel, by decide +kernel, OddPolynomialCases.row30⟩
  · exact ⟨53, by decide +kernel, by decide +kernel, OddPolynomialCases.row31⟩
  · exact ⟨283, by decide +kernel, by decide +kernel, OddPolynomialCases.row32⟩
  · exact ⟨191, by decide +kernel, by decide +kernel, OddPolynomialCases.row33⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, OddPolynomialCases.row34⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, OddPolynomialCases.row35⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row36⟩
  · exact ⟨239, by decide +kernel, by decide +kernel, OddPolynomialCases.row37⟩
  · exact ⟨677, by decide +kernel, by decide +kernel, OddPolynomialCases.row38⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row39⟩
  · exact ⟨281, by decide +kernel, by decide +kernel, OddPolynomialCases.row40⟩
  · exact ⟨37, by decide +kernel, by decide +kernel, OddPolynomialCases.row41⟩
  · exact ⟨641, by decide +kernel, by decide +kernel, OddPolynomialCases.row42⟩
  · exact ⟨613, by decide +kernel, by decide +kernel, OddPolynomialCases.row43⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, OddPolynomialCases.row44⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, OddPolynomialCases.row45⟩
  · exact ⟨269, by decide +kernel, by decide +kernel, OddPolynomialCases.row46⟩
  · exact ⟨181, by decide +kernel, by decide +kernel, OddPolynomialCases.row47⟩
  · exact ⟨137, by decide +kernel, by decide +kernel, OddPolynomialCases.row48⟩
  · exact ⟨383, by decide +kernel, by decide +kernel, OddPolynomialCases.row49⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, OddPolynomialCases.row50⟩
  · exact ⟨127, by decide +kernel, by decide +kernel, OddPolynomialCases.row51⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row52⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, OddPolynomialCases.row53⟩
  · exact ⟨739, by decide +kernel, by decide +kernel, OddPolynomialCases.row54⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, OddPolynomialCases.row55⟩
  · exact ⟨353, by decide +kernel, by decide +kernel, OddPolynomialCases.row56⟩
  · exact ⟨59, by decide +kernel, by decide +kernel, OddPolynomialCases.row57⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row58⟩
  · exact ⟨83, by decide +kernel, by decide +kernel, OddPolynomialCases.row59⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row60⟩
  · exact ⟨53, by decide +kernel, by decide +kernel, OddPolynomialCases.row61⟩
  · exact ⟨89, by decide +kernel, by decide +kernel, OddPolynomialCases.row62⟩
  · exact ⟨719, by decide +kernel, by decide +kernel, OddPolynomialCases.row63⟩
  · exact ⟨113, by decide +kernel, by decide +kernel, OddPolynomialCases.row64⟩
  · exact ⟨97, by decide +kernel, by decide +kernel, OddPolynomialCases.row65⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row66⟩
  · exact ⟨311, by decide +kernel, by decide +kernel, OddPolynomialCases.row67⟩
  · exact ⟨191, by decide +kernel, by decide +kernel, OddPolynomialCases.row68⟩
  · exact ⟨293, by decide +kernel, by decide +kernel, OddPolynomialCases.row69⟩
  · exact ⟨83, by decide +kernel, by decide +kernel, OddPolynomialCases.row70⟩
  · exact ⟨521, by decide +kernel, by decide +kernel, OddPolynomialCases.row71⟩
  · exact ⟨647, by decide +kernel, by decide +kernel, OddPolynomialCases.row72⟩
  · exact ⟨353, by decide +kernel, by decide +kernel, OddPolynomialCases.row73⟩
  · exact ⟨151, by decide +kernel, by decide +kernel, OddPolynomialCases.row74⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row75⟩
  · exact ⟨673, by decide +kernel, by decide +kernel, OddPolynomialCases.row76⟩
  · exact ⟨401, by decide +kernel, by decide +kernel, OddPolynomialCases.row77⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row78⟩
  · exact ⟨1049, by decide +kernel, by decide +kernel, OddPolynomialCases.row79⟩
  · exact ⟨431, by decide +kernel, by decide +kernel, OddPolynomialCases.row80⟩
  · exact ⟨127, by decide +kernel, by decide +kernel, OddPolynomialCases.row81⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row82⟩
  · exact ⟨13, by decide +kernel, by decide +kernel, OddPolynomialCases.row83⟩
  · exact ⟨1051, by decide +kernel, by decide +kernel, OddPolynomialCases.row84⟩
  · exact ⟨1063, by decide +kernel, by decide +kernel, OddPolynomialCases.row85⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, OddPolynomialCases.row86⟩
  · exact ⟨449, by decide +kernel, by decide +kernel, OddPolynomialCases.row87⟩
  · exact ⟨691, by decide +kernel, by decide +kernel, OddPolynomialCases.row88⟩
  · exact ⟨181, by decide +kernel, by decide +kernel, OddPolynomialCases.row89⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, OddPolynomialCases.row90⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, OddPolynomialCases.row91⟩
  · exact ⟨199, by decide +kernel, by decide +kernel, OddPolynomialCases.row92⟩
  · exact ⟨911, by decide +kernel, by decide +kernel, OddPolynomialCases.row93⟩
  · exact ⟨277, by decide +kernel, by decide +kernel, OddPolynomialCases.row94⟩
  · exact ⟨37, by decide +kernel, by decide +kernel, OddPolynomialCases.row95⟩
  · exact ⟨3571, by decide +kernel, by decide +kernel, OddPolynomialCases.row96⟩
  · exact ⟨1399, by decide +kernel, by decide +kernel, OddPolynomialCases.row97⟩
  · exact ⟨199, by decide +kernel, by decide +kernel, OddPolynomialCases.row98⟩
  · exact ⟨1277, by decide +kernel, by decide +kernel, OddPolynomialCases.row99⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, OddPolynomialCases.row100⟩
