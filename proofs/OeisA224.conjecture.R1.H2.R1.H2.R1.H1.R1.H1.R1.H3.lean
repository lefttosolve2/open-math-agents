import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The remaining three-odd-prime repeated-exponent branch of Ordowski's conjecture.
Credit: @ECqwq, with Codex. Thomas Ordowski posed the conjecture (OEIS A000224).
The imported prime-power count formula is due to @HudZah.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.lean

A rational approximation to the normalized count freezes each of the three local
factors at the scales p and p^e. Integer separation at a nonsquare quotient
bounds all six scales. Put X=2N, Y=2b-1 to obtain X²-kY²=4-k.
A positive Pell unit reduces all solutions to small seeds. Rational approximation
intervals and a determinant bound certify the seed list. Each consecutive orbit
block is kernel checked using binary powering, exact local counts and the
remaining large-prime ratios. The sieve proofs require at most one simple
exponent, and do not need the further lower bound on the largest exponent.
-/


/-! Isolation of the prime-base and prime-power scales in the local square count. -/
namespace OrdowskiScales

structure Component where
  p : ℕ
  u : ℕ
  c : ℕ
  base : 3≤p
  power : p≤u
  small : c≤2*p+1

def Component.ratio (v : Component) : ℚ :=
  (v.p*v.u+v.c : ℕ)/(((v.p+1)*v.u : ℕ) : ℚ)

def Component.num (v : Component) (x : ℕ) : ℕ :=
  if v.u<x then v.p*v.u+v.c else if v.p<x then v.p else 1

def Component.den (v : Component) (x : ℕ) : ℕ :=
  if v.u<x then (v.p+1)*v.u else if v.p<x then v.p+1 else 1

def Component.approx (v : Component) (x : ℕ) : ℚ := (v.num x : ℚ)/(v.den x : ℚ)

def known (x t : ℕ) : ℕ := if t<x then t else 1

theorem Component.den_bound (v : Component) (x : ℕ) :
    0<v.den x ∧ v.den x≤2*(known x v.p * known x v.u) := by
  have hp := v.base
  have hp' := v.power
  unfold Component.den known
  by_cases h : v.u<x
  · simp only [if_pos h,if_pos (show v.p<x by omega)]
    exact ⟨Nat.mul_pos (Nat.succ_pos _) (show 0<v.u by omega),
      by nlinarith only [Nat.mul_le_mul_right v.u (show v.p+1≤2*v.p by omega)]⟩
  · by_cases g : v.p<x <;> simp [h,g] <;> omega

theorem Component.estimates (v : Component) (x : ℕ) (xp : 0<x) :
    0≤v.ratio ∧ v.ratio≤2 ∧ 0≤v.approx x ∧ v.approx x≤2 ∧
    (x:ℚ)*|v.ratio-v.approx x|≤2 := by
  obtain ⟨p,u,c,hp,hu,hc⟩ := v
  have pp : 3≤(p:ℚ) := by exact_mod_cast hp
  have pu : (p:ℚ)≤u := by exact_mod_cast hu
  have cc : (c:ℚ)≤2*p+1 := by exact_mod_cast hc
  have cp : 0≤(c:ℚ) := by positivity
  have xx : 0<(x:ℚ) := by positivity
  have uu : 0<(u:ℚ) := by linarith
  have pd : 0<(p:ℚ)+1 := by linarith
  let R := ((p:ℚ)*u+c)/(((p:ℚ)+1)*u)
  have exactR : 0≤R ∧ R≤2 := by
    dsimp [R]
    constructor
    · positivity
    · apply (div_le_iff₀ (mul_pos pd uu)).mpr
      nlinarith only [cc,mul_nonneg (show 0≤(p:ℚ)-1 by linarith) (show 0≤(u:ℚ)-2 by linarith),pu,pp]
  simp only [Component.ratio,Component.approx,Component.num,Component.den,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  refine ⟨exactR.1,exactR.2,?_⟩
  by_cases us : u<x
  · simpa [us] using (show 0≤R ∧ R≤2 ∧ (0:ℚ)≤2 from ⟨exactR.1,exactR.2,by norm_num⟩)
  simp only [if_neg us]
  have xu : (x:ℚ)≤u := by exact_mod_cast (show x≤u by omega)
  by_cases ps : p<x
  · simp only [if_pos ps,Nat.cast_add,Nat.cast_one]
    have delta : R-(p:ℚ)/(p+1)=c/(((p:ℚ)+1)*u) := by
      dsimp [R]
      field_simp
      <;> ring
    change 0≤(p:ℚ)/(p+1) ∧ (p:ℚ)/(p+1)≤2 ∧ (x:ℚ)*|R-(p:ℚ)/(p+1)|≤2
    refine ⟨by positivity,(div_le_iff₀ pd).mpr (by linarith),?_⟩
    rw [delta,abs_of_nonneg (by positivity),mul_div_assoc',div_le_iff₀ (mul_pos pd uu)]
    nlinarith only [mul_le_mul xu cc cp uu.le,uu.le]
  · simp only [if_neg ps,Nat.cast_one,div_one]
    refine ⟨by norm_num,by norm_num,?_⟩
    have px : (x:ℚ)≤p := by exact_mod_cast (show x≤p by omega)
    have delta : R-1=((c:ℚ)-u)/(((p:ℚ)+1)*u) := by
      dsimp [R]
      field_simp
      <;> ring
    change (x:ℚ)*|R-1|≤2
    rw [delta,abs_div,abs_of_pos (mul_pos pd uu),mul_div_assoc',div_le_iff₀ (mul_pos pd uu)]
    rcases le_total (u:ℚ) c with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      nlinarith only [mul_le_mul xu cc cp uu.le,mul_nonneg xx.le uu.le,uu.le]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)]
      nlinarith only [mul_le_mul_of_nonneg_right px uu.le,mul_nonneg xx.le cp,uu.le,
        mul_nonneg (show 0≤(p:ℚ) by positivity) uu.le]

end OrdowskiScales

namespace OrdowskiScales

private theorem triple_close {x a b c d e f : ℚ} (hx : 0≤x)
    (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e)
    (b2 : b≤2) (c2 : c≤2) (d2 : d≤2) (e2 : e≤2)
    (one : x*|a-d|≤2) (two : x*|b-e|≤2) (three : x*|c-f|≤2) :
    x*|a*b*c-d*e*f|≤24 := by
  have tri : |a*b*c-d*e*f| ≤ |a-d| * b*c + d*|b-e| * c + d*e*|c-f| := by
    rw [show a*b*c-d*e*f=(a-d)*b*c+d*(b-e)*c+d*e*(c-f) by ring]
    calc
      _ ≤ |(a-d)*b*c+d*(b-e)*c|+|d*e*(c-f)| := abs_add_le _ _
      _ ≤ |(a-d)*b*c|+|d*(b-e)*c|+|d*e*(c-f)| := by gcongr; exact abs_add_le _ _
      _ = _ := by simp only [abs_mul,abs_of_nonneg hb,abs_of_nonneg hc,abs_of_nonneg hd,abs_of_nonneg he]
  have h1 := mul_le_mul (mul_le_mul one b2 hb (by norm_num)) c2 hc (by norm_num)
  have h2 := mul_le_mul (mul_le_mul two d2 hd (by norm_num)) c2 hc (by norm_num)
  have h3 := mul_le_mul (mul_le_mul three d2 hd (by norm_num)) e2 he (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left tri hx,h1,h2,h3]

private theorem equation_error {n b x k S : ℚ} (hn : 0<n) (hx : 0≤x) (xn : x≤n)
    (hk : 1≤k) (hb : 1≤b) (bs : b≤n)
    (E : n^2=k*b*(b-1)+1) (ratio : S*n=8*b) :
    x*|64-k*S^2|≤64*k := by
  have id : (k*S^2-64)*n^2=64*k*b-64 := by
    nlinarith only [E,congrArg (fun t : ℚ => k*t^2) ratio]
  have sign : 64≤k*S^2 := by
    by_contra! h
    nlinarith only [id,mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_pos hn),
      mul_le_mul hk hb (by norm_num) (by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr sign)]
  apply le_of_mul_le_mul_right (a := n^2) _ (sq_pos_of_pos hn)
  have xb := mul_le_mul xn bs (by linarith : 0≤b) hn.le
  nlinarith only [congrArg (fun t : ℚ => x*t) id,
    mul_le_mul_of_nonneg_left xb (show 0≤64*k by linarith),hx]

private theorem separated {k T B : ℕ} (bt : 0<T) (ns : ¬IsSquare k) :
    (1:ℚ) ≤ |64*(B:ℚ)^2-(k:ℚ)*(T:ℚ)^2| := by
  have ne : 64*B^2≠k*T^2 := by
    intro eq
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨8*(B:ℚ)/T,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (by positivity)]
    have h : (64:ℚ)*(B:ℚ)^2=k*(T:ℚ)^2 := by exact_mod_cast eq
    nlinarith only [h]
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : 64*(B:ℚ)^2+1 ≤ k*(T:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',neg_le_abs (64*(B:ℚ)^2-k*(T:ℚ)^2)]
  · have h' : k*(T:ℚ)^2+1 ≤ 64*(B:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',le_abs_self (64*(B:ℚ)^2-k*(T:ℚ)^2)]

/-- The next base or power is at most 2^23 times the squared product of earlier scales. -/
theorem scale_gap (v w z : Component) {n b k x : ℕ} (xp : 0<x) (xn : x≤n)
    (hk : 25<k) (ku : k<214) (ns : ¬IsSquare k) (hb : 1≤b)
    (eqn : n^2=k*b*(b-1)+1)
    (ratio : v.ratio*w.ratio*z.ratio*n = 8*(b:ℚ)) :
    x≤2^23*((known x v.p*known x v.u)*(known x w.p*known x w.u)*(known x z.p*known x z.u))^2 := by
  let S := v.ratio*w.ratio*z.ratio
  let R := v.approx x*w.approx x*z.approx x
  let B := v.den x*w.den x*z.den x
  let T := v.num x*w.num x*z.num x
  obtain ⟨vp,v2,va,va2,vc⟩ := v.estimates x xp
  obtain ⟨wp,w2,wa,wa2,wc⟩ := w.estimates x xp
  obtain ⟨zp,z2,za,za2,zc⟩ := z.estimates x xp
  have xx : 0≤(x:ℚ) := by positivity
  have diff : (x:ℚ)*|S-R|≤24 := triple_close xx wp zp va wa w2 z2 va2 wa2 vc wc zc
  have Sp : 0≤S := mul_nonneg (mul_nonneg vp wp) zp
  have Rp : 0≤R := mul_nonneg (mul_nonneg va wa) za
  have S8 : S≤8 := (mul_le_mul (mul_le_mul v2 w2 wp (by norm_num)) z2 zp (by norm_num)).trans (by norm_num)
  have R8 : R≤8 := (mul_le_mul (mul_le_mul va2 wa2 wa (by norm_num)) za2 za (by norm_num)).trans (by norm_num)
  have hnb : (b:ℚ)≤n := by nlinarith only [ratio,mul_le_mul_of_nonneg_right S8 (show (0:ℚ)≤n by positivity)]
  have er : (x:ℚ)*|64-k*S^2|≤64*k := equation_error (by exact_mod_cast (show 0<n by omega))
    xx (by exact_mod_cast xn) (by exact_mod_cast (show 1≤k by omega)) (by exact_mod_cast hb)
    hnb (by exact_mod_cast (show (n:ℚ)^2=k*(b:ℚ)*(b-1)+1 by exact_mod_cast
      (show ((n^2:ℕ):ℚ)=((k*b*(b-1)+1:ℕ):ℚ) by exact_mod_cast eqn))) ratio
  have kk : 0≤(k:ℚ) := by positivity
  have diff2 : (x:ℚ)*|(k:ℚ)*(S^2-R^2)| ≤ 384*k := by
    rw [show S^2-R^2=(S-R)*(S+R) by ring,abs_mul,abs_mul,abs_of_nonneg kk,abs_of_nonneg (add_nonneg Sp Rp)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul diff (show S+R≤16 by linarith)
      (add_nonneg Sp Rp) (by norm_num)) kk]
  have err : (x:ℚ)*|64-k*R^2| ≤ 448*k := by
    have tri := abs_add_le (64-(k:ℚ)*S^2) (k*(S^2-R^2))
    rw [show (64-(k:ℚ)*S^2)+k*(S^2-R^2)=64-k*R^2 by ring] at tri
    nlinarith only [er,diff2,mul_le_mul_of_nonneg_left tri xx]
  obtain ⟨vb,vd⟩ := v.den_bound x
  obtain ⟨wb,wd⟩ := w.den_bound x
  obtain ⟨zb,zd⟩ := z.den_bound x
  have val : R*(B:ℚ)=T := by
    dsimp [R,B,T,Component.approx]
    push_cast
    field_simp
  have posnum (s : Component) : 0<s.num x := by
    have hh := s.base
    have uu := s.power
    unfold Component.num
    split
    · exact Nat.add_pos_left (mul_pos (by omega) (by omega)) _
    · split <;> omega
  have sg := separated (B:=B) (mul_pos (mul_pos (posnum v) (posnum w)) (posnum z)) ns
  have Bpos : 0≤(B:ℚ)^2 := sq_nonneg _
  have unit : (1:ℚ) ≤ |64-k*R^2| * (B:ℚ)^2 := by
    rw [←abs_of_nonneg Bpos,←abs_mul,show (64-(k:ℚ)*R^2)*(B:ℚ)^2=64*(B:ℚ)^2-k*(T:ℚ)^2 by
      nlinarith only [congrArg (fun t : ℚ => k*t^2) val]]
    exact sg
  have gapLower := mul_le_mul_of_nonneg_left unit xx
  have gapUpper := mul_le_mul_of_nonneg_right err Bpos
  have smallQ : (x:ℚ)≤448*k*(B:ℚ)^2 := by nlinarith only [gapLower,gapUpper]
  have small : x≤448*k*B^2 := by exact_mod_cast smallQ
  have db := Nat.mul_le_mul (Nat.mul_le_mul vd wd) zd
  change B≤_ at db
  exact small.trans ((Nat.mul_le_mul (show 448*k≤448*213 by omega) (Nat.pow_le_pow_left db 2)).trans (by
    ring_nf
    omega))

end OrdowskiScales

namespace OrdowskiScales

private theorem known_prod_le (x : ℕ) (l : List ℕ) (pos : ∀ u∈l, 0<u) :
    (l.map (known x)).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun u h => pos u (by simp [h]))
    have ha := pos a (by simp)
    exact Nat.mul_le_mul (by dsimp [known]; split <;> omega) hl

private theorem unknown_prod (x : ℕ) (l : List ℕ) (small : ∀ u∈l, x≤u) :
    (l.map (known x)).prod=1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have alo := small a (by simp)
    have rest := ih (fun u h => small u (by simp [h]))
    simp [known,not_lt_of_ge alo,rest]

private theorem sorted_bound (K : ℕ) (pre tail : List ℕ)
    (sorted : tail.Pairwise (·≤·)) (pos : ∀ u∈pre++tail,0<u)
    (rule : ∀ x∈tail, x≤K*(((pre++tail).map (known x)).prod)^2) :
    (pre++tail).prod≤(fun P : ℕ => K*P^3)^[tail.length] pre.prod := by
  induction tail generalizing pre with
  | nil => simp
  | cons x l ih =>
    have hx := rule x (by simp)
    have low := List.pairwise_cons.mp sorted
    have trivialTail := unknown_prod x (x::l) (by simpa using low.1)
    rw [List.map_append,List.prod_append,trivialTail,mul_one] at hx
    have knownLe := known_prod_le x pre (fun u h => pos u (List.mem_append_left _ h))
    have size := hx.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left knownLe 2))
    have pr : (pre++[x]).prod≤K*pre.prod^3 := by
      simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      nlinarith only [Nat.mul_le_mul_left pre.prod size]
    have rest := ih (pre++[x]) low.2 (by simpa [List.append_assoc] using pos) (by
      intro y hy
      simpa [List.append_assoc] using rule y (List.mem_cons_of_mem _ hy))
    have mono : Monotone (fun P : ℕ => K*P^3) := fun _ _ h =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    rw [List.length_cons,Function.iterate_succ_apply]
    have combined := rest.trans ((mono.iterate l.length) pr)
    simpa only [List.append_assoc,List.singleton_append] using combined

private theorem iterate_power (j s : ℕ) :
    (fun P : ℕ => 2^23*P^3)^[j] (2^s)=2^((fun t : ℕ => 23+t*3)^[j] s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f:=fun t : ℕ => 23+t*3)]
    have step : 2^23*(2^s)^3=(2:ℕ)^(23+s*3) := by rw [pow_add,pow_mul]
    exact (congrArg ((fun P : ℕ => 2^23*P^3)^[j]) step).trans (ih _)

theorem six_scale_bound (v w z : Component) {b k : ℕ} (hk : 25<k) (ku : k<214)
    (ns : ¬IsSquare k) (hb : 1≤b) (eqn : (v.u*w.u*z.u)^2=k*b*(b-1)+1)
    (ratio : v.ratio*w.ratio*z.ratio*(v.u*w.u*z.u:ℕ) = 8*(b:ℚ)) :
    v.u*w.u*z.u≤2^8372 := by
  let n := v.u*w.u*z.u
  let l := [v.p,v.u,w.p,w.u,z.p,z.u]
  let l' := l.mergeSort (·≤·)
  have perm : l'.Perm l := List.mergeSort_perm _ _
  have posa (a : Component) : 0<a.p ∧ 0<a.u := by have := a.base; have := a.power; omega
  have P := posa v
  have Q := posa w
  have R := posa z
  have ub : v.u≤n ∧ w.u≤n ∧ z.u≤n := by
    dsimp [n]
    exact ⟨(Nat.le_mul_of_pos_right v.u Q.2).trans (Nat.le_mul_of_pos_right _ R.2),
      (Nat.le_mul_of_pos_left w.u P.2).trans (Nat.le_mul_of_pos_right _ R.2),
      Nat.le_mul_of_pos_left _ (mul_pos P.2 Q.2)⟩
  have pos (y : ℕ) (hy : y∈l') : 0<y ∧ y≤n := by
    have h := perm.mem_iff.mp hy
    simp [l] at h
    have hv := v.power
    have hw := w.power
    have hz := z.power
    omega
  have bound := sorted_bound (2^23) [] l' (List.pairwise_mergeSort' (·≤·) l)
    (fun y hy => (pos y hy).1) (by
      intro x hx
      have h := scale_gap v w z (pos _ hx).1 (pos _ hx).2 hk ku ns hb eqn ratio
      simp only [List.nil_append]
      rw [(perm.map (known x)).prod_eq]
      simpa [l,mul_assoc] using h)
  have len : l'.length=6 := perm.length_eq.trans rfl
  rw [List.nil_append,perm.prod_eq,len,List.prod_nil] at bound
  have exponent : (fun t : ℕ => 23+t*3)^[6] 0=8372 := by decide
  have num := (iterate_power 6 0).trans (congrArg (fun s : ℕ => (2:ℕ)^s) exponent)
  rw [pow_zero] at num
  rw [num] at bound
  have hle : v.u*w.u*z.u≤(v.u*w.u*z.u)*(v.p*w.p*z.p) :=
    Nat.le_mul_of_pos_right _ (mul_pos (mul_pos P.1 Q.1) R.1)
  exact hle.trans (by simpa [l,mul_comm,mul_left_comm,mul_assoc] using bound)

end OrdowskiScales

open OeisA224
namespace OrdowskiThree
open OrdowskiScales

def correction (p e : ℕ) : ℕ := if Even e then p+2 else 2*p+1

def localNum (p e : ℕ) : ℕ := p*p^e+correction p e

def component (p e : ℕ) (hp : 3≤p) (he : 0<e) : Component :=
  ⟨p,p^e,correction p e,hp,Nat.le_pow he,by unfold correction; split <;> omega⟩

theorem local_count {p e : ℕ} (hp : p.Prime) (odd : 3≤p) :
    2*(p+1)*a (p^e) = localNum p e :=
  OMA.RoughSquares.cleared _ _ hp (hp.odd_of_ne_two (by omega))

theorem count_pos {p e : ℕ} (hp : p.Prime) (odd : 3≤p) : 0<a (p^e) := by
  have h := local_count (e:=e) hp odd
  have pp := Nat.mul_pos hp.pos (pow_pos hp.pos e)
  unfold localNum at h
  by_contra! bad
  rw [show a (p^e)=0 by omega,mul_zero] at h
  omega

theorem ratio_count {p e : ℕ} (hp : p.Prime) (odd : 3≤p) (he : 0<e) :
    (component p e odd he).ratio*(p^e:ℕ) = 2*(a (p^e):ℚ) := by
  have h : 2*((p:ℚ)+1)*a (p^e)=localNum p e := by exact_mod_cast local_count hp odd
  change ((localNum p e:ℕ):ℚ)/(((p+1)*p^e:ℕ):ℚ)*(p^e:ℕ)=_
  push_cast at *
  rw [←h]
  have hu : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp

def denominator (p q r : ℕ) := 8*(p+1)*(q+1)*(r+1)
def numerator (p q r e f g : ℕ) := localNum p e*localNum q f*localNum r g

theorem restore_equation {N D C b k : ℕ} (dn : 0<D) (nn : 0<N) (bp : 0<b)
    (mulEq : C=D*b) (eqn : D^2*(N^2-1)=k*C*(C-D)) :
    N^2=k*b*(b-1)+1 := by
  have diff : C-D=D*(b-1) := by rw [mulEq,Nat.mul_sub_left_distrib,mul_one]
  rw [diff,mulEq,show k*(D*b)*(D*(b-1))=D^2*(k*b*(b-1)) by ring] at eqn
  have red := Nat.eq_of_mul_eq_mul_left (pow_pos dn 2) eqn
  have pos := pow_pos nn 2
  omega

theorem bounded_equation {p q r e f g k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (po : 3≤p) (pq : p<q) (qr : q<r)
    (he : 0<e) (hf : 0<f) (hg : 0<g) (kl : 25<k) (ku : k<214) (ns : ¬IsSquare k)
    (eqn : (denominator p q r)^2*((p^e*q^f*r^g)^2-1) =
      k*numerator p q r e f g*(numerator p q r e f g-denominator p q r)) :
    let N := p^e*q^f*r^g
    let b := a (p^e)*a (q^f)*a (r^g)
    N^2=k*b*(b-1)+1 ∧ N≤2^8372 := by
  let N := p^e*q^f*r^g
  let b := a (p^e)*a (q^f)*a (r^g)
  let v := component p e po he
  let w := component q f (by omega) hf
  let z := component r g (by omega) hg
  have nn : 0<N := mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)
  have bp : 0<b := mul_pos (mul_pos (count_pos hp po) (count_pos hq (by omega))) (count_pos hr (by omega))
  have dp : 0<denominator p q r := by unfold denominator; positivity
  have mulEq : numerator p q r e f g = denominator p q r*b := by
    unfold numerator denominator b
    rw [←local_count hp po,←local_count hq (by omega : 3≤q),←local_count hr (by omega : 3≤r)]
    ring
  have E := restore_equation dp nn bp mulEq eqn
  have ratio : v.ratio*w.ratio*z.ratio*(N:ℕ)=8*(b:ℚ) := by
    have P := ratio_count hp po he
    have Q := ratio_count hq (by omega : 3≤q) hf
    have R := ratio_count hr (by omega : 3≤r) hg
    change v.ratio*_=_ at P
    change w.ratio*_=_ at Q
    change z.ratio*_=_ at R
    dsimp only [N,b]
    push_cast at *
    calc
      _ = (v.ratio*p^e)*(w.ratio*q^f)*(z.ratio*r^g) := by ring
      _ = _ := by rw [P,Q,R]; ring
  exact ⟨E,six_scale_bound v w z kl ku ns bp E ratio⟩
end OrdowskiThree

namespace OrdowskiThree
open OeisA224

structure PrimePower where
  p : ℕ
  e : ℕ
  prime : p.Prime
  lower : 3≤p
  ep : 0<e

def PrimePower.value (v : PrimePower) := v.p^v.e
def PrimePower.count (v : PrimePower) := a v.value

theorem PrimePower.pos (v : PrimePower) : 0<v.value := pow_pos v.prime.pos _
theorem PrimePower.nonempty (v : PrimePower) : 0<v.count := count_pos v.prime v.lower

theorem PrimePower.eqn (v : PrimePower) :
    2*(v.p+1)*v.count = v.p*v.value+correction v.p v.e := local_count v.prime v.lower

theorem PrimePower.value_ge (v : PrimePower) : v.p≤v.value := Nat.le_pow v.ep

theorem PrimePower.ratio_bounds (v : PrimePower) {B : ℕ} (lo : B≤v.p) :
    B*v.value ≤ 2*(B+1)*v.count ∧ 2*B*v.count ≤ (B+1)*v.value := by
  have hv := v.value_ge
  have e := v.eqn
  have pos := v.lower
  have cor : correction v.p v.e≤2*v.p+1 := by unfold correction; split <;> omega
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [Nat.mul_le_mul_right v.value lo,
      congrArg (fun x => (B+1)*x) e,Nat.zero_le ((B+1)*correction v.p v.e)]
  · apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [Nat.mul_le_mul_left B cor,Nat.mul_le_mul_left B hv,
      Nat.mul_le_mul_right (v.p+1) (lo.trans hv),congrArg (fun x => B*x) e]

theorem PrimePower.repeat_upper (v : PrimePower) (rep : v.e≠1) : 2*v.count≤v.value := by
  have two : 2≤v.e := by have := v.ep; omega
  have sq := Nat.pow_le_pow_right v.prime.pos two
  change v.p^2≤v.value at sq
  have lower := v.lower
  have cor : correction v.p v.e≤2*v.p+1 := by unfold correction; split <;> omega
  apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
  nlinarith only [v.eqn,sq,cor,Nat.mul_self_le_mul_self (show 3≤v.p by omega),
    Nat.zero_le ((v.p-3)*(v.p-3)),show 2*v.p+1≤v.p^2 by
      nlinarith only [Nat.mul_le_mul_right v.p lower,lower]]

def productN (l : List PrimePower) := (l.map PrimePower.value).prod
def productA (l : List PrimePower) := (l.map PrimePower.count).prod

theorem list_bounds (l : List PrimePower) {B : ℕ} (lo : ∀ v∈l, B≤v.p) :
    B^l.length*productN l ≤ 2^l.length*productA l*(B+1)^l.length ∧
    2^l.length*productA l*B^l.length ≤ productN l*(B+1)^l.length ∧
    B^l.length ≤ productN l := by
  induction l with
  | nil => simp [productN,productA]
  | cons v l ih =>
    have b := lo v (by simp)
    obtain ⟨one,two,low⟩ := ih (fun x h => lo x (by simp [h]))
    obtain ⟨low1,up1⟩ := v.ratio_bounds b
    simp only [List.length_cons,pow_succ]
    change _*(v.value*productN l)≤_*(v.count*productA l)*_ ∧
      _*(v.count*productA l)*_ ≤ v.value*productN l*_ ∧ _≤v.value*productN l
    refine ⟨?_,?_,?_⟩
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul low1 one
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul up1 two
    · simpa only [mul_comm] using Nat.mul_le_mul (b.trans v.value_ge) low

theorem list_repeated (l : List PrimePower) (rep : ∀ v∈l,v.e≠1) :
    2^l.length*productA l≤productN l := by
  induction l with
  | nil => simp [productN,productA]
  | cons v l ih =>
    have tail := ih (fun x h => rep x (by simp [h]))
    have head := v.repeat_upper (rep v (by simp))
    simp only [List.length_cons,pow_succ]
    change _*(v.count*productA l)≤v.value*productN l
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul head tail

def inverseHit (B n b i j : ℕ) : Bool :=
  let d := n+i-2*b
  let s := 2*b-j
  let p := s/d
  decide (0<d ∧ B<p ∧ s%d=0 ∧ n%p=0)

private theorem inverse_hit {B n b p i j : ℕ} (bp : B<p) (jp : j<2*b)
    (dvd : p∣n) (eqn : p*(n+i)+j=2*b*(p+1)) : inverseHit B n b i j=true := by
  have pos : 2*b<n+i := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left p h,eqn,jp]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le pos.le
  have e : 2*b-j=p*d := by
    have t : 2*b=p*d+j := by nlinarith only [eqn,congrArg (fun t => p*t) hd]
    omega
  have dp : 0<d := by omega
  have sub : n+i-2*b=d := by omega
  simp [inverseHit,sub,e,Nat.mul_div_cancel _ dp,dp,bp,Nat.mod_eq_zero_of_dvd dvd]

theorem last_hit {B : ℕ} (v : PrimePower) (lo : B<v.p) :
    inverseHit B v.value v.count 1 2 || inverseHit B v.value v.count 2 1 = true := by
  have eqn := v.eqn
  have vp := v.value_ge
  have low := v.lower
  have vd : v.p∣v.value := dvd_pow_self v.p v.ep.ne'
  have big : 1<v.count := by
    by_contra! small
    have ub := Nat.mul_le_mul_left (2*(v.p+1)) small
    have sm := Nat.mul_le_mul_left v.p vp
    have cube := Nat.mul_le_mul_right v.p low
    have corr : 2≤correction v.p v.e := by unfold correction; split <;> omega
    nlinarith only [eqn,ub,sm,cube,corr,low]
  by_cases h : Even v.e
  · simp only [correction,if_pos h] at eqn
    have hit := inverse_hit (i:=1) (j:=2) lo (by omega : 2<2*v.count) vd (by nlinarith only [eqn])
    simp [hit]
  · simp only [correction,if_neg h] at eqn
    have hit := inverse_hit (i:=2) (j:=1) lo (by omega : 1<2*v.count) vd (by nlinarith only [eqn])
    simp [hit]
end OrdowskiThree

namespace OrdowskiThree

private def wheel : ℕ := 15161806181366890704755537519628428221282838501257142250824360639698299050776571382489681778825684381429314058890905101687022024744606800532531764952734582389201393752832486383043169059475949454418063248428056646723694341952991408637386677631205400831455008554143754794994126167401137152222379676492247471515691285702536834646805381995650206229354446213284302569283840180834930263739794772017863585682362821412785936104792844891075228278568320000
set_option maxHeartbeats 2000000 in
private theorem wheel_table (t : Fin 16) : ∀ j : Fin 64, wheel%(64*t.val+j.val+1)=0 := by
  fin_cases t <;> as_aux_lemma => decide +kernel

private theorem wheel_multiple {d : ℕ} (hd : 0<d) (bound : d≤1024) : d∣wheel := by
  have h := wheel_table ⟨(d-1)/64,by omega⟩ ⟨(d-1)%64,by omega⟩
  change wheel%(64*((d-1)/64)+(d-1)%64+1)=0 at h
  rw [show 64*((d-1)/64)+(d-1)%64+1=d by omega] at h
  exact Nat.dvd_of_mod_eq_zero h

private def walkDiv (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1025
  | fuel+1, d => if n<d*d then min n 1025 else if n%d=0 then d else walkDiv n fuel (d+1)

private theorem walk_spec {n : ℕ} (pos : 0<n) (fuel d : ℕ)
    (lo : 2≤d) (hi : d≤n.minFac) (endAt : d+fuel=1025) :
    walkDiv n fuel d = min n.minFac 1025 := by
  induction fuel generalizing d with
  | zero => simp [walkDiv]; omega
  | succ fuel ih =>
    rw [walkDiv]
    split
    · rename_i bound
      have prime : n.Prime := by
        by_contra composite
        have h := Nat.minFac_sq_le_self pos composite
        have h' := Nat.pow_le_pow_left hi 2
        nlinarith only [bound,h,h']
      rw [prime.minFac_eq]
    · split
      · rename_i h
        have := Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero h)
        omega
      · rename_i h
        exact ih _ (by omega) (by
          by_contra! bad
          have : d=n.minFac := by omega
          exact h (this ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))) (by omega)

def smallFactor (n : ℕ) : ℕ :=
  let g := n.gcd wheel
  if g=1 then 1025 else walkDiv g 1023 2

theorem small_spec {n p : ℕ} (lo : 2≤p) (dv : p∣n)
    (least : ∀ d, 2≤d → d∣n → p≤d) : smallFactor n = min p 1025 := by
  rw [smallFactor]
  split
  · rename_i one
    by_contra! bad
    have small : p≤1024 := by omega
    have shared := Nat.dvd_gcd dv (wheel_multiple (by omega : 0<p) small)
    rw [one] at shared
    have := Nat.le_of_dvd (by decide : 0<1) shared
    omega
  · rename_i hn
    have gp := Nat.minFac_prime hn
    have pp := least _ gp.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n wheel))
    rw [walk_spec (Nat.gcd_pos_of_pos_right _ (by decide : 0<wheel)) 1023 2 (by decide) gp.two_le (by decide)]
    by_cases small : p≤1024
    · have h := Nat.minFac_le_of_dvd lo (Nat.dvd_gcd dv (wheel_multiple (by omega : 0<p) small))
      omega
    · omega

end OrdowskiThree

namespace OrdowskiThree

def strip (p : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0,n => (0,n)
  | f+1,n => if n%p=0 then
      let z := strip p f (n/p)
      (z.1+1,z.2)
    else (0,n)

def tailCheck (t n b : ℕ) (used : Bool) : Bool :=
  if n<1025^t then true
  else if t=1 then !(inverseHit 1024 n b 1 2 || inverseHit 1024 n b 2 1)
  else decide (2^t*b*1025^t<n*1024^t ∨ n*1025^t<2^t*b*1024^t ∨ (used=true ∧ n<2^t*b))

def scan : ℕ → ℕ → ℕ → Bool → Bool
  | 0,n,b,_ => decide (n≠1 ∨ b≠1)
  | t+1,n,b,used =>
    let p := smallFactor n
    if 1024<p then tailCheck (t+1) n b used
    else
      let z := strip p n n
      let c := (p*(n/z.2)+(if z.1%2=0 then p+2 else 2*p+1))/(2*(p+1))
      if b%c≠0 then true else scan t z.2 (b/c) (used || z.1==1)

def screen (n b : ℕ) : Bool := if n<60 then true else scan 3 n b false

end OrdowskiThree

namespace OrdowskiThree

private theorem strip_correct (p m : ℕ) (np : ¬p∣m) (pp : 0<p) (fuel e : ℕ) (en : e≤fuel) :
    strip p fuel (p^e*m)=(e,m) := by
  induction fuel generalizing e with
  | zero =>
    have h : e=0 := by omega
    simp [h,strip]
  | succ fuel ih =>
    cases e with
    | zero => simp [strip,show m%p≠0 from fun h => np (Nat.dvd_of_mod_eq_zero h)]
    | succ e =>
      have ex := ih e (by omega)
      rw [pow_succ',mul_assoc]
      simp [strip,Nat.mul_div_cancel_left _ pp,ex]

private theorem positive_prod (l : List PrimePower) : 0<productN l := by
  induction l with
  | nil => simp [productN]
  | cons v l ih => exact Nat.mul_pos v.pos ih

private theorem prime_source {t : ℕ} (ht : t.Prime) (l : List PrimePower) (h : t∣productN l) :
    ∃ v∈l,t=v.p := by
  induction l with
  | nil => exact False.elim (ht.not_dvd_one h)
  | cons v l ih =>
    change t∣v.p^v.e*productN l at h
    rcases ht.dvd_mul.mp h with head|tail
    · exact ⟨v,by simp,(Nat.dvd_prime_two_le v.prime ht.two_le).mp (ht.dvd_of_dvd_pow head)⟩
    · obtain ⟨w,hw,e⟩ := ih tail
      exact ⟨w,List.mem_cons_of_mem _ hw,e⟩

private theorem small_head (v : PrimePower) (l : List PrimePower) (ord : ∀ w∈l, v.p<w.p) :
    smallFactor (productN (v::l)) = min v.p 1025 := by
  have least (t : ℕ) (ht : t.Prime) (dv : t∣productN (v::l)) : v.p≤t := by
    obtain ⟨w,mem,rfl⟩ := prime_source ht _ dv
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_rfl
    · exact (ord _ hm).le
  exact small_spec v.prime.two_le
    ((dvd_pow_self v.p v.ep.ne').trans (dvd_mul_right v.value (productN l)))
    (fun d lo dv => (least d.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd _).trans dv)).trans
      (Nat.minFac_le (by omega)))

private theorem tail_sound (v : PrimePower) (l : List PrimePower) (used : Bool)
    (lo : 1024<v.p) (ord : ∀ w∈l,v.p<w.p)
    (rep : used=true → ∀ w∈v::l,w.e≠1) :
    tailCheck (v::l).length (productN (v::l)) (productA (v::l)) used = false := by
  have lower : ∀ w∈v::l,1025≤w.p := by
    intro w h
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have := ord w mem; omega
  have bounds := list_bounds (B:=1024) (v::l) (fun w h => (lower w h).trans' (by decide))
  have lb := (list_bounds (v::l) lower).2.2
  have allRep (h : used=true) := list_repeated (v::l) (rep h)
  rw [tailCheck,if_neg (not_lt_of_ge lb)]
  split
  · rename_i one
    have len : l.length+1=1 := one
    have nil : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simpa [productA,productN] using congrArg Bool.not (last_hit v lo)
  · simp only [decide_eq_false_iff_not]
    intro bad
    rcases bad with h|h|⟨u,h⟩
    · exact (not_lt_of_ge bounds.1) (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)
    · exact (not_lt_of_ge bounds.2.1) h
    · exact (not_lt_of_ge (allRep u)) h

theorem scan_sound (l : List PrimePower) (used : Bool)
    (ord : l.Pairwise (fun v w => v.p<w.p)) (one : l.Pairwise (fun v w => v.e≠1 ∨ w.e≠1))
    (rep : used=true → ∀ w∈l,w.e≠1) :
    scan l.length (productN l) (productA l) used=false := by
  induction l generalizing used with
  | nil => simp [scan,productN,productA]
  | cons v l ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    obtain ⟨one1,one2⟩ := List.pairwise_cons.mp one
    have spec := small_head v l ord1
    rw [List.length_cons,scan,spec]
    by_cases sm : v.p≤1024
    · rw [min_eq_left (by omega),if_neg (by omega)]
      have nd : ¬v.p∣productN l := by
        intro h
        obtain ⟨w,hw,eqw⟩ := prime_source v.prime l h
        have := ord1 w hw
        omega
      have ep : v.e≤productN (v::l) :=
        (Nat.lt_pow_self v.prime.one_lt).le.trans (Nat.le_mul_of_pos_right v.value (positive_prod l))
      have st := strip_correct v.p (productN l) nd v.prime.pos _ v.e ep
      change strip v.p (productN (v::l)) (productN (v::l))=_ at st
      rw [st]
      simp only
      have val : productN (v::l)/productN l=v.value :=
        Nat.mul_div_cancel _ (positive_prod l)
      have ev : v.e%2=0 ↔ Even v.e := Nat.even_iff.symm
      have count : (v.p*v.value+(if v.e%2=0 then v.p+2 else 2*v.p+1))/(2*(v.p+1))=v.count := by
        simp only [ev]
        rw [←show 2*(v.p+1)*v.count=v.p*v.value+(if Even v.e then v.p+2 else 2*v.p+1) from v.eqn]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rw [val,count]
      change (if v.count*productA l%v.count≠0 then _ else _) = _
      rw [if_neg (by simp),show productA (v::l)/v.count=productA l from Nat.mul_div_cancel_left _ v.nonempty]
      apply ih _ ord2 one2
      intro h w hw
      by_cases u : used=true
      · exact rep u w (List.mem_cons_of_mem _ hw)
      · have ve : v.e=1 := by simpa [u] using h
        exact (one1 w hw).resolve_left (by simpa using ve)
    · rw [min_eq_right (by omega),if_pos (by decide)]
      exact tail_sound v l used (by omega) ord1 rep

end OrdowskiThree

namespace OrdowskiFour

private theorem predecessor_int {k u v X Y : ℤ} (hk : 4<k) (hu : 2≤u) (hv : 0<v)
    (unit : u^2-k*v^2=1) (hX : 0<X) (big : u<Y) (eqn : X^2-k*Y^2=4-k) :
    let x := u*X-k*v*Y; let y := u*Y-v*X
    0<x ∧ 0<y ∧ y<Y ∧ x^2-k*y^2=4-k ∧ u*x+k*v*y=X ∧ v*x+u*y=Y := by
  dsimp only
  have Yp : 0<Y := by omega
  have sqY : u^2 < Y^2 := by nlinarith only [mul_pos (sub_pos.mpr big) (show 0<Y+u by omega)]
  have dvdiff : (u*Y)^2-(v*X)^2 = Y^2 + (k-4)*v^2 := by
    nlinarith only [congrArg (fun z => z*Y^2) unit,congrArg (fun z => z*v^2) eqn]
  have dh : (u*X)^2-(k*v*Y)^2 = k*(Y^2-u^2)+4*u^2 := by
    nlinarith only [congrArg (fun z => z*(k*Y^2)) unit,congrArg (fun z => z*u^2) eqn]
  have x1 : 0<u*X-k*v*Y := by
    have s : (k*v*Y)^2 < (u*X)^2 := by
      nlinarith only [dh,mul_pos (show 0<k by omega) (sub_pos.mpr sqY),sq_nonneg u]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤u*X by positivity) (show u*X≤k*v*Y by omega)
    nlinarith only [this,s]
  have y1 : 0<u*Y-v*X := by
    have s : (v*X)^2 < (u*Y)^2 := by
      nlinarith only [dvdiff,sq_pos_of_pos Yp,mul_nonneg (by omega : 0≤k-4) (sq_nonneg v)]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤u*Y by positivity) (show u*Y≤v*X by omega)
    nlinarith only [this,s]
  have less : u*Y-v*X<Y := by
    have d : (v*X)^2-((u-1)*Y)^2 = 2*(u-1)*Y^2-(k-4)*v^2 := by
      nlinarith only [dvdiff]
    have z : (k-4)*v^2<Y^2 := by nlinarith only [sqY,unit,sq_nonneg v]
    have s : ((u-1)*Y)^2 < (v*X)^2 := by
      nlinarith only [d,z,mul_nonneg (by omega : 0≤2*(u-1)-1) (sq_nonneg Y)]
    by_contra! neg
    have := mul_self_le_mul_self (show 0≤v*X by positivity) (show v*X≤(u-1)*Y by linarith)
    nlinarith only [this,s]
  refine ⟨x1,y1,less,?_,?_,?_⟩
  · calc
      _ = (u^2-k*v^2)*(X^2-k*Y^2) := by ring
      _ = _ := by rw [unit,eqn,one_mul]
  · nlinarith only [congrArg (fun z => z*X) unit]
  · nlinarith only [congrArg (fun z => z*Y) unit]

theorem pell_induction {k u v : ℕ} (hk : 4<k) (hu : 2≤u) (hv : 0<v)
    (unit : u^2=k*v^2+1) (P : ℕ → ℕ → Prop)
    (seed : ∀ X Y, 0<X → 0<Y → Y≤u → X^2+k=k*Y^2+4 → P X Y)
    (forward : ∀ x y, P x y → P (u*x+k*v*y) (v*x+u*y))
    (X Y : ℕ) (hX : 0<X) (hY : 0<Y) (eqn : X^2+k=k*Y^2+4) : P X Y := by
  induction Y using Nat.strong_induction_on generalizing X with
  | h Y ih =>
    by_cases small : Y≤u
    · exact seed X Y hX hY small eqn
    have un : (u:ℤ)^2=(k:ℤ)*v^2+1 := by exact_mod_cast unit
    have en : (X:ℤ)^2+k=(k:ℤ)*Y^2+4 := by exact_mod_cast eqn
    obtain ⟨px,py,sm,rel,upX,upY⟩ := predecessor_int
      (show 4<(k:ℤ) by exact_mod_cast hk) (show 2≤(u:ℤ) by exact_mod_cast hu)
      (show 0<(v:ℤ) by exact_mod_cast hv) (by linarith only [un])
      (show 0<(X:ℤ) by exact_mod_cast hX) (show (u:ℤ)<Y by omega) (by linarith only [en])
    let x := ((u:ℤ)*X-k*v*Y).toNat
    let y := ((u:ℤ)*Y-v*X).toNat
    have ex : (x:ℤ)=(u:ℤ)*X-k*v*Y := Int.toNat_of_nonneg px.le
    have ey : (y:ℤ)=(u:ℤ)*Y-v*X := Int.toNat_of_nonneg py.le
    rw [←ex,←ey] at rel upX upY
    have enat : x^2+k=k*y^2+4 := by
      exact_mod_cast (show (x:ℤ)^2+k=(k:ℤ)*y^2+4 by linarith only [rel])
    have ux : u*x+k*v*y=X := by exact_mod_cast upX
    have uy : v*x+u*y=Y := by exact_mod_cast upY
    have prev := ih y (by omega) x (by omega) (by omega) enat
    simpa only [ux,uy] using forward x y prev

end OrdowskiFour

namespace OrdowskiFour

private theorem det_bound {P Q H k X Y D : ℤ} (hp : 0<P) (hq : 0<Q)
    (hk : 4<k) (hx : 0<X) (low : Q≤Y) (high : Y<H)
    (norm : D=P^2-k*Q^2) (eqn : X^2-k*Y^2=4-k)
    (approx : |D| * H ≤ 4*P) (scale : (k-4)*Q ≤ 18*P) : |P*Y-Q*X| ≤ 22 := by
  have yp : 0<Y := by omega
  have id : (P*Y-Q*X)*(P*Y+Q*X)=D*Y^2+(k-4)*Q^2 := by
    rw [norm]
    nlinarith only [congrArg (fun z => Q^2*z) eqn]
  have den : 0<P*Y+Q*X := by positivity
  have d1 := (mul_le_mul_of_nonneg_left high.le (abs_nonneg D)).trans approx
  have d2 := mul_le_mul_of_nonneg_right d1 yp.le
  have s1 := mul_le_mul scale low hq.le (show 0≤18*P by positivity)
  have ub := mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg Y)
  have lb := mul_le_mul_of_nonneg_right (neg_le_abs D) (sq_nonneg Y)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right (a := P*Y+Q*X) _ den
    nlinarith only [id,d2,lb,mul_nonneg (show 0≤k-4 by omega) (sq_nonneg Q),mul_pos hq hx,mul_pos hp yp]
  · apply le_of_mul_le_mul_right (a := P*Y+Q*X) _ den
    nlinarith only [id,d2,s1,ub,mul_pos hq hx]

def recover (test : ℕ → ℕ → Bool) (k P Q H u D t w : ℤ) : Bool :=
  let xn := P*t+k*Q*w
  let yn := Q*t+P*w
  let x := xn/D
  let y := yn/D
  if xn%D=0 ∧ yn%D=0 ∧ 0<x ∧ Q≤y ∧ y<H ∧ y≤u then test x.toNat y.toNat else true

def detCheck (test : ℕ → ℕ → Bool) (k P Q H u D w : ℤ) : Bool :=
  let z := k*w^2-(k-4)*D
  let t := z.sqrt
  if t^2=z then recover test k P Q H u D t w && recover test k P Q H u D (-t) w else true

def band (test : ℕ → ℕ → Bool) (k u P Q H : ℤ) : Bool :=
  let D := P^2-k*Q^2
  decide (0<P ∧ 0<Q ∧ D≠0 ∧ |D| * H≤4*P ∧ (k-4)*Q≤18*P) &&
    (List.range 45).all (fun i => detCheck test k P Q H u D ((i:ℤ)-22))

theorem band_sound {test : ℕ → ℕ → Bool} {k u P Q H X Y : ℤ}
    (ok : band test k u P Q H = true) (hk : 4<k) (hx : 0<X) (low : Q≤Y)
    (high : Y<H) (bound : Y≤u) (eqn : X^2-k*Y^2=4-k) : test X.toNat Y.toNat = true := by
  let D := P^2-k*Q^2
  let w := P*Y-Q*X
  let t := P*X-k*Q*Y
  obtain ⟨bounds,scanned⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,hq,dnz,near,scale⟩ := of_decide_eq_true bounds
  have wb : |w| ≤ 22 := det_bound hp hq hk hx low high (D:=D) rfl eqn near scale
  have norm : t^2=k*w^2-(k-4)*D := by
    dsimp [t,w,D]
    nlinarith only [congrArg (fun z => (P^2-k*Q^2)*z) eqn]
  have ex : P*t+k*Q*w=D*X := by dsimp [t,w,D]; ring
  have ey : Q*t+P*w=D*Y := by dsimp [t,w,D]; ring
  let i := (w+22).toNat
  have h := abs_le.mp wb
  have ei : (i:ℤ)-22=w := by dsimp [i]; omega
  have ci : i<45 := by dsimp [i]; omega
  have localCheck := List.all_eq_true.mp scanned i (List.mem_range.mpr ci)
  change detCheck test k P Q H u D ((i:ℤ)-22)=true at localCheck
  rw [ei] at localCheck
  unfold detCheck at localCheck
  rw [←norm] at localCheck
  have root : (t^2).sqrt=|t| := by rw [pow_two,Int.sqrt_eq,Int.natCast_natAbs]
  dsimp only at localCheck
  simp only [root,sq_abs,if_true] at localCheck
  have both := Bool.and_eq_true_iff.mp localCheck
  have good : recover test k P Q H u D t w = true := by
    by_cases pos : 0≤t
    · simpa [abs_of_nonneg pos] using both.1
    · simpa [abs_of_neg (lt_of_not_ge pos)] using both.2
  have dx : (D*X)/D=X := Int.mul_ediv_cancel_left _ dnz
  have dy : (D*Y)/D=Y := Int.mul_ediv_cancel_left _ dnz
  simpa [recover,ex,ey,dx,dy,hx,low,high,bound] using good

def bands (test : ℕ → ℕ → Bool) (k u : ℕ) : List (ℕ×ℕ) → ℕ → ℕ → Bool
  | [], _, Q => decide (u<Q)
  | (R,H)::tail, P, Q => if u<Q then true
      else band test k u P Q H && bands test k u tail R H

theorem bands_sound {test : ℕ → ℕ → Bool} {k u X Y : ℕ}
    (hk : 4<k) (hx : 0<X) (bound : Y≤u) (eqn : X^2+k=k*Y^2+4)
    (l : List (ℕ×ℕ)) (P Q : ℕ) (low : Q≤Y) (yes : bands test k u l P Q = true) :
    test X Y = true := by
  induction l generalizing P Q with
  | nil =>
    have bad : u<Q := of_decide_eq_true yes
    omega
  | cons head tail ih =>
    obtain ⟨R,H⟩ := head
    have hqu : ¬u<Q := by omega
    rw [bands,if_neg hqu] at yes
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp yes
    by_cases high : Y<H
    · have eqz : (X:ℤ)^2+k=(k:ℤ)*Y^2+4 := by exact_mod_cast eqn
      exact band_sound first (by exact_mod_cast hk) (X:=(X:ℤ)) (Y:=(Y:ℤ))
        (by exact_mod_cast hx) (by exact_mod_cast low) (by exact_mod_cast high)
        (by exact_mod_cast bound) (by linarith only [eqz])
    · exact ih R H (by omega) rest

end OrdowskiFour

namespace OrdowskiThree

def orbitLimit : ℕ := 2^8373

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiThree

namespace OrdowskiThree
structure Packet where
  u : ℕ
  v : ℕ
  rays : List (ℕ×ℕ)
  seeds : List (ℕ×ℕ)
end OrdowskiThree

namespace OrdowskiThree

/-- Binary powering of the positive Pell unit, applied to the starting vector. -/
def leap (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ×ℕ → ℕ×ℕ
  | 0,_,_,_,z => z
  | f+1,u,v,j,z =>
    if j=0 then z else
    leap k f (u^2+k*v^2) (2*u*v) (j/2) (if j%2=0 then z else step k u v z)

private theorem double_step (k u v : ℕ) :
    step k (u^2+k*v^2) (2*u*v)=(step k u v)^[2] := by
  funext z
  apply Prod.ext <;> simp [step,Function.iterate_succ_apply] <;> ring

theorem leap_eq (k fuel u v j : ℕ) (z : ℕ×ℕ) (bound : j<2^fuel) :
    leap k fuel u v j z=(step k u v)^[j] z := by
  induction fuel generalizing u v j z with
  | zero =>
    have zero : j=0 := by simpa using bound
    simp [leap,zero]
  | succ fuel ih =>
    rw [leap]
    split
    · simp [*]
    · have small : j/2<2^fuel := by rw [pow_succ] at bound; omega
      rw [ih _ _ _ _ small,double_step,←Function.iterate_mul]
      split
      · have id : 2*(j/2)=j := by omega
        rw [id]
      · have id : j=2*(j/2)+1 := by omega
        conv_rhs => rw [id,Function.iterate_succ_apply]

/-- Separate coordinates keep long proof-checker reductions small. -/
def window (k u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | f+1,x,y => (if x%4=2 ∧ y%2=1 then screen (x/2) ((y+1)/2) else true) &&
      window k u v f (u*x+k*v*y) (v*x+u*y)

private theorem window_ok {k u v : ℕ} (f : ℕ) (z : ℕ×ℕ) (ok : window k u v f z.1 z.2=true)
    (j : ℕ) (small : j<f) : point k ((step k u v)^[j] z)=true := by
  induction f generalizing z j with
  | zero => omega
  | succ f ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => exact first
    | succ j => rw [Function.iterate_succ_apply]; exact ih _ rest _ (by omega)

def blockAt (k u v width j : ℕ) (z : ℕ×ℕ) : Bool :=
  let s := leap k 14 u v (j*width) z
  window k u v width s.1 s.2

def pastEnd (k u v width blocks : ℕ) (z : ℕ×ℕ) : Bool :=
  decide (orbitLimit<(leap k 14 u v (blocks*width) z).2)

theorem block_cover {k u v width blocks : ℕ} {z : ℕ×ℕ} (hu : 0<u) (wp : 0<width)
    (short : blocks*width<2^14) (last : pastEnd k u v width blocks z=true)
    (checks : ∀ j : Fin blocks,blockAt k u v width j.val z=true) : AllGood k u v z := by
  intro j lower
  have mono (j : ℕ) (s : ℕ×ℕ) : s.2≤((step k u v)^[j] s).2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Nat.le_mul_of_pos_left _ hu).trans (Nat.le_add_left _ _))
  have big := of_decide_eq_true last
  change orbitLimit<(leap k 14 u v (blocks*width) z).2 at big
  rw [leap_eq _ _ _ _ _ _ short] at big
  have small : j<blocks*width := by
    by_contra! ge
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ge
    rw [hm,add_comm,Function.iterate_add_apply] at lower
    have le := (mono m ((step k u v)^[blocks*width] z)).trans lower
    omega
  have bi := (Nat.div_lt_iff_lt_mul wp).mpr small
  have check := checks ⟨j/width,bi⟩
  change window k u v width _ _=true at check
  let s := leap k 14 u v (j/width*width) z
  have loc := window_ok width s check (j%width) (Nat.mod_lt _ wp)
  have ix : j/width*width≤j := Nat.div_mul_le_self _ _
  have hs : s=(step k u v)^[j/width*width] z := leap_eq _ _ _ _ _ _ (ix.trans_lt (small.trans short))
  rw [hs,←Function.iterate_add_apply,show j%width+j/width*width=j by
    simpa only [Nat.mul_comm width] using Nat.mod_add_div j width] at loc
  exact loc

theorem packet_blocks {k : ℕ} (c : Packet) (hk : 4<k)
    (good : 2≤c.u ∧ 0<c.v ∧ c.u^2=k*c.v^2+1)
    (covers : OrdowskiFour.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (seeds : ∀ z∈c.seeds,AllGood k c.u c.v z)
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiFour.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiThree

open OeisA224
namespace OrdowskiThree

theorem finish (complete : ∀ k, 25<k → k<214 → IsSquare k ∨ NoPoint k) :
    OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro p q r e f g k hp hq hr po pq qr _ he hf hg shape _ kl ku ns
  change (denominator p q r)^2*((p^e*q^f*r^g)^2-1) ≠ k*numerator p q r e f g*(numerator p q r e f g-denominator p q r)
  intro eqn
  have qo : 3≤q := by omega
  have ro : 3≤r := by omega
  let v : PrimePower := ⟨p,e,hp,po,he⟩
  let w : PrimePower := ⟨q,f,hq,qo,hf⟩
  let z : PrimePower := ⟨r,g,hr,ro,hg⟩
  let N := p^e*q^f*r^g
  let b := a (p^e)*a (q^f)*a (r^g)
  obtain ⟨eqn',bound⟩ := bounded_equation hp hq hr po pq qr he hf hg kl ku ns eqn
  change N^2=k*b*(b-1)+1 at eqn'
  change N≤2^8372 at bound
  have bp : 0<b := mul_pos (mul_pos v.nonempty w.nonempty) z.nonempty
  have big : 60≤N := Nat.mul_le_mul (Nat.mul_le_mul (po.trans v.value_ge)
    ((show 4≤q by omega).trans w.value_ge)) ((show 5≤r by omega).trans z.value_ge)
  have hbn : b≤N := by
    by_contra! small
    have lhs := Nat.pow_le_pow_left (show N≤b-1 by omega) 2
    have rhs := Nat.mul_le_mul (show b-1≤b by omega) (le_refl (b-1))
    have kk := Nat.le_mul_of_pos_left (b*(b-1)) (by omega : 0<k)
    nlinarith only [lhs,rhs,kk,eqn']
  have ymax : 2*b-1≤orbitLimit := by
    exact (show 2*b-1≤2*N from (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hbn)).trans
      ((Nat.mul_le_mul_left 2 bound).trans_eq (pow_succ' (2:ℕ) 8372).symm)
  have norm : (2*N)^2+k=k*(2*b-1)^2+4 := by
    zify [show 1≤b by omega,show 1≤2*b by omega] at eqn' ⊢
    linear_combination 4*eqn'
  obtain sq|points := complete k kl ku
  · exact ns sq
  have hit := points (2*N) (2*b-1) (by omega) (by omega) ymax norm
  have oddN : Odd N := (((hp.odd_of_ne_two (by omega)).pow (n:=e)).mul
    ((hq.odd_of_ne_two (by omega)).pow (n:=f))).mul ((hr.odd_of_ne_two (by omega)).pow (n:=g))
  have parity : 2*N%4=2 := by obtain ⟨x,hx⟩ := oddN; omega
  have yp : (2*b-1)%2=1 := by omega
  have res : screen N b=true := by
    simpa [point,parity,yp,show 2*b-1+1=2*b by omega] using hit
  have ord : [v,w,z].Pairwise (fun a b => a.p<b.p) := by
    simp [v,w,z,pq,qr,pq.trans qr]
  have one : [v,w,z].Pairwise (fun a b => a.e≠1 ∨ b.e≠1) := by
    simp [v,w,z]
    grind
  have sound := scan_sound [v,w,z] false ord one (by simp)
  have NN : productN [v,w,z]=N := by simp [productN,PrimePower.value,v,w,z,N,mul_assoc]
  have BB : productA [v,w,z]=b := by simp [productA,PrimePower.count,PrimePower.value,v,w,z,b,mul_assoc]
  rw [NN,BB] at sound
  rw [screen,if_neg (not_lt_of_ge big)] at res
  change scan 3 N b false=false at sound
  rw [sound] at res
  exact Bool.false_ne_true res
end OrdowskiThree

namespace OrdowskiThree

private def pack26 : Packet := ⟨51,10,[(51,10), (515,101)],[(2,1), (158,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v0 : AllGood 26 51 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v1 : AllGood 26 51 10 (158,31) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done26 : IsSquare 26 ∨ NoPoint 26 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack26 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed26v0
  · exact seed26v1)


private def pack27 : Packet := ⟨26,5,[(26,5), (265,51)],[(2,1), (83,16)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v0 : AllGood 27 26 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v1 : AllGood 27 26 5 (83,16) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done27 : IsSquare 27 ∨ NoPoint 27 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack27 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (83,16)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed27v0
  · exact seed27v1)


private def pack28 : Packet := ⟨127,24,[(16,3), (37,7), (127,24), (1307,247)],[(2,1), (26,5), (58,11), (418,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v0 : AllGood 28 127 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v1 : AllGood 28 127 24 (26,5) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v2 : AllGood 28 127 24 (58,11) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v3 : AllGood 28 127 24 (418,79) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done28 : IsSquare 28 ∨ NoPoint 28 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack28 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (26,5), (58,11), (418,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed28v0
  · exact seed28v1
  · exact seed28v2
  · exact seed28v3)


private def pack29 : Packet := ⟨9801,1820,[(11,2), (16,3), (27,5), (70,13), (727,135), (1524,283), (2251,418), (3775,701), (9801,1820), (101785,18901)],[(2,1), (350,65), (33178,6161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v0 : AllGood 29 9801 1820 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v1 : AllGood 29 9801 1820 (350,65) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v2 : AllGood 29 9801 1820 (33178,6161) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done29 : IsSquare 29 ∨ NoPoint 29 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack29 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (350,65), (33178,6161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed29v0
  · exact seed29v1
  · exact seed29v2)


private def pack30 : Packet := ⟨11,2,[(11,2), (115,21)],[(2,1), (38,7)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v0 : AllGood 30 11 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v1 : AllGood 30 11 2 (38,7) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done30 : IsSquare 30 ∨ NoPoint 30 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack30 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,7)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed30v0
  · exact seed30v1)


private def pack31 : Packet := ⟨1520,273,[(6,1), (11,2), (39,7), (206,37), (657,118), (863,155), (1520,273), (16063,2885)],[(2,1), (33,6), (618,111), (5423,974)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v0 : AllGood 31 1520 273 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v1 : AllGood 31 1520 273 (33,6) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v2 : AllGood 31 1520 273 (618,111) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v3 : AllGood 31 1520 273 (5423,974) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done31 : IsSquare 31 ∨ NoPoint 31 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack31 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (33,6), (618,111), (5423,974)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed31v0
  · exact seed31v1
  · exact seed31v2
  · exact seed31v3)


private def pack32 : Packet := ⟨17,3,[(6,1), (11,2), (17,3), (181,32)],[(2,1), (10,2), (22,4), (62,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v0 : AllGood 32 17 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v1 : AllGood 32 17 3 (10,2) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v2 : AllGood 32 17 3 (22,4) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v3 : AllGood 32 17 3 (62,11) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done32 : IsSquare 32 ∨ NoPoint 32 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack32 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (10,2), (22,4), (62,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed32v0
  · exact seed32v1
  · exact seed32v2
  · exact seed32v3)


private def pack33 : Packet := ⟨23,4,[(6,1), (17,3), (23,4), (247,43)],[(2,1), (86,15)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v0 : AllGood 33 23 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v1 : AllGood 33 23 4 (86,15) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done33 : IsSquare 33 ∨ NoPoint 33 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack33 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (86,15)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed33v0
  · exact seed33v1)


private def pack34 : Packet := ⟨35,6,[(6,1), (29,5), (35,6), (379,65)],[(2,1), (134,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v0 : AllGood 34 35 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v1 : AllGood 34 35 6 (134,23) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done34 : IsSquare 34 ∨ NoPoint 34 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack34 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (134,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed34v0
  · exact seed34v1)


private def pack35 : Packet := ⟨6,1,[(6,1), (65,11)],[(2,1), (23,4)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v0 : AllGood 35 6 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v1 : AllGood 35 6 1 (23,4) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done35 : IsSquare 35 ∨ NoPoint 35 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack35 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (23,4)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed35v0
  · exact seed35v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done36 : IsSquare 36 ∨ NoPoint 36 := Or.inl ⟨6,by decide⟩


private def pack37 : Packet := ⟨73,12,[(73,12), (882,145)],[(2,1), (298,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v0 : AllGood 37 73 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v1 : AllGood 37 73 12 (298,49) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done37 : IsSquare 37 ∨ NoPoint 37 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack37 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (298,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed37v0
  · exact seed37v1)


private theorem checked26 (k : ℕ) (lo : 26≤k) (hi : k<38) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done26
  · exact done27
  · exact done28
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37

private def pack38 : Packet := ⟨37,6,[(37,6), (450,73)],[(2,1), (154,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v0 : AllGood 38 37 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v1 : AllGood 38 37 6 (154,25) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done38 : IsSquare 38 ∨ NoPoint 38 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack38 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (154,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed38v0
  · exact seed38v1)


private def pack39 : Packet := ⟨25,4,[(25,4), (306,49)],[(2,1), (11,2), (37,6), (106,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v0 : AllGood 39 25 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v1 : AllGood 39 25 4 (11,2) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v2 : AllGood 39 25 4 (37,6) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v3 : AllGood 39 25 4 (106,17) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done39 : IsSquare 39 ∨ NoPoint 39 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack39 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (11,2), (37,6), (106,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed39v0
  · exact seed39v1
  · exact seed39v2
  · exact seed39v3)


private def pack40 : Packet := ⟨19,3,[(19,3), (234,37)],[(2,1), (18,3), (82,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v0 : AllGood 40 19 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v1 : AllGood 40 19 3 (18,3) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v2 : AllGood 40 19 3 (82,13) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done40 : IsSquare 40 ∨ NoPoint 40 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack40 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (18,3), (82,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed40v0
  · exact seed40v1
  · exact seed40v2)


private def pack41 : Packet := ⟨2049,320,[(13,2), (32,5), (397,62), (826,129), (2049,320), (25414,3969)],[(2,1), (9022,1409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v0 : AllGood 41 2049 320 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v1 : AllGood 41 2049 320 (9022,1409) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done41 : IsSquare 41 ∨ NoPoint 41 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack41 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (9022,1409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed41v0
  · exact seed41v1)


private def pack42 : Packet := ⟨13,2,[(13,2), (162,25)],[(2,1), (58,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v0 : AllGood 42 13 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v1 : AllGood 42 13 2 (58,9) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done42 : IsSquare 42 ∨ NoPoint 42 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack42 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed42v0
  · exact seed42v1)


private def pack43 : Packet := ⟨3482,531,[(7,1), (13,2), (46,7), (59,9), (341,52), (400,61), (1541,235), (1941,296), (3482,531), (43725,6668)],[(2,1), (131,20), (518,79), (15869,2420)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v0 : AllGood 43 3482 531 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v1 : AllGood 43 3482 531 (131,20) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v2 : AllGood 43 3482 531 (518,79) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v3 : AllGood 43 3482 531 (15869,2420) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done43 : IsSquare 43 ∨ NoPoint 43 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack43 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (131,20), (518,79), (15869,2420)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed43v0
  · exact seed43v1
  · exact seed43v2
  · exact seed43v3)


private def pack44 : Packet := ⟨199,30,[(7,1), (13,2), (20,3), (53,8), (73,11), (126,19), (199,30), (2514,379)],[(2,1), (46,7), (86,13), (922,139)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v0 : AllGood 44 199 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v1 : AllGood 44 199 30 (46,7) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v2 : AllGood 44 199 30 (86,13) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v3 : AllGood 44 199 30 (922,139) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done44 : IsSquare 44 ∨ NoPoint 44 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack44 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (46,7), (86,13), (922,139)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed44v0
  · exact seed44v1
  · exact seed44v2
  · exact seed44v3)


private def pack45 : Packet := ⟨161,24,[(7,1), (20,3), (47,7), (114,17), (161,24), (2046,305)],[(2,1), (758,113)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v0 : AllGood 45 161 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v1 : AllGood 45 161 24 (758,113) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done45 : IsSquare 45 ∨ NoPoint 45 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack45 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (758,113)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed45v0
  · exact seed45v1)


private def pack46 : Packet := ⟨24335,3588,[(7,1), (27,4), (34,5), (61,9), (156,23), (997,147), (2150,317), (3147,464), (5297,781), (19038,2807), (24335,3588), (311058,45863)],[(2,1), (278,41), (1838,271), (116378,17159)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v0 : AllGood 46 24335 3588 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v1 : AllGood 46 24335 3588 (278,41) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v2 : AllGood 46 24335 3588 (1838,271) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v3 : AllGood 46 24335 3588 (116378,17159) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done46 : IsSquare 46 ∨ NoPoint 46 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack46 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (278,41), (1838,271), (116378,17159)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed46v0
  · exact seed46v1
  · exact seed46v2
  · exact seed46v3)


private def pack47 : Packet := ⟨48,7,[(7,1), (41,6), (48,7), (617,90)],[(2,1), (233,34)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v0 : AllGood 47 48 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v1 : AllGood 47 48 7 (233,34) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done47 : IsSquare 47 ∨ NoPoint 47 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack47 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (233,34)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed47v0
  · exact seed47v1)


private def pack48 : Packet := ⟨7,1,[(7,1), (90,13)],[(2,1), (34,5)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v0 : AllGood 48 7 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=46) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v1 : AllGood 48 7 1 (34,5) := by
  apply block_cover (width:=48) (blocks:=46) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done48 : IsSquare 48 ∨ NoPoint 48 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack48 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (34,5)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed48v0
  · exact seed48v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done49 : IsSquare 49 ∨ NoPoint 49 := Or.inl ⟨7,by decide⟩


private theorem checked38 (k : ℕ) (lo : 38≤k) (hi : k<50) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done38
  · exact done39
  · exact done40
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49

private def pack50 : Packet := ⟨99,14,[(99,14), (1393,197)],[(2,1), (502,71)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v0 : AllGood 50 99 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v1 : AllGood 50 99 14 (502,71) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done50 : IsSquare 50 ∨ NoPoint 50 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack50 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (502,71)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed50v0
  · exact seed50v1)


private def pack51 : Packet := ⟨50,7,[(50,7), (707,99)],[(2,1), (257,36)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v0 : AllGood 51 50 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v1 : AllGood 51 50 7 (257,36) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done51 : IsSquare 51 ∨ NoPoint 51 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack51 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (257,36)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed51v0
  · exact seed51v1)


private def pack52 : Packet := ⟨649,90,[(29,4), (36,5), (101,14), (137,19), (649,90), (9223,1279)],[(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v0 : AllGood 52 649 90 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v1 : AllGood 52 649 90 (28,4) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v2 : AllGood 52 649 90 (50,7) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v3 : AllGood 52 649 90 (310,43) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v4 : AllGood 52 649 90 (548,76) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v5 : AllGood 52 649 90 (3382,469) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done52 : IsSquare 52 ∨ NoPoint 52 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack52 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (28,4), (50,7), (310,43), (548,76), (3382,469)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed52v0
  · exact seed52v1
  · exact seed52v2
  · exact seed52v3
  · exact seed52v4
  · exact seed52v5)


private def pack53 : Packet := ⟨66249,9100,[(22,3), (29,4), (51,7), (182,25), (2599,357), (7979,1096), (10578,1453), (18557,2549), (66249,9100), (946043,129949)],[(2,1), (1274,175), (349802,48049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v0 : AllGood 53 66249 9100 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v1 : AllGood 53 66249 9100 (1274,175) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v2 : AllGood 53 66249 9100 (349802,48049) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done53 : IsSquare 53 ∨ NoPoint 53 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack53 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1274,175), (349802,48049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed53v0
  · exact seed53v1
  · exact seed53v2)


private def pack54 : Packet := ⟨485,66,[(15,2), (22,3), (147,20), (169,23), (485,66), (6959,947)],[(2,1), (110,15), (2594,353)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v0 : AllGood 54 485 66 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v1 : AllGood 54 485 66 (110,15) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v2 : AllGood 54 485 66 (2594,353) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done54 : IsSquare 54 ∨ NoPoint 54 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack54 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,15), (2594,353)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed54v0
  · exact seed54v1
  · exact seed54v2)


private def pack55 : Packet := ⟨89,12,[(15,2), (37,5), (89,12), (1283,173)],[(2,1), (13,2), (163,22), (482,65)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v0 : AllGood 55 89 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v1 : AllGood 55 89 12 (13,2) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v2 : AllGood 55 89 12 (163,22) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v3 : AllGood 55 89 12 (482,65) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done55 : IsSquare 55 ∨ NoPoint 55 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack55 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (13,2), (163,22), (482,65)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed55v0
  · exact seed55v1
  · exact seed55v2
  · exact seed55v3)


private def pack56 : Packet := ⟨15,2,[(15,2), (217,29)],[(2,1), (82,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v0 : AllGood 56 15 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=36) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v1 : AllGood 56 15 2 (82,11) := by
  apply block_cover (width:=48) (blocks:=36) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done56 : IsSquare 56 ∨ NoPoint 56 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack56 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (82,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed56v0
  · exact seed56v1)


private def pack57 : Packet := ⟨151,20,[(8,1), (15,2), (68,9), (83,11), (151,20), (2197,291)],[(2,1), (838,111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v0 : AllGood 57 151 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v1 : AllGood 57 151 20 (838,111) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done57 : IsSquare 57 ∨ NoPoint 57 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack57 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (838,111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed57v0
  · exact seed57v1)


private def pack58 : Packet := ⟨19603,2574,[(8,1), (15,2), (23,3), (38,5), (61,8), (99,13), (1447,190), (1546,203), (2993,393), (4539,596), (7532,989), (12071,1585), (19603,2574), (286513,37621)],[(2,1), (114,15), (4638,609), (110086,14455)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v0 : AllGood 58 19603 2574 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v1 : AllGood 58 19603 2574 (114,15) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v2 : AllGood 58 19603 2574 (4638,609) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v3 : AllGood 58 19603 2574 (110086,14455) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done58 : IsSquare 58 ∨ NoPoint 58 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack58 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (114,15), (4638,609), (110086,14455)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed58v0
  · exact seed58v1
  · exact seed58v2
  · exact seed58v3)


private def pack59 : Packet := ⟨530,69,[(8,1), (23,3), (169,22), (361,47), (530,69), (7781,1013)],[(2,1), (61,8), (238,31), (3011,392)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v0 : AllGood 59 530 69 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v1 : AllGood 59 530 69 (61,8) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v2 : AllGood 59 530 69 (238,31) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v3 : AllGood 59 530 69 (3011,392) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done59 : IsSquare 59 ∨ NoPoint 59 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack59 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (61,8), (238,31), (3011,392)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed59v0
  · exact seed59v1
  · exact seed59v2
  · exact seed59v3)


private def pack60 : Packet := ⟨31,4,[(8,1), (23,3), (31,4), (457,59)],[(2,1), (22,3), (38,5), (178,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v0 : AllGood 60 31 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v1 : AllGood 60 31 4 (22,3) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v2 : AllGood 60 31 4 (38,5) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v3 : AllGood 60 31 4 (178,23) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done60 : IsSquare 60 ∨ NoPoint 60 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack60 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22,3), (38,5), (178,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed60v0
  · exact seed60v1
  · exact seed60v2
  · exact seed60v3)


private def pack61 : Packet := ⟨1766319049,226153980,[(8,1), (39,5), (125,16), (164,21), (453,58), (1070,137), (1523,195), (5639,722), (24079,3083), (29718,3805), (440131,56353), (469849,60158), (2319527,296985), (7428430,951113), (9747957,1248098), (26924344,3447309), (63596645,8142716), (90520989,11590025), (335159612,42912791), (1431159437,183241189), (1766319049,226153980), (26159626123,3349396909)],[(2,1), (242,31), (207966322,26627359), (10262754682,1314011089)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v0 : AllGood 61 1766319049 226153980 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v1 : AllGood 61 1766319049 226153980 (242,31) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v2 : AllGood 61 1766319049 226153980 (207966322,26627359) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v3 : AllGood 61 1766319049 226153980 (10262754682,1314011089) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done61 : IsSquare 61 ∨ NoPoint 61 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack61 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (242,31), (207966322,26627359), (10262754682,1314011089)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed61v0
  · exact seed61v1
  · exact seed61v2
  · exact seed61v3)


private theorem checked50 (k : ℕ) (lo : 50≤k) (hi : k<62) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done50
  · exact done51
  · exact done52
  · exact done53
  · exact done54
  · exact done55
  · exact done56
  · exact done57
  · exact done58
  · exact done59
  · exact done60
  · exact done61

private def pack62 : Packet := ⟨63,8,[(8,1), (55,7), (63,8), (937,119)],[(2,1), (370,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v0 : AllGood 62 63 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v1 : AllGood 62 63 8 (370,47) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done62 : IsSquare 62 ∨ NoPoint 62 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack62 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (370,47)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed62v0
  · exact seed62v1)


private def pack63 : Packet := ⟨8,1,[(8,1), (119,15)],[(2,1), (47,6)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v0 : AllGood 63 8 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v1 : AllGood 63 8 1 (47,6) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done63 : IsSquare 63 ∨ NoPoint 63 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack63 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (47,6)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed63v0
  · exact seed63v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done64 : IsSquare 64 ∨ NoPoint 64 := Or.inl ⟨8,by decide⟩


private def pack65 : Packet := ⟨129,16,[(129,16), (2072,257)],[(2,1), (782,97)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v0 : AllGood 65 129 16 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v1 : AllGood 65 129 16 (782,97) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done65 : IsSquare 65 ∨ NoPoint 65 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack65 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (782,97)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed65v0
  · exact seed65v1)


private def pack66 : Packet := ⟨65,8,[(65,8), (1048,129)],[(2,1), (398,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed66v0 : AllGood 66 65 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed66v1 : AllGood 66 65 8 (398,49) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done66 : IsSquare 66 ∨ NoPoint 66 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack66 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (398,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed66v0
  · exact seed66v1)


private def pack67 : Packet := ⟨48842,5967,[(41,5), (90,11), (131,16), (221,27), (1678,205), (1899,232), (3577,437), (9053,1106), (48842,5967), (790525,96578)],[(2,1), (65,8), (270,33), (5697,696), (23582,2881), (302105,36908)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v0 : AllGood 67 48842 5967 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v1 : AllGood 67 48842 5967 (65,8) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v2 : AllGood 67 48842 5967 (270,33) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v3 : AllGood 67 48842 5967 (5697,696) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v4 : AllGood 67 48842 5967 (23582,2881) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v5 : AllGood 67 48842 5967 (302105,36908) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done67 : IsSquare 67 ∨ NoPoint 67 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack67 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (65,8), (270,33), (5697,696), (23582,2881), (302105,36908)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed67v0
  · exact seed67v1
  · exact seed67v2
  · exact seed67v3
  · exact seed67v4
  · exact seed67v5)


private def pack68 : Packet := ⟨33,4,[(33,4), (536,65)],[(2,1), (32,4), (206,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v0 : AllGood 68 33 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v1 : AllGood 68 33 4 (32,4) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v2 : AllGood 68 33 4 (206,25) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done68 : IsSquare 68 ∨ NoPoint 68 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack68 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (32,4), (206,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed68v0
  · exact seed68v1
  · exact seed68v2)


private def pack69 : Packet := ⟨7775,936,[(25,3), (83,10), (108,13), (515,62), (623,75), (2384,287), (7775,936), (126784,15263)],[(2,1), (274,33), (922,111), (49034,5903)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v0 : AllGood 69 7775 936 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v1 : AllGood 69 7775 936 (274,33) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v2 : AllGood 69 7775 936 (922,111) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v3 : AllGood 69 7775 936 (49034,5903) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done69 : IsSquare 69 ∨ NoPoint 69 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack69 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (274,33), (922,111), (49034,5903)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed69v0
  · exact seed69v1
  · exact seed69v2
  · exact seed69v3)


private def pack70 : Packet := ⟨251,30,[(17,2), (25,3), (67,8), (92,11), (251,30), (4108,491)],[(2,1), (58,7), (142,17), (1598,191)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v0 : AllGood 70 251 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v1 : AllGood 70 251 30 (58,7) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v2 : AllGood 70 251 30 (142,17) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v3 : AllGood 70 251 30 (1598,191) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done70 : IsSquare 70 ∨ NoPoint 70 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack70 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,7), (142,17), (1598,191)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed70v0
  · exact seed70v1
  · exact seed70v2
  · exact seed70v3)


private def pack71 : Packet := ⟨3480,413,[(17,2), (42,5), (59,7), (455,54), (514,61), (1483,176), (3480,413), (57163,6784)],[(2,1), (22363,2654)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed71v0 : AllGood 71 3480 413 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed71v1 : AllGood 71 3480 413 (22363,2654) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done71 : IsSquare 71 ∨ NoPoint 71 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack71 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22363,2654)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed71v0
  · exact seed71v1)


private def pack72 : Packet := ⟨17,2,[(17,2), (280,33)],[(2,1), (110,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed72v0 : AllGood 72 17 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed72v1 : AllGood 72 17 2 (110,13) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done72 : IsSquare 72 ∨ NoPoint 72 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack72 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed72v0
  · exact seed72v1)


private def pack73 : Packet := ⟨2281249,267000,[(9,1), (17,2), (94,11), (487,57), (581,68), (1068,125), (17669,2068), (18737,2193), (36406,4261), (200767,23498), (1040241,121751), (1241008,145249), (2281249,267000), (37740992,4417249)],[(2,1), (2042,239), (38542,4511), (14928502,1747249)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v0 : AllGood 73 2281249 267000 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v1 : AllGood 73 2281249 267000 (2042,239) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v2 : AllGood 73 2281249 267000 (38542,4511) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v3 : AllGood 73 2281249 267000 (14928502,1747249) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done73 : IsSquare 73 ∨ NoPoint 73 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack73 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2042,239), (38542,4511), (14928502,1747249)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed73v0
  · exact seed73v1
  · exact seed73v2
  · exact seed73v3)


private theorem checked62 (k : ℕ) (lo : 62≤k) (hi : k<74) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done62
  · exact done63
  · exact done64
  · exact done65
  · exact done66
  · exact done67
  · exact done68
  · exact done69
  · exact done70
  · exact done71
  · exact done72
  · exact done73

private def pack74 : Packet := ⟨3699,430,[(9,1), (17,2), (26,3), (43,5), (714,83), (757,88), (1471,171), (2228,259), (3699,430), (61412,7139)],[(2,1), (146,17), (886,103), (24422,2839)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v0 : AllGood 74 3699 430 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v1 : AllGood 74 3699 430 (146,17) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v2 : AllGood 74 3699 430 (886,103) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v3 : AllGood 74 3699 430 (24422,2839) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done74 : IsSquare 74 ∨ NoPoint 74 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack74 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (146,17), (886,103), (24422,2839)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed74v0
  · exact seed74v1
  · exact seed74v2
  · exact seed74v3)


private def pack75 : Packet := ⟨26,3,[(9,1), (17,2), (26,3), (433,50)],[(2,1), (173,20)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed75v0 : AllGood 75 26 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed75v1 : AllGood 75 26 3 (173,20) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done75 : IsSquare 75 ∨ NoPoint 75 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack75 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (173,20)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed75v0
  · exact seed75v1)


private def pack76 : Packet := ⟨57799,6630,[(9,1), (26,3), (35,4), (61,7), (340,39), (1421,163), (7445,854), (8866,1017), (16311,1871), (41488,4759), (57799,6630), (966272,110839)],[(2,1), (78,9), (1142,131), (1822,209), (26598,3051), (388282,44539)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v0 : AllGood 76 57799 6630 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v1 : AllGood 76 57799 6630 (78,9) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v2 : AllGood 76 57799 6630 (1142,131) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v3 : AllGood 76 57799 6630 (1822,209) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v4 : AllGood 76 57799 6630 (26598,3051) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v5 : AllGood 76 57799 6630 (388282,44539) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done76 : IsSquare 76 ∨ NoPoint 76 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack76 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (78,9), (1142,131), (1822,209), (26598,3051), (388282,44539)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed76v0
  · exact seed76v1
  · exact seed76v2
  · exact seed76v3
  · exact seed76v4
  · exact seed76v5)


private def pack77 : Packet := ⟨351,40,[(9,1), (35,4), (79,9), (272,31), (351,40), (5888,671)],[(2,1), (2378,271)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v0 : AllGood 77 351 40 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v1 : AllGood 77 351 40 (2378,271) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done77 : IsSquare 77 ∨ NoPoint 77 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack77 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2378,271)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed77v0
  · exact seed77v1)


private def pack78 : Packet := ⟨53,6,[(9,1), (44,5), (53,6), (892,101)],[(2,1), (362,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed78v0 : AllGood 78 53 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed78v1 : AllGood 78 53 6 (362,41) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done78 : IsSquare 78 ∨ NoPoint 78 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack78 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (362,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed78v0
  · exact seed78v1)


private def pack79 : Packet := ⟨80,9,[(9,1), (71,8), (80,9), (1351,152)],[(2,1), (551,62)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed79v0 : AllGood 79 80 9 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed79v1 : AllGood 79 80 9 (551,62) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done79 : IsSquare 79 ∨ NoPoint 79 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack79 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (551,62)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed79v0
  · exact seed79v1)


private def pack80 : Packet := ⟨9,1,[(9,1), (152,17)],[(2,1), (62,7)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed80v0 : AllGood 80 9 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=42) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed80v1 : AllGood 80 9 1 (62,7) := by
  apply block_cover (width:=48) (blocks:=42) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done80 : IsSquare 80 ∨ NoPoint 80 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack80 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (62,7)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed80v0
  · exact seed80v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done81 : IsSquare 81 ∨ NoPoint 81 := Or.inl ⟨9,by decide⟩


private def pack82 : Packet := ⟨163,18,[(163,18), (2943,325)],[(2,1), (1150,127)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed82v0 : AllGood 82 163 18 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed82v1 : AllGood 82 163 18 (1150,127) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done82 : IsSquare 82 ∨ NoPoint 82 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack82 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1150,127)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed82v0
  · exact seed82v1)


private def pack83 : Packet := ⟨82,9,[(82,9), (1485,163)],[(2,1), (583,64)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed83v0 : AllGood 83 82 9 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed83v1 : AllGood 83 82 9 (583,64) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done83 : IsSquare 83 ∨ NoPoint 83 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack83 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (583,64)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed83v0
  · exact seed83v1)


private def pack84 : Packet := ⟨55,6,[(55,6), (999,109)],[(2,1), (16,2), (26,3), (82,9), (128,14), (394,43)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v0 : AllGood 84 55 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v1 : AllGood 84 55 6 (16,2) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v2 : AllGood 84 55 6 (26,3) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v3 : AllGood 84 55 6 (82,9) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v4 : AllGood 84 55 6 (128,14) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v5 : AllGood 84 55 6 (394,43) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done84 : IsSquare 84 ∨ NoPoint 84 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack84 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (16,2), (26,3), (82,9), (128,14), (394,43)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed84v0
  · exact seed84v1
  · exact seed84v2
  · exact seed84v3
  · exact seed84v4
  · exact seed84v5)


private def pack85 : Packet := ⟨285769,30996,[(37,4), (46,5), (83,9), (378,41), (6887,747), (27926,3029), (34813,3776), (62739,6805), (285769,30996), (5206581,564733)],[(2,1), (138,15), (3402,369), (83778,9087), (2063122,223777)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v0 : AllGood 85 285769 30996 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v1 : AllGood 85 285769 30996 (138,15) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v2 : AllGood 85 285769 30996 (3402,369) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v3 : AllGood 85 285769 30996 (83778,9087) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v4 : AllGood 85 285769 30996 (2063122,223777) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done85 : IsSquare 85 ∨ NoPoint 85 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack85 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (138,15), (3402,369), (83778,9087), (2063122,223777)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact seed85v0
  · exact seed85v1
  · exact seed85v2
  · exact seed85v3
  · exact seed85v4)


private theorem checked74 (k : ℕ) (lo : 74≤k) (hi : k<86) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done74
  · exact done75
  · exact done76
  · exact done77
  · exact done78
  · exact done79
  · exact done80
  · exact done81
  · exact done82
  · exact done83
  · exact done84
  · exact done85

private def pack86 : Packet := ⟨10405,1122,[(28,3), (37,4), (65,7), (102,11), (881,95), (983,106), (1864,201), (2847,307), (10405,1122), (190137,20503)],[(2,1), (75682,8161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v0 : AllGood 86 10405 1122 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v1 : AllGood 86 10405 1122 (75682,8161) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done86 : IsSquare 86 ∨ NoPoint 86 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack86 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (75682,8161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed86v0
  · exact seed86v1)


private def pack87 : Packet := ⟨28,3,[(28,3), (513,55)],[(2,1), (205,22)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed87v0 : AllGood 87 28 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed87v1 : AllGood 87 28 3 (205,22) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done87 : IsSquare 87 ∨ NoPoint 87 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack87 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (205,22)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed87v0
  · exact seed87v1)


private def pack88 : Packet := ⟨197,21,[(19,2), (28,3), (47,5), (75,8), (197,21), (3621,386)],[(2,1), (46,5), (178,19), (1454,155)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v0 : AllGood 88 197 21 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v1 : AllGood 88 197 21 (46,5) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v2 : AllGood 88 197 21 (178,19) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v3 : AllGood 88 197 21 (1454,155) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done88 : IsSquare 88 ∨ NoPoint 88 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack88 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (46,5), (178,19), (1454,155)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed88v0
  · exact seed88v1
  · exact seed88v2
  · exact seed88v3)


private def pack89 : Packet := ⟨500001,53000,[(19,2), (66,7), (217,23), (500,53), (9217,977), (18934,2007), (66019,6998), (216991,23001), (500001,53000), (9217009,977001)],[(2,1), (1066,113), (19934,2113), (3716998,394001)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v0 : AllGood 89 500001 53000 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v1 : AllGood 89 500001 53000 (1066,113) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v2 : AllGood 89 500001 53000 (19934,2113) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v3 : AllGood 89 500001 53000 (3716998,394001) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done89 : IsSquare 89 ∨ NoPoint 89 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack89 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1066,113), (19934,2113), (3716998,394001)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed89v0
  · exact seed89v1
  · exact seed89v2
  · exact seed89v3)


private def pack90 : Packet := ⟨19,2,[(19,2), (351,37)],[(2,1), (142,15)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed90v0 : AllGood 90 19 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed90v1 : AllGood 90 19 2 (142,15) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done90 : IsSquare 90 ∨ NoPoint 90 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack90 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,15)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed90v0
  · exact seed90v1)


private def pack91 : Packet := ⟨1574,165,[(10,1), (19,2), (105,11), (124,13), (725,76), (849,89), (1574,165), (29181,3059)],[(2,1), (37,4), (1822,191), (11867,1244)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v0 : AllGood 91 1574 165 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v1 : AllGood 91 1574 165 (37,4) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v2 : AllGood 91 1574 165 (1822,191) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v3 : AllGood 91 1574 165 (11867,1244) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done91 : IsSquare 91 ∨ NoPoint 91 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack91 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (37,4), (1822,191), (11867,1244)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed91v0
  · exact seed91v1
  · exact seed91v2
  · exact seed91v3)


private def pack92 : Packet := ⟨1151,120,[(10,1), (19,2), (48,5), (211,22), (470,49), (681,71), (1151,120), (21399,2231)],[(2,1), (182,19), (278,29), (8738,911)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v0 : AllGood 92 1151 120 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v1 : AllGood 92 1151 120 (182,19) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v2 : AllGood 92 1151 120 (278,29) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v3 : AllGood 92 1151 120 (8738,911) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done92 : IsSquare 92 ∨ NoPoint 92 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack92 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (182,19), (278,29), (8738,911)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed92v0
  · exact seed92v1
  · exact seed92v2
  · exact seed92v3)


private def pack93 : Packet := ⟨12151,1260,[(10,1), (19,2), (29,3), (135,14), (839,87), (3491,362), (4330,449), (7821,811), (12151,1260), (226539,23491)],[(2,1), (92878,9631)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed93v0 : AllGood 93 12151 1260 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed93v1 : AllGood 93 12151 1260 (92878,9631) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done93 : IsSquare 93 ∨ NoPoint 93 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack93 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (92878,9631)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed93v0
  · exact seed93v1)


private def pack94 : Packet := ⟨2143295,221064,[(10,1), (29,3), (97,10), (126,13), (223,23), (1241,128), (1464,151), (12953,1336), (14417,1487), (85038,8771), (99455,10258), (184493,19029), (652934,67345), (1490361,153719), (2143295,221064), (40069671,4132871)],[(2,1), (378,39), (3946,407), (24442,2521), (255114,26313), (16493426,1701167)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v0 : AllGood 94 2143295 221064 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v1 : AllGood 94 2143295 221064 (378,39) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v2 : AllGood 94 2143295 221064 (3946,407) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v3 : AllGood 94 2143295 221064 (24442,2521) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v4 : AllGood 94 2143295 221064 (255114,26313) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v5 : AllGood 94 2143295 221064 (16493426,1701167) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done94 : IsSquare 94 ∨ NoPoint 94 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack94 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (378,39), (3946,407), (24442,2521), (255114,26313), (16493426,1701167)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed94v0
  · exact seed94v1
  · exact seed94v2
  · exact seed94v3
  · exact seed94v4
  · exact seed94v5)


private def pack95 : Packet := ⟨39,4,[(10,1), (29,3), (39,4), (731,75)],[(2,1), (17,2), (97,10), (302,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v0 : AllGood 95 39 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v1 : AllGood 95 39 4 (17,2) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v2 : AllGood 95 39 4 (97,10) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v3 : AllGood 95 39 4 (302,31) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done95 : IsSquare 95 ∨ NoPoint 95 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack95 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (17,2), (97,10), (302,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed95v0
  · exact seed95v1
  · exact seed95v2
  · exact seed95v3)


private def pack96 : Packet := ⟨49,5,[(10,1), (39,4), (49,5), (921,94)],[(2,1), (38,4), (58,6), (382,39)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v0 : AllGood 96 49 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v1 : AllGood 96 49 5 (38,4) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v2 : AllGood 96 49 5 (58,6) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v3 : AllGood 96 49 5 (382,39) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done96 : IsSquare 96 ∨ NoPoint 96 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack96 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,4), (58,6), (382,39)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed96v0
  · exact seed96v1
  · exact seed96v2
  · exact seed96v3)


private def pack97 : Packet := ⟨62809633,6377352,[(10,1), (59,6), (69,7), (128,13), (197,20), (325,33), (522,53), (847,86), (4757,483), (5604,569), (105629,10725), (111233,11294), (661794,67195), (773027,78489), (1434821,145684), (2207848,224173), (3642669,369857), (5850517,594030), (9493186,963887), (53316447,5413465), (62809633,6377352), (1183889841,120205801)],[(2,1), (778,79), (3753902,381151), (492983878,50054929)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v0 : AllGood 97 62809633 6377352 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v1 : AllGood 97 62809633 6377352 (778,79) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v2 : AllGood 97 62809633 6377352 (3753902,381151) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v3 : AllGood 97 62809633 6377352 (492983878,50054929) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done97 : IsSquare 97 ∨ NoPoint 97 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack97 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (778,79), (3753902,381151), (492983878,50054929)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed97v0
  · exact seed97v1
  · exact seed97v2
  · exact seed97v3)


private theorem checked86 (k : ℕ) (lo : 86≤k) (hi : k<98) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done86
  · exact done87
  · exact done88
  · exact done89
  · exact done90
  · exact done91
  · exact done92
  · exact done93
  · exact done94
  · exact done95
  · exact done96
  · exact done97

private def pack98 : Packet := ⟨99,10,[(10,1), (89,9), (99,10), (1871,189)],[(2,1), (782,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v0 : AllGood 98 99 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v1 : AllGood 98 99 10 (782,79) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done98 : IsSquare 98 ∨ NoPoint 98 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack98 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (782,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed98v0
  · exact seed98v1)


private def pack99 : Packet := ⟨10,1,[(10,1), (189,19)],[(2,1), (79,8)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed99v0 : AllGood 99 10 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=41) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed99v1 : AllGood 99 10 1 (79,8) := by
  apply block_cover (width:=48) (blocks:=41) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done99 : IsSquare 99 ∨ NoPoint 99 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack99 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (79,8)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed99v0
  · exact seed99v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done100 : IsSquare 100 ∨ NoPoint 100 := Or.inl ⟨10,by decide⟩


private def pack101 : Packet := ⟨201,20,[(201,20), (4030,401)],[(2,1), (1618,161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v0 : AllGood 101 201 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v1 : AllGood 101 201 20 (1618,161) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done101 : IsSquare 101 ∨ NoPoint 101 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack101 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1618,161)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed101v0
  · exact seed101v1)


private def pack102 : Packet := ⟨101,10,[(101,10), (2030,201)],[(2,1), (70,7), (818,81)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v0 : AllGood 102 101 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v1 : AllGood 102 101 10 (70,7) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v2 : AllGood 102 101 10 (818,81) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done102 : IsSquare 102 ∨ NoPoint 102 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack102 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,7), (818,81)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed102v0
  · exact seed102v1
  · exact seed102v2)


private def pack103 : Packet := ⟨227528,22419,[(61,6), (71,7), (203,20), (274,27), (477,47), (4567,450), (5044,497), (9611,947), (24266,2391), (33877,3338), (227528,22419), (4584437,451718)],[(2,1), (101,10), (822,81), (13701,1350), (111242,10961), (1854101,182690)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v0 : AllGood 103 227528 22419 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v1 : AllGood 103 227528 22419 (101,10) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v2 : AllGood 103 227528 22419 (822,81) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v3 : AllGood 103 227528 22419 (13701,1350) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v4 : AllGood 103 227528 22419 (111242,10961) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v5 : AllGood 103 227528 22419 (1854101,182690) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done103 : IsSquare 103 ∨ NoPoint 103 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack103 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (101,10), (822,81), (13701,1350), (111242,10961), (1854101,182690)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed103v0
  · exact seed103v1
  · exact seed103v2
  · exact seed103v3
  · exact seed103v4
  · exact seed103v5)


private def pack104 : Packet := ⟨51,5,[(51,5), (1030,101)],[(2,1), (50,5), (418,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v0 : AllGood 104 51 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v1 : AllGood 104 51 5 (50,5) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v2 : AllGood 104 51 5 (418,41) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done104 : IsSquare 104 ∨ NoPoint 104 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack104 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (50,5), (418,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed104v0
  · exact seed104v1
  · exact seed104v2)


private def pack105 : Packet := ⟨41,4,[(41,4), (830,81)],[(2,1), (338,33)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed105v0 : AllGood 105 41 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed105v1 : AllGood 105 41 4 (338,33) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done105 : IsSquare 105 ∨ NoPoint 105 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack105 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (338,33)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed105v0
  · exact seed105v1)


private def pack106 : Packet := ⟨32080051,3115890,[(31,3), (72,7), (103,10), (175,17), (278,27), (453,44), (1184,115), (4005,389), (81284,7895), (247857,24074), (576998,56043), (824855,80117), (1401853,136160), (2226708,216277), (3628561,352437), (9483830,921151), (32080051,3115890), (651084850,63238951)],[(2,1), (422,41), (3876418,376511), (266124238,25848271)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v0 : AllGood 106 32080051 3115890 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v1 : AllGood 106 32080051 3115890 (422,41) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v2 : AllGood 106 32080051 3115890 (3876418,376511) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v3 : AllGood 106 32080051 3115890 (266124238,25848271) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done106 : IsSquare 106 ∨ NoPoint 106 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack106 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (422,41), (3876418,376511), (266124238,25848271)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed106v0
  · exact seed106v1
  · exact seed106v2
  · exact seed106v3)


private def pack107 : Packet := ⟨962,93,[(21,2), (31,3), (300,29), (331,32), (962,93), (19571,1892)],[(2,1), (8027,776)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed107v0 : AllGood 107 962 93 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed107v1 : AllGood 107 962 93 (8027,776) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done107 : IsSquare 107 ∨ NoPoint 107 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack107 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8027,776)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed107v0
  · exact seed107v1)


private def pack108 : Packet := ⟨1351,130,[(21,2), (31,3), (52,5), (239,23), (291,28), (530,51), (1351,130), (27550,2651)],[(2,1), (218,21), (322,31), (11338,1091)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v0 : AllGood 108 1351 130 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v1 : AllGood 108 1351 130 (218,21) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v2 : AllGood 108 1351 130 (322,31) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v3 : AllGood 108 1351 130 (11338,1091) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done108 : IsSquare 108 ∨ NoPoint 108 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack108 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (218,21), (322,31), (11338,1091)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed108v0
  · exact seed108v1
  · exact seed108v2
  · exact seed108v3)


private def pack109 : Packet := ⟨158070671986249,15140424455100,[(21,2), (73,7), (94,9), (261,25), (1138,109), (1399,134), (9532,913), (58591,5612), (68123,6525), (331083,31712), (730289,69949), (1061372,101661), (3914405,374932), (8890182,851525), (181718045,17405432), (372326272,35662389), (1298696861,124392599), (1671023133,160054988), (4640743127,444502575), (20233995641,1938065288), (24874738768,2382567863), (169482428249,16233472466), (1041769308262,99783402659), (1211251736511,116016875125), (5886776254306,563850903159), (12984804245123,1243718681443), (18871580499429,1807569584602), (69599545743410,6666427435249), (158070671986249,15140424455100), (3231012985468390,309474916537249)],[(2,1), (2182,209), (31394,3007), (11012926,1054847), (753542726,72176303), (264340640194,25319241343), (3803237637782,364284097841), (1334164921633402,127789823076049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v0 : AllGood 109 158070671986249 15140424455100 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v1 : AllGood 109 158070671986249 15140424455100 (2182,209) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v2 : AllGood 109 158070671986249 15140424455100 (31394,3007) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v3 : AllGood 109 158070671986249 15140424455100 (11012926,1054847) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v4 : AllGood 109 158070671986249 15140424455100 (753542726,72176303) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v5 : AllGood 109 158070671986249 15140424455100 (264340640194,25319241343) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v6 : AllGood 109 158070671986249 15140424455100 (3803237637782,364284097841) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v7 : AllGood 109 158070671986249 15140424455100 (1334164921633402,127789823076049) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done109 : IsSquare 109 ∨ NoPoint 109 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack109 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2182,209), (31394,3007), (11012926,1054847), (753542726,72176303), (264340640194,25319241343), (3803237637782,364284097841), (1334164921633402,127789823076049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed109v0
  · exact seed109v1
  · exact seed109v2
  · exact seed109v3
  · exact seed109v4
  · exact seed109v5
  · exact seed109v6
  · exact seed109v7)


private theorem checked98 (k : ℕ) (lo : 98≤k) (hi : k<110) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done98
  · exact done99
  · exact done100
  · exact done101
  · exact done102
  · exact done103
  · exact done104
  · exact done105
  · exact done106
  · exact done107
  · exact done108
  · exact done109

private def pack110 : Packet := ⟨21,2,[(21,2), (430,41)],[(2,1), (178,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v0 : AllGood 110 21 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v1 : AllGood 110 21 2 (178,17) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done110 : IsSquare 110 ∨ NoPoint 110 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack110 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (178,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed110v0
  · exact seed110v1)


private def pack111 : Packet := ⟨295,28,[(11,1), (21,2), (137,13), (158,15), (295,28), (6058,575)],[(2,1), (2518,239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed111v0 : AllGood 111 295 28 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed111v1 : AllGood 111 295 28 (2518,239) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done111 : IsSquare 111 ∨ NoPoint 111 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack111 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2518,239)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed111v0
  · exact seed111v1)


private def pack112 : Packet := ⟨127,12,[(11,1), (21,2), (53,5), (74,7), (127,12), (2614,247)],[(2,1), (30,3), (222,21), (1090,103)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v0 : AllGood 112 127 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v1 : AllGood 112 127 12 (30,3) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v2 : AllGood 112 127 12 (222,21) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v3 : AllGood 112 127 12 (1090,103) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done112 : IsSquare 112 ∨ NoPoint 112 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack112 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (30,3), (222,21), (1090,103)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed112v0
  · exact seed112v1
  · exact seed112v2
  · exact seed112v3)


private def pack113 : Packet := ⟨1204353,113296,[(11,1), (21,2), (32,3), (85,8), (202,19), (287,27), (489,46), (776,73), (16009,1506), (16785,1579), (32794,3085), (49579,4664), (131952,12413), (313483,29490), (445435,41903), (758918,71393), (1204353,113296), (24845978,2337313)],[(2,1), (10393742,977761)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v0 : AllGood 113 1204353 113296 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v1 : AllGood 113 1204353 113296 (10393742,977761) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done113 : IsSquare 113 ∨ NoPoint 113 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack113 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (10393742,977761)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed113v0
  · exact seed113v1)


private def pack114 : Packet := ⟨1025,96,[(11,1), (32,3), (331,31), (694,65), (1025,96), (21194,1985)],[(2,1), (74,7), (758,71), (8894,833)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v0 : AllGood 114 1025 96 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v1 : AllGood 114 1025 96 (74,7) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v2 : AllGood 114 1025 96 (758,71) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v3 : AllGood 114 1025 96 (8894,833) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done114 : IsSquare 114 ∨ NoPoint 114 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack114 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (74,7), (758,71), (8894,833)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed114v0
  · exact seed114v1
  · exact seed114v2
  · exact seed114v3)


private def pack115 : Packet := ⟨1126,105,[(11,1), (32,3), (43,4), (75,7), (118,11), (193,18), (311,29), (815,76), (1126,105), (23335,2176)],[(2,1), (182,17), (343,32), (9823,916)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v0 : AllGood 115 1126 105 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v1 : AllGood 115 1126 105 (182,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v2 : AllGood 115 1126 105 (343,32) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v3 : AllGood 115 1126 105 (9823,916) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done115 : IsSquare 115 ∨ NoPoint 115 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack115 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (182,17), (343,32), (9823,916)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed115v0
  · exact seed115v1
  · exact seed115v2
  · exact seed115v3)


private def pack116 : Packet := ⟨9801,910,[(11,1), (43,4), (97,9), (140,13), (657,61), (797,74), (2251,209), (7550,701), (9801,910), (203570,18901)],[(2,1), (118,11), (172,16), (3188,296), (4642,431), (85958,7981)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v0 : AllGood 116 9801 910 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v1 : AllGood 116 9801 910 (118,11) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v2 : AllGood 116 9801 910 (172,16) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v3 : AllGood 116 9801 910 (3188,296) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v4 : AllGood 116 9801 910 (4642,431) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v5 : AllGood 116 9801 910 (85958,7981) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done116 : IsSquare 116 ∨ NoPoint 116 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack116 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (118,11), (172,16), (3188,296), (4642,431), (85958,7981)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed116v0
  · exact seed116v1
  · exact seed116v2
  · exact seed116v3
  · exact seed116v4
  · exact seed116v5)


private def pack117 : Packet := ⟨649,60,[(11,1), (54,5), (119,11), (530,49), (649,60), (13510,1249)],[(2,1), (5722,529)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed117v0 : AllGood 117 649 60 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed117v1 : AllGood 117 649 60 (5722,529) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done117 : IsSquare 117 ∨ NoPoint 117 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack117 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5722,529)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed117v0
  · exact seed117v1)


private def pack118 : Packet := ⟨306917,28254,[(11,1), (76,7), (239,22), (554,51), (5779,532), (12112,1115), (42115,3877), (264802,24377), (306917,28254), (6403142,589457)],[(2,1), (706,65), (24778,2281), (2720138,250409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v0 : AllGood 118 306917 28254 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v1 : AllGood 118 306917 28254 (706,65) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v2 : AllGood 118 306917 28254 (24778,2281) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v3 : AllGood 118 306917 28254 (2720138,250409) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done118 : IsSquare 118 ∨ NoPoint 118 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack118 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (706,65), (24778,2281), (2720138,250409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed118v0
  · exact seed118v1
  · exact seed118v2
  · exact seed118v3)


private def pack119 : Packet := ⟨120,11,[(11,1), (109,10), (120,11), (2509,230)],[(2,1), (19,2), (338,31), (1069,98)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v0 : AllGood 119 120 11 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v1 : AllGood 119 120 11 (19,2) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v2 : AllGood 119 120 11 (338,31) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v3 : AllGood 119 120 11 (1069,98) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done119 : IsSquare 119 ∨ NoPoint 119 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack119 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (19,2), (338,31), (1069,98)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed119v0
  · exact seed119v1
  · exact seed119v2
  · exact seed119v3)


private def pack120 : Packet := ⟨11,1,[(11,1), (230,21)],[(2,1), (98,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed120v0 : AllGood 120 11 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed120v1 : AllGood 120 11 1 (98,9) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done120 : IsSquare 120 ∨ NoPoint 120 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack120 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (98,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed120v0
  · exact seed120v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done121 : IsSquare 121 ∨ NoPoint 121 := Or.inl ⟨11,by decide⟩


private theorem checked110 (k : ℕ) (lo : 110≤k) (hi : k<122) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done110
  · exact done111
  · exact done112
  · exact done113
  · exact done114
  · exact done115
  · exact done116
  · exact done117
  · exact done118
  · exact done119
  · exact done120
  · exact done121

private def pack122 : Packet := ⟨243,22,[(243,22), (5357,485)],[(2,1), (2198,199)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed122v0 : AllGood 122 243 22 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed122v1 : AllGood 122 243 22 (2198,199) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done122 : IsSquare 122 ∨ NoPoint 122 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack122 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2198,199)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed122v0
  · exact seed122v1)


private def pack123 : Packet := ⟨122,11,[(122,11), (2695,243)],[(2,1), (43,4), (166,15), (1109,100)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v0 : AllGood 123 122 11 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v1 : AllGood 123 122 11 (43,4) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v2 : AllGood 123 122 11 (166,15) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v3 : AllGood 123 122 11 (1109,100) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done123 : IsSquare 123 ∨ NoPoint 123 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack123 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (43,4), (166,15), (1109,100)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed123v0
  · exact seed123v1
  · exact seed123v2
  · exact seed123v3)


private def pack124 : Packet := ⟨4620799,414960,[(78,7), (167,15), (245,22), (412,37), (657,59), (2383,214), (3040,273), (14543,1306), (17583,1579), (67292,6043), (84875,7622), (152167,13665), (237042,21287), (626251,56239), (4620799,414960), (102283829,9185359)],[(2,1), (122,11), (746,67), (13886,1247), (19966,1793), (371626,33373), (2267962,203669), (42213442,3790879)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v0 : AllGood 124 4620799 414960 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v1 : AllGood 124 4620799 414960 (122,11) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v2 : AllGood 124 4620799 414960 (746,67) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v3 : AllGood 124 4620799 414960 (13886,1247) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v4 : AllGood 124 4620799 414960 (19966,1793) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v5 : AllGood 124 4620799 414960 (371626,33373) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v6 : AllGood 124 4620799 414960 (2267962,203669) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v7 : AllGood 124 4620799 414960 (42213442,3790879) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done124 : IsSquare 124 ∨ NoPoint 124 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack124 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (122,11), (746,67), (13886,1247), (19966,1793), (371626,33373), (2267962,203669), (42213442,3790879)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed124v0
  · exact seed124v1
  · exact seed124v2
  · exact seed124v3
  · exact seed124v4
  · exact seed124v5
  · exact seed124v6
  · exact seed124v7)


private def pack125 : Packet := ⟨930249,83204,[(56,5), (67,6), (123,11), (682,61), (15127,1353), (76317,6826), (91444,8179), (167761,15005), (930249,83204), (20633239,1845493)],[(2,1), (7502,671), (8540002,763841)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v0 : AllGood 125 930249 83204 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v1 : AllGood 125 930249 83204 (7502,671) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v2 : AllGood 125 930249 83204 (8540002,763841) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done125 : IsSquare 125 ∨ NoPoint 125 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack125 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (7502,671), (8540002,763841)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed125v0
  · exact seed125v1
  · exact seed125v2)


private def pack126 : Packet := ⟨449,40,[(45,4), (101,9), (449,40), (9979,889)],[(2,1), (4142,369)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed126v0 : AllGood 126 449 40 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed126v1 : AllGood 126 449 40 (4142,369) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done126 : IsSquare 126 ∨ NoPoint 126 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack126 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4142,369)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed126v0
  · exact seed126v1)


private def pack127 : Packet := ⟨4730624,419775,[(34,3), (45,4), (124,11), (293,26), (2175,193), (24218,2149), (171701,15236), (367620,32621), (906941,80478), (1274561,113099), (4730624,419775), (105348289,9348149)],[(2,1), (383,34), (759458,67391), (43850177,3891074)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v0 : AllGood 127 4730624 419775 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v1 : AllGood 127 4730624 419775 (383,34) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v2 : AllGood 127 4730624 419775 (759458,67391) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v3 : AllGood 127 4730624 419775 (43850177,3891074) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done127 : IsSquare 127 ∨ NoPoint 127 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack127 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (383,34), (759458,67391), (43850177,3891074)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed127v0
  · exact seed127v1
  · exact seed127v2
  · exact seed127v3)


private def pack128 : Packet := ⟨577,51,[(34,3), (181,16), (577,51), (12875,1138)],[(2,1), (158,14), (226,20), (5374,475)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v0 : AllGood 128 577 51 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v1 : AllGood 128 577 51 (158,14) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v2 : AllGood 128 577 51 (226,20) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v3 : AllGood 128 577 51 (5374,475) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done128 : IsSquare 128 ∨ NoPoint 128 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack128 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,14), (226,20), (5374,475)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed128v0
  · exact seed128v1
  · exact seed128v2
  · exact seed128v3)


private def pack129 : Packet := ⟨16855,1484,[(23,2), (34,3), (125,11), (159,14), (1079,95), (1238,109), (4793,422), (6031,531), (16855,1484), (376841,33179)],[(2,1), (170,15), (6190,545), (157726,13887)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v0 : AllGood 129 16855 1484 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v1 : AllGood 129 16855 1484 (170,15) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v2 : AllGood 129 16855 1484 (6190,545) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v3 : AllGood 129 16855 1484 (157726,13887) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done129 : IsSquare 129 ∨ NoPoint 129 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack129 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (170,15), (6190,545), (157726,13887)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed129v0
  · exact seed129v1
  · exact seed129v2
  · exact seed129v3)


private def pack130 : Packet := ⟨6499,570,[(23,2), (57,5), (1277,112), (2611,229), (6499,570), (145589,12769)],[(2,1), (102,9), (262,23), (1562,137), (4002,351), (61102,5359)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v0 : AllGood 130 6499 570 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v1 : AllGood 130 6499 570 (102,9) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v2 : AllGood 130 6499 570 (262,23) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v3 : AllGood 130 6499 570 (1562,137) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v4 : AllGood 130 6499 570 (4002,351) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v5 : AllGood 130 6499 570 (61102,5359) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done130 : IsSquare 130 ∨ NoPoint 130 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack130 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (102,9), (262,23), (1562,137), (4002,351), (61102,5359)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed130v0
  · exact seed130v1
  · exact seed130v2
  · exact seed130v3
  · exact seed130v4
  · exact seed130v5)


private def pack131 : Packet := ⟨10610,927,[(23,2), (103,9), (1156,101), (4727,413), (10610,927), (238147,20807)],[(2,1), (100217,8756)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed131v0 : AllGood 131 10610 927 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed131v1 : AllGood 131 10610 927 (100217,8756) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done131 : IsSquare 131 ∨ NoPoint 131 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack131 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (100217,8756)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed131v0
  · exact seed131v1)


private def pack132 : Packet := ⟨23,2,[(23,2), (517,45)],[(2,1), (20,2), (68,6), (218,19)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v0 : AllGood 132 23 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v1 : AllGood 132 23 2 (20,2) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v2 : AllGood 132 23 2 (68,6) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v3 : AllGood 132 23 2 (218,19) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done132 : IsSquare 132 ∨ NoPoint 132 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack132 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (20,2), (68,6), (218,19)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed132v0
  · exact seed132v1
  · exact seed132v2
  · exact seed132v3)


private def pack133 : Packet := ⟨2588599,224460,[(12,1), (23,2), (173,15), (888,77), (1061,92), (1949,169), (3010,261), (7969,691), (10979,952), (18948,1643), (29927,2595), (168583,14618), (1210008,104921), (1378591,119539), (2588599,224460), (58327769,5057659)],[(2,1), (4786,415), (34886,3025), (24675982,2139679)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v0 : AllGood 133 2588599 224460 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v1 : AllGood 133 2588599 224460 (4786,415) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v2 : AllGood 133 2588599 224460 (34886,3025) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v3 : AllGood 133 2588599 224460 (24675982,2139679) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done133 : IsSquare 133 ∨ NoPoint 133 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack133 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4786,415), (34886,3025), (24675982,2139679)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed133v0
  · exact seed133v1
  · exact seed133v2
  · exact seed133v3)


private theorem checked122 (k : ℕ) (lo : 122≤k) (hi : k<134) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done122
  · exact done123
  · exact done124
  · exact done125
  · exact done126
  · exact done127
  · exact done128
  · exact done129
  · exact done130
  · exact done131
  · exact done132
  · exact done133

private def pack134 : Packet := ⟨145925,12606,[(12,1), (23,2), (58,5), (81,7), (301,26), (382,33), (4121,356), (4503,389), (17630,1523), (22133,1912), (61896,5347), (84029,7259), (145925,12606), (3294379,284591)],[(2,1), (266,23), (35642,3079), (1397354,120713)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v0 : AllGood 134 145925 12606 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v1 : AllGood 134 145925 12606 (266,23) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v2 : AllGood 134 145925 12606 (35642,3079) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v3 : AllGood 134 145925 12606 (1397354,120713) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done134 : IsSquare 134 ∨ NoPoint 134 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack134 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (266,23), (35642,3079), (1397354,120713)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed134v0
  · exact seed134v1
  · exact seed134v2
  · exact seed134v3)


private def pack135 : Packet := ⟨244,21,[(12,1), (23,2), (35,3), (58,5), (93,8), (151,13), (244,21), (5519,475)],[(2,1), (2347,202)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v0 : AllGood 135 244 21 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v1 : AllGood 135 244 21 (2347,202) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done135 : IsSquare 135 ∨ NoPoint 135 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack135 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2347,202)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed135v0
  · exact seed135v1)


private def pack136 : Packet := ⟨35,3,[(12,1), (23,2), (35,3), (793,68)],[(2,1), (338,29)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v0 : AllGood 136 35 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v1 : AllGood 136 35 3 (338,29) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done136 : IsSquare 136 ∨ NoPoint 136 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack136 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (338,29)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed136v0
  · exact seed136v1)


private def pack137 : Packet := ⟨6083073,519712,[(12,1), (35,3), (82,7), (117,10), (199,17), (515,44), (1229,105), (1744,149), (39597,3383), (41341,3532), (122279,10447), (285899,24426), (408178,34873), (694077,59299), (1796332,153471), (4286741,366241), (6083073,519712), (138114347,11799905)],[(2,1), (550,47), (735418,62831), (59034398,5043649)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v0 : AllGood 137 6083073 519712 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v1 : AllGood 137 6083073 519712 (550,47) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v2 : AllGood 137 6083073 519712 (735418,62831) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v3 : AllGood 137 6083073 519712 (59034398,5043649) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done137 : IsSquare 137 ∨ NoPoint 137 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack137 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (550,47), (735418,62831), (59034398,5043649)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed137v0
  · exact seed137v1
  · exact seed137v2
  · exact seed137v3)


private def pack138 : Packet := ⟨47,4,[(12,1), (35,3), (47,4), (1069,91)],[(2,1), (458,39)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v0 : AllGood 138 47 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v1 : AllGood 138 47 4 (458,39) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done138 : IsSquare 138 ∨ NoPoint 138 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack138 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (458,39)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed138v0
  · exact seed138v1)


private def pack139 : Packet := ⟨77563250,6578829,[(12,1), (47,4), (59,5), (224,19), (1627,138), (1851,157), (3478,295), (8807,747), (100355,8512), (209517,17771), (309872,26283), (519389,44054), (3945595,334661), (12356174,1048037), (16301769,1382698), (61261481,5196131), (77563250,6578829), (1767652981,149930369)],[(2,1), (141,12), (554,47), (15987,1356), (327486,27777), (9449357,801484), (37068522,3144111), (759330731,64405592)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v0 : AllGood 139 77563250 6578829 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v1 : AllGood 139 77563250 6578829 (141,12) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v2 : AllGood 139 77563250 6578829 (554,47) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v3 : AllGood 139 77563250 6578829 (15987,1356) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v4 : AllGood 139 77563250 6578829 (327486,27777) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v5 : AllGood 139 77563250 6578829 (9449357,801484) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v6 : AllGood 139 77563250 6578829 (37068522,3144111) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v7 : AllGood 139 77563250 6578829 (759330731,64405592) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done139 : IsSquare 139 ∨ NoPoint 139 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack139 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (141,12), (554,47), (15987,1356), (327486,27777), (9449357,801484), (37068522,3144111), (759330731,64405592)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed139v0
  · exact seed139v1
  · exact seed139v2
  · exact seed139v3
  · exact seed139v4
  · exact seed139v5
  · exact seed139v6
  · exact seed139v7)


private def pack140 : Packet := ⟨71,6,[(12,1), (59,5), (71,6), (1621,137)],[(2,1), (58,5), (82,7), (698,59)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v0 : AllGood 140 71 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v1 : AllGood 140 71 6 (58,5) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v2 : AllGood 140 71 6 (82,7) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v3 : AllGood 140 71 6 (698,59) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done140 : IsSquare 140 ∨ NoPoint 140 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack140 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (58,5), (82,7), (698,59)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed140v0
  · exact seed140v1
  · exact seed140v2
  · exact seed140v3)


private def pack141 : Packet := ⟨95,8,[(12,1), (83,7), (95,8), (2173,183)],[(2,1), (938,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v0 : AllGood 141 95 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v1 : AllGood 141 95 8 (938,79) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done141 : IsSquare 141 ∨ NoPoint 141 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack141 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (938,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed141v0
  · exact seed141v1)


private def pack142 : Packet := ⟨143,12,[(12,1), (131,11), (143,12), (3277,275)],[(2,1), (1418,119)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v0 : AllGood 142 143 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v1 : AllGood 142 143 12 (1418,119) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done142 : IsSquare 142 ∨ NoPoint 142 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack142 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1418,119)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed142v0
  · exact seed142v1)


private def pack143 : Packet := ⟨12,1,[(12,1), (275,23)],[(2,1), (119,10)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v0 : AllGood 143 12 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v1 : AllGood 143 12 1 (119,10) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done143 : IsSquare 143 ∨ NoPoint 143 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack143 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (119,10)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed143v0
  · exact seed143v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done144 : IsSquare 144 ∨ NoPoint 144 := Or.inl ⟨12,by decide⟩


private def pack145 : Packet := ⟨289,24,[(289,24), (6948,577)],[(2,1), (2902,241)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v0 : AllGood 145 289 24 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v1 : AllGood 145 289 24 (2902,241) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done145 : IsSquare 145 ∨ NoPoint 145 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack145 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2902,241)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed145v0
  · exact seed145v1)


private theorem checked134 (k : ℕ) (lo : 134≤k) (hi : k<146) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done134
  · exact done135
  · exact done136
  · exact done137
  · exact done138
  · exact done139
  · exact done140
  · exact done141
  · exact done142
  · exact done143
  · exact done144
  · exact done145

private def pack146 : Packet := ⟨145,12,[(145,12), (3492,289)],[(2,1), (1462,121)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v0 : AllGood 146 145 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v1 : AllGood 146 145 12 (1462,121) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done146 : IsSquare 146 ∨ NoPoint 146 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack146 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1462,121)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed146v0
  · exact seed146v1)


private def pack147 : Packet := ⟨97,8,[(97,8), (2340,193)],[(2,1), (47,4), (145,12), (982,81)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v0 : AllGood 147 97 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v1 : AllGood 147 97 8 (47,4) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v2 : AllGood 147 97 8 (145,12) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v3 : AllGood 147 97 8 (982,81) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done147 : IsSquare 147 ∨ NoPoint 147 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack147 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (47,4), (145,12), (982,81)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed147v0
  · exact seed147v1
  · exact seed147v2
  · exact seed147v3)


private def pack148 : Packet := ⟨73,6,[(73,6), (1764,145)],[(2,1), (72,6), (742,61)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v0 : AllGood 148 73 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v1 : AllGood 148 73 6 (72,6) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v2 : AllGood 148 73 6 (742,61) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done148 : IsSquare 148 ∨ NoPoint 148 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack148 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (72,6), (742,61)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed148v0
  · exact seed148v1
  · exact seed148v2)


private def pack149 : Packet := ⟨25801741449,2113761020,[(49,4), (61,5), (354,29), (1123,92), (3723,305), (19738,1617), (23461,1922), (113582,9305), (2749429,225242), (11111298,910273), (13860727,1135515), (80414933,6587848), (255105526,20899059), (845731511,69285025), (4483763081,367324184), (5329494592,436609209), (25801741449,2113761020), (624571289368,51166873689)],[(2,1), (598,49), (3127820518,256241041), (263346909082,21574219409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v0 : AllGood 149 25801741449 2113761020 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v1 : AllGood 149 25801741449 2113761020 (598,49) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v2 : AllGood 149 25801741449 2113761020 (3127820518,256241041) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v3 : AllGood 149 25801741449 2113761020 (263346909082,21574219409) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done149 : IsSquare 149 ∨ NoPoint 149 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack149 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (598,49), (3127820518,256241041), (263346909082,21574219409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed149v0
  · exact seed149v1
  · exact seed149v2
  · exact seed149v3)


private def pack150 : Packet := ⟨49,4,[(49,4), (1188,97)],[(2,1), (502,41)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed150v0 : AllGood 150 49 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed150v1 : AllGood 150 49 4 (502,41) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done150 : IsSquare 150 ∨ NoPoint 150 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack150 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (502,41)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed150v0
  · exact seed150v1)


private def pack151 : Packet := ⟨1728148040,140634693,[(37,3), (86,7), (639,52), (725,59), (2814,229), (11981,975), (14795,1204), (26776,2179), (41571,3383), (484057,39392), (525628,42775), (1009685,82167), (1535313,124942), (7150937,581935), (22988124,1870747), (30139061,2452682), (233961551,19039521), (498062163,40531724), (1728148040,140634693), (41973615123,3415764356)],[(2,1), (602,49), (50738,4129), (2503427,203726), (210973427,17168774), (17779542563,1446878654)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v0 : AllGood 151 1728148040 140634693 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v1 : AllGood 151 1728148040 140634693 (602,49) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v2 : AllGood 151 1728148040 140634693 (50738,4129) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v3 : AllGood 151 1728148040 140634693 (2503427,203726) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v4 : AllGood 151 1728148040 140634693 (210973427,17168774) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v5 : AllGood 151 1728148040 140634693 (17779542563,1446878654) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done151 : IsSquare 151 ∨ NoPoint 151 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack151 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (602,49), (50738,4129), (2503427,203726), (210973427,17168774), (17779542563,1446878654)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed151v0
  · exact seed151v1
  · exact seed151v2
  · exact seed151v3
  · exact seed151v4
  · exact seed151v5)


private def pack152 : Packet := ⟨37,3,[(37,3), (900,73)],[(2,1), (382,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed152v0 : AllGood 152 37 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed152v1 : AllGood 152 37 3 (382,31) := by
  apply block_cover (width:=48) (blocks:=29) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done152 : IsSquare 152 ∨ NoPoint 152 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack152 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (382,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed152v0
  · exact seed152v1)


private def pack153 : Packet := ⟨2177,176,[(25,2), (37,3), (99,8), (235,19), (569,46), (804,65), (2177,176), (53052,4289)],[(2,1), (22574,1825)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed153v0 : AllGood 153 2177 176 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed153v1 : AllGood 153 2177 176 (22574,1825) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done153 : IsSquare 153 ∨ NoPoint 153 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack153 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22574,1825)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed153v0
  · exact seed153v1)


private def pack154 : Packet := ⟨21295,1716,[(25,2), (62,5), (211,17), (273,22), (757,61), (1030,83), (3847,310), (8724,703), (21295,1716), (519804,41887)],[(2,1), (86,7), (310,25), (5150,415), (18478,1489), (221674,17863)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v0 : AllGood 154 21295 1716 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v1 : AllGood 154 21295 1716 (86,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v2 : AllGood 154 21295 1716 (310,25) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v3 : AllGood 154 21295 1716 (5150,415) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v4 : AllGood 154 21295 1716 (18478,1489) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v5 : AllGood 154 21295 1716 (221674,17863) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done154 : IsSquare 154 ∨ NoPoint 154 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack154 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (86,7), (310,25), (5150,415), (18478,1489), (221674,17863)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed154v0
  · exact seed154v1
  · exact seed154v2
  · exact seed154v3
  · exact seed154v4
  · exact seed154v5)


private def pack155 : Packet := ⟨249,20,[(25,2), (112,9), (249,20), (6088,489)],[(2,1), (2602,209)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed155v0 : AllGood 155 249 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed155v1 : AllGood 155 249 20 (2602,209) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done155 : IsSquare 155 ∨ NoPoint 155 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack155 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2602,209)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed155v0
  · exact seed155v1)


private def pack156 : Packet := ⟨25,2,[(25,2), (612,49)],[(2,1), (262,21)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed156v0 : AllGood 156 25 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed156v1 : AllGood 156 25 2 (262,21) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done156 : IsSquare 156 ∨ NoPoint 156 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack156 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (262,21)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed156v0
  · exact seed156v1)


private def pack157 : Packet := ⟨46698728731849,3726964292220,[(13,1), (25,2), (188,15), (213,17), (1253,100), (2719,217), (3972,317), (6691,534), (10663,851), (17354,1385), (45371,3621), (244209,19490), (289580,23111), (2271269,181267), (2560849,204378), (4832118,385645), (118531681,9459858), (123363799,9845503), (241895480,19305361), (1816632159,144983030), (2058527639,164288391), (12109270354,966424985), (26277068347,2097138361), (38386338701,3063563346), (64663407048,5160701707), (103049745749,8224265053), (167713152797,13384966760), (438476051343,34994198573), (2360093409512,188355959625), (2798569460855,223350158198), (21950079635497,1751807067011), (24748649096352,1975157225209), (46698728731849,3726964292220), (1145518138660728,91422300238489)],[(2,1), (4398,351), (3673798,293201), (972414038,77607089), (812288695638,64827695439), (491735936414842,39244800147409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v0 : AllGood 157 46698728731849 3726964292220 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v1 : AllGood 157 46698728731849 3726964292220 (4398,351) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v2 : AllGood 157 46698728731849 3726964292220 (3673798,293201) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v3 : AllGood 157 46698728731849 3726964292220 (972414038,77607089) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v4 : AllGood 157 46698728731849 3726964292220 (812288695638,64827695439) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v5 : AllGood 157 46698728731849 3726964292220 (491735936414842,39244800147409) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done157 : IsSquare 157 ∨ NoPoint 157 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack157 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4398,351), (3673798,293201), (972414038,77607089), (812288695638,64827695439), (491735936414842,39244800147409)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed157v0
  · exact seed157v1
  · exact seed157v2
  · exact seed157v3
  · exact seed157v4
  · exact seed157v5)


private theorem checked146 (k : ℕ) (lo : 146≤k) (hi : k<158) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done146
  · exact done147
  · exact done148
  · exact done149
  · exact done150
  · exact done151
  · exact done152
  · exact done153
  · exact done154
  · exact done155
  · exact done156
  · exact done157

private def pack158 : Packet := ⟨7743,616,[(13,1), (25,2), (88,7), (1081,86), (3331,265), (4412,351), (7743,616), (190244,15135)],[(2,1), (314,25), (1898,151), (81842,6511)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v0 : AllGood 158 7743 616 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v1 : AllGood 158 7743 616 (314,25) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v2 : AllGood 158 7743 616 (1898,151) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v3 : AllGood 158 7743 616 (81842,6511) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done158 : IsSquare 158 ∨ NoPoint 158 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack158 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (314,25), (1898,151), (81842,6511)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed158v0
  · exact seed158v1
  · exact seed158v2
  · exact seed158v3)


private def pack159 : Packet := ⟨1324,105,[(13,1), (25,2), (38,3), (63,5), (227,18), (290,23), (517,41), (807,64), (1324,105), (32583,2584)],[(2,1), (214,17), (479,38), (14047,1114)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v0 : AllGood 159 1324 105 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v1 : AllGood 159 1324 105 (214,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v2 : AllGood 159 1324 105 (479,38) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v3 : AllGood 159 1324 105 (14047,1114) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done159 : IsSquare 159 ∨ NoPoint 159 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack159 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (214,17), (479,38), (14047,1114)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed159v0
  · exact seed159v1
  · exact seed159v2
  · exact seed159v3)


private def pack160 : Packet := ⟨721,57,[(13,1), (25,2), (38,3), (215,17), (253,20), (468,37), (721,57), (17772,1405)],[(2,1), (22,2), (62,5), (202,16), (278,22), (898,71), (2378,188), (7678,607)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v0 : AllGood 160 721 57 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v1 : AllGood 160 721 57 (22,2) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v2 : AllGood 160 721 57 (62,5) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v3 : AllGood 160 721 57 (202,16) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v4 : AllGood 160 721 57 (278,22) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v5 : AllGood 160 721 57 (898,71) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v6 : AllGood 160 721 57 (2378,188) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v7 : AllGood 160 721 57 (7678,607) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done160 : IsSquare 160 ∨ NoPoint 160 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack160 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (22,2), (62,5), (202,16), (278,22), (898,71), (2378,188), (7678,607)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed160v0
  · exact seed160v1
  · exact seed160v2
  · exact seed160v3
  · exact seed160v4
  · exact seed160v5
  · exact seed160v6
  · exact seed160v7)


private def pack161 : Packet := ⟨11775,928,[(13,1), (38,3), (165,13), (203,16), (571,45), (774,61), (3667,289), (8108,639), (11775,928), (290708,22911)],[(2,1), (125858,9919)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v0 : AllGood 161 11775 928 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v1 : AllGood 161 11775 928 (125858,9919) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done161 : IsSquare 161 ∨ NoPoint 161 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack161 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (125858,9919)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed161v0
  · exact seed161v1)


private def pack162 : Packet := ⟨19601,1540,[(13,1), (38,3), (51,4), (140,11), (1731,136), (3602,283), (5333,419), (14268,1121), (19601,1540), (484692,38081)],[(2,1), (210278,16521)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v0 : AllGood 162 19601 1540 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v1 : AllGood 162 19601 1540 (210278,16521) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done162 : IsSquare 162 ∨ NoPoint 162 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack162 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (210278,16521)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed162v0
  · exact seed162v1)


private def pack163 : Packet := ⟨64080026,5019135,[(13,1), (51,4), (166,13), (383,30), (549,43), (932,73), (7073,554), (8005,627), (95128,7451), (103133,8078), (817059,63997), (920192,72075), (1737251,136072), (4394694,344219), (14921333,1168729), (49158693,3850406), (64080026,5019135), (1587079317,124309646)],[(2,1), (817,64), (6235078,488369), (689958953,54041756)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v0 : AllGood 163 64080026 5019135 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v1 : AllGood 163 64080026 5019135 (817,64) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v2 : AllGood 163 64080026 5019135 (6235078,488369) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v3 : AllGood 163 64080026 5019135 (689958953,54041756) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done163 : IsSquare 163 ∨ NoPoint 163 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack163 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (817,64), (6235078,488369), (689958953,54041756)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed163v0
  · exact seed163v1
  · exact seed163v2
  · exact seed163v3)


private def pack164 : Packet := ⟨2049,160,[(13,1), (64,5), (397,31), (1652,129), (2049,160), (50828,3969)],[(2,1), (166,13), (986,77), (22142,1729)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v0 : AllGood 164 2049 160 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v1 : AllGood 164 2049 160 (166,13) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v2 : AllGood 164 2049 160 (986,77) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v3 : AllGood 164 2049 160 (22142,1729) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done164 : IsSquare 164 ∨ NoPoint 164 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack164 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (166,13), (986,77), (22142,1729)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed164v0
  · exact seed164v1
  · exact seed164v2
  · exact seed164v3)


private def pack165 : Packet := ⟨1079,84,[(13,1), (77,6), (167,13), (912,71), (1079,84), (26808,2087)],[(2,1), (218,17), (398,31), (11702,911)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v0 : AllGood 165 1079 84 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v1 : AllGood 165 1079 84 (218,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v2 : AllGood 165 1079 84 (398,31) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v3 : AllGood 165 1079 84 (11702,911) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done165 : IsSquare 165 ∨ NoPoint 165 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack165 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (218,17), (398,31), (11702,911)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed165v0
  · exact seed165v1
  · exact seed165v2
  · exact seed165v3)


private def pack166 : Packet := ⟨1700902565,132015642,[(13,1), (103,8), (116,9), (219,17), (335,26), (889,69), (3891,302), (4780,371), (18231,1415), (41242,3201), (513135,39827), (1067512,82855), (3715671,288392), (4783183,371247), (22848403,1773380), (50479989,3918007), (73328392,5691387), (123808381,9609394), (197136773,15300781), (1503765792,116714861), (1700902565,132015642), (42325427352,3285090269)],[(2,1), (1662,129), (371178,28809), (82894758,6433881), (18512791442,1436871281)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v0 : AllGood 166 1700902565 132015642 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v1 : AllGood 166 1700902565 132015642 (1662,129) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v2 : AllGood 166 1700902565 132015642 (371178,28809) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v3 : AllGood 166 1700902565 132015642 (82894758,6433881) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v4 : AllGood 166 1700902565 132015642 (18512791442,1436871281) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done166 : IsSquare 166 ∨ NoPoint 166 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack166 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1662,129), (371178,28809), (82894758,6433881), (18512791442,1436871281)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact seed166v0
  · exact seed166v1
  · exact seed166v2
  · exact seed166v3
  · exact seed166v4)


private def pack167 : Packet := ⟨168,13,[(13,1), (155,12), (168,13), (4187,324)],[(2,1), (1835,142)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v0 : AllGood 167 168 13 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v1 : AllGood 167 168 13 (1835,142) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done167 : IsSquare 167 ∨ NoPoint 167 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack167 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1835,142)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed167v0
  · exact seed167v1)


private def pack168 : Packet := ⟨13,1,[(13,1), (324,25)],[(2,1), (142,11)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v0 : AllGood 168 13 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v1 : AllGood 168 13 1 (142,11) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done168 : IsSquare 168 ∨ NoPoint 168 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack168 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,11)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed168v0
  · exact seed168v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done169 : IsSquare 169 ∨ NoPoint 169 := Or.inl ⟨13,by decide⟩


private theorem checked158 (k : ℕ) (lo : 158≤k) (hi : k<170) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done158
  · exact done159
  · exact done160
  · exact done161
  · exact done162
  · exact done163
  · exact done164
  · exact done165
  · exact done166
  · exact done167
  · exact done168
  · exact done169

private def pack170 : Packet := ⟨339,26,[(339,26), (8827,677)],[(2,1), (3742,287)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v0 : AllGood 170 339 26 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v1 : AllGood 170 339 26 (3742,287) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done170 : IsSquare 170 ∨ NoPoint 170 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack170 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3742,287)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed170v0
  · exact seed170v1)


private def pack171 : Packet := ⟨170,13,[(170,13), (4433,339)],[(2,1), (1883,144)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed171v0 : AllGood 171 170 13 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed171v1 : AllGood 171 170 13 (1883,144) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done171 : IsSquare 171 ∨ NoPoint 171 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack171 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1883,144)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed171v0
  · exact seed171v1)


private def pack172 : Packet := ⟨24248647,1848942,[(105,8), (118,9), (341,26), (800,61), (1141,87), (1941,148), (6964,531), (43725,3334), (138139,10533), (181864,13867), (320003,24400), (821870,62667), (1963743,149734), (2785613,212401), (24248647,1848942), (633250435,48284893)],[(2,1), (170,13), (1718,131), (38702,2951), (52630,4013), (1185598,90401), (11964322,912271), (269520730,20550763)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v0 : AllGood 172 24248647 1848942 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v1 : AllGood 172 24248647 1848942 (170,13) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v2 : AllGood 172 24248647 1848942 (1718,131) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v3 : AllGood 172 24248647 1848942 (38702,2951) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v4 : AllGood 172 24248647 1848942 (52630,4013) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v5 : AllGood 172 24248647 1848942 (1185598,90401) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v6 : AllGood 172 24248647 1848942 (11964322,912271) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v7 : AllGood 172 24248647 1848942 (269520730,20550763) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done172 : IsSquare 172 ∨ NoPoint 172 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack172 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (170,13), (1718,131), (38702,2951), (52630,4013), (1185598,90401), (11964322,912271), (269520730,20550763)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed172v0
  · exact seed172v1
  · exact seed172v2
  · exact seed172v3
  · exact seed172v4
  · exact seed172v5
  · exact seed172v6
  · exact seed172v7)


private def pack173 : Packet := ⟨2499849,190060,[(79,6), (92,7), (171,13), (1118,85), (29239,2223), (176552,13423), (205791,15646), (382343,29069), (2499849,190060), (65378417,4970629)],[(2,1), (14534,1105), (27880682,2119729)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v0 : AllGood 173 2499849 190060 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v1 : AllGood 173 2499849 190060 (14534,1105) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v2 : AllGood 173 2499849 190060 (27880682,2119729) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done173 : IsSquare 173 ∨ NoPoint 173 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack173 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14534,1105), (27880682,2119729)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed173v0
  · exact seed173v1
  · exact seed173v2)


private def pack174 : Packet := ⟨1451,110,[(66,5), (277,21), (1451,110), (38003,2881)],[(2,1), (118,9), (1042,79), (16238,1231)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v0 : AllGood 174 1451 110 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v1 : AllGood 174 1451 110 (118,9) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v2 : AllGood 174 1451 110 (1042,79) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v3 : AllGood 174 1451 110 (16238,1231) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done174 : IsSquare 174 ∨ NoPoint 174 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack174 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (118,9), (1042,79), (16238,1231)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed174v0
  · exact seed174v1
  · exact seed174v2
  · exact seed174v3)


private def pack175 : Packet := ⟨2024,153,[(53,4), (119,9), (172,13), (463,35), (2024,153), (53087,4013)],[(2,1), (23,2), (198,15), (873,66), (6998,529), (22727,1718)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v0 : AllGood 175 2024 153 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v1 : AllGood 175 2024 153 (23,2) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v2 : AllGood 175 2024 153 (198,15) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v3 : AllGood 175 2024 153 (873,66) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v4 : AllGood 175 2024 153 (6998,529) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v5 : AllGood 175 2024 153 (22727,1718) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done175 : IsSquare 175 ∨ NoPoint 175 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack175 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (23,2), (198,15), (873,66), (6998,529), (22727,1718)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed175v0
  · exact seed175v1
  · exact seed175v2
  · exact seed175v3
  · exact seed175v4
  · exact seed175v5)


private def pack176 : Packet := ⟨199,15,[(40,3), (53,4), (199,15), (5227,394)],[(2,1), (2242,169)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed176v0 : AllGood 176 199 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed176v1 : AllGood 176 199 15 (2242,169) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done176 : IsSquare 176 ∨ NoPoint 176 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack176 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2242,169)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed176v0
  · exact seed176v1)


private def pack177 : Packet := ⟨62423,4692,[(40,3), (133,10), (306,23), (2581,194), (5468,411), (18985,1427), (62423,4692), (1641983,123419)],[(2,1), (705638,53039)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed177v0 : AllGood 177 62423 4692 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed177v1 : AllGood 177 62423 4692 (705638,53039) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done177 : IsSquare 177 ∨ NoPoint 177 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack177 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (705638,53039)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed177v0
  · exact seed177v1)


private def pack178 : Packet := ⟨1601,120,[(27,2), (40,3), (507,38), (547,41), (1601,120), (42173,3161)],[(2,1), (18158,1361)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed178v0 : AllGood 178 1601 120 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed178v1 : AllGood 178 1601 120 (18158,1361) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done178 : IsSquare 178 ∨ NoPoint 178 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack178 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (18158,1361)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed178v0
  · exact seed178v1)


private def pack179 : Packet := ⟨4190210,313191,[(27,2), (40,3), (67,5), (107,8), (388,29), (2047,153), (26999,2018), (137042,10243), (438125,32747), (575167,42990), (1013292,75737), (1588459,118727), (4190210,313191), (110533919,8261693)],[(2,1), (535,40), (9847,736), (37234,2783), (685210,51215), (47680769,3563828)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v0 : AllGood 179 4190210 313191 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v1 : AllGood 179 4190210 313191 (535,40) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v2 : AllGood 179 4190210 313191 (9847,736) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v3 : AllGood 179 4190210 313191 (37234,2783) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v4 : AllGood 179 4190210 313191 (685210,51215) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v5 : AllGood 179 4190210 313191 (47680769,3563828) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done179 : IsSquare 179 ∨ NoPoint 179 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack179 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (535,40), (9847,736), (37234,2783), (685210,51215), (47680769,3563828)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed179v0
  · exact seed179v1
  · exact seed179v2
  · exact seed179v3
  · exact seed179v4
  · exact seed179v5)


private def pack180 : Packet := ⟨161,12,[(27,2), (67,5), (161,12), (4253,317)],[(2,1), (38,3), (52,4), (268,20), (362,27), (1838,137)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v0 : AllGood 180 161 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v1 : AllGood 180 161 12 (38,3) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v2 : AllGood 180 161 12 (52,4) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v3 : AllGood 180 161 12 (268,20) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v4 : AllGood 180 161 12 (362,27) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v5 : AllGood 180 161 12 (1838,137) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done180 : IsSquare 180 ∨ NoPoint 180 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack180 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,3), (52,4), (268,20), (362,27), (1838,137)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed180v0
  · exact seed180v1
  · exact seed180v2
  · exact seed180v3
  · exact seed180v4
  · exact seed180v5)


private def pack181 : Packet := ⟨2469645423824185801,183567298683461940,[(27,2), (121,9), (148,11), (1305,97), (7978,593), (9283,690), (17261,1283), (26544,1973), (43805,3256), (114154,8485), (272113,20226), (386267,28711), (658380,48937), (1044647,77648), (1703027,126585), (11262809,837158), (91805499,6823849), (103068308,7661007), (504078731,37467877), (1111225770,82596761), (29395948751,2184983663), (59903123272,4452564087), (269008441839,19995240011), (328911565111,24447804098), (2900300962727,215577672795), (17730717341473,1317913840868), (20631018304200,1533491513663), (38361735645673,2851405354531), (58992753949873,4384896868194), (97354489595546,7236302222725), (253701733140965,18857501313644), (604757955877476,44951304850013), (858459689018441,63808806163657), (1463217644895917,108760111013670), (2321677333914358,172568917177327), (3784894978810275,281329028190997), (25031047206776008,1860543086323309), (204033272633018339,15165673718777469), (229064319839794347,17026216805100778), (1120290551992195727,83270540939180581), (2469645423824185801,183567298683461940), (65331071571421026553,4856020306709191021)],[(2,1), (167242,12431), (1306870401350498,97138911922751), (28286390214058239538,2102510826457261921)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v0 : AllGood 181 2469645423824185801 183567298683461940 (2,1) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v1 : AllGood 181 2469645423824185801 183567298683461940 (167242,12431) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v2 : AllGood 181 2469645423824185801 183567298683461940 (1306870401350498,97138911922751) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v3 : AllGood 181 2469645423824185801 183567298683461940 (28286390214058239538,2102510826457261921) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done181 : IsSquare 181 ∨ NoPoint 181 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack181 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (167242,12431), (1306870401350498,97138911922751), (28286390214058239538,2102510826457261921)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed181v0
  · exact seed181v1
  · exact seed181v2
  · exact seed181v3)


private theorem checked170 (k : ℕ) (lo : 170≤k) (hi : k<182) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done170
  · exact done171
  · exact done172
  · exact done173
  · exact done174
  · exact done175
  · exact done176
  · exact done177
  · exact done178
  · exact done179
  · exact done180
  · exact done181

private def pack182 : Packet := ⟨27,2,[(27,2), (715,53)],[(2,1), (310,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v0 : AllGood 182 27 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v1 : AllGood 182 27 2 (310,23) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done182 : IsSquare 182 ∨ NoPoint 182 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack182 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (310,23)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed182v0
  · exact seed182v1)


private def pack183 : Packet := ⟨487,36,[(14,1), (27,2), (230,17), (257,19), (487,36), (12919,955)],[(2,1), (5614,415)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v0 : AllGood 183 487 36 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v1 : AllGood 183 487 36 (5614,415) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done183 : IsSquare 183 ∨ NoPoint 183 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack183 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5614,415)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed183v0
  · exact seed183v1)


private def pack184 : Packet := ⟨24335,1794,[(14,1), (27,2), (95,7), (217,16), (312,23), (841,62), (1153,85), (3147,232), (10594,781), (13741,1013), (24335,1794), (646451,47657)],[(2,1), (94,7), (366,27), (5982,441), (23182,1709), (281426,20747)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v0 : AllGood 184 24335 1794 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v1 : AllGood 184 24335 1794 (94,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v2 : AllGood 184 24335 1794 (366,27) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v3 : AllGood 184 24335 1794 (5982,441) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v4 : AllGood 184 24335 1794 (23182,1709) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v5 : AllGood 184 24335 1794 (281426,20747) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done184 : IsSquare 184 ∨ NoPoint 184 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack184 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (94,7), (366,27), (5982,441), (23182,1709), (281426,20747)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed184v0
  · exact seed184v1
  · exact seed184v2
  · exact seed184v3
  · exact seed184v4
  · exact seed184v5)


private def pack185 : Packet := ⟨9249,680,[(14,1), (27,2), (41,3), (68,5), (1809,133), (1877,138), (3686,271), (5563,409), (9249,680), (246037,18089)],[(2,1), (107302,7889)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v0 : AllGood 185 9249 680 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v1 : AllGood 185 9249 680 (107302,7889) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done185 : IsSquare 185 ∨ NoPoint 185 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack185 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (107302,7889)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed185v0
  · exact seed185v1)


private def pack186 : Packet := ⟨7501,550,[(14,1), (27,2), (41,3), (150,11), (641,47), (2073,152), (2714,199), (4787,351), (7501,550), (199813,14651)],[(2,1), (122,9), (5578,409), (87298,6401)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v0 : AllGood 186 7501 550 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v1 : AllGood 186 7501 550 (122,9) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v2 : AllGood 186 7501 550 (5578,409) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v3 : AllGood 186 7501 550 (87298,6401) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done186 : IsSquare 186 ∨ NoPoint 186 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack186 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (122,9), (5578,409), (87298,6401)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed186v0
  · exact seed186v1
  · exact seed186v2
  · exact seed186v3)


private def pack187 : Packet := ⟨1682,123,[(14,1), (41,3), (547,40), (1135,83), (1682,123), (44867,3281)],[(2,1), (53,4), (2858,209), (19637,1436)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v0 : AllGood 187 1682 123 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v1 : AllGood 187 1682 123 (53,4) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v2 : AllGood 187 1682 123 (2858,209) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v3 : AllGood 187 1682 123 (19637,1436) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done187 : IsSquare 187 ∨ NoPoint 187 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack187 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (53,4), (2858,209), (19637,1436)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed187v0
  · exact seed187v1
  · exact seed187v2
  · exact seed187v3)


private def pack188 : Packet := ⟨4607,336,[(14,1), (41,3), (96,7), (617,45), (1330,97), (3277,239), (4607,336), (123059,8975)],[(2,1), (562,41), (754,55), (53954,3935)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v0 : AllGood 188 4607 336 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v1 : AllGood 188 4607 336 (562,41) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v2 : AllGood 188 4607 336 (754,55) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v3 : AllGood 188 4607 336 (53954,3935) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done188 : IsSquare 188 ∨ NoPoint 188 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack188 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (562,41), (754,55), (53954,3935)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed188v0
  · exact seed188v1
  · exact seed188v2
  · exact seed188v3)


private def pack189 : Packet := ⟨55,4,[(14,1), (41,3), (55,4), (1471,107)],[(2,1), (646,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed189v0 : AllGood 189 55 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed189v1 : AllGood 189 55 4 (646,47) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done189 : IsSquare 189 ∨ NoPoint 189 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack189 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (646,47)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed189v0
  · exact seed189v1)


private def pack190 : Packet := ⟨52021,3774,[(14,1), (55,4), (69,5), (124,9), (193,14), (510,37), (1213,88), (2936,213), (4149,301), (7085,514), (11234,815), (40787,2959), (52021,3774), (1393333,101083)],[(2,1), (758,55), (6382,463), (613018,44473)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v0 : AllGood 190 52021 3774 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v1 : AllGood 190 52021 3774 (758,55) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v2 : AllGood 190 52021 3774 (6382,463) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v3 : AllGood 190 52021 3774 (613018,44473) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done190 : IsSquare 190 ∨ NoPoint 190 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack190 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (758,55), (6382,463), (613018,44473)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed190v0
  · exact seed190v1
  · exact seed190v2
  · exact seed190v3)


private def pack191 : Packet := ⟨8994000,650783,[(14,1), (69,5), (83,6), (152,11), (539,39), (1230,89), (2999,217), (40217,2910), (83433,6037), (207083,14984), (704682,50989), (911765,65973), (1616447,116962), (7377553,533821), (8994000,650783), (241221553,17454179)],[(2,1), (193,14), (4351742,314881), (106311553,7692434)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v0 : AllGood 191 8994000 650783 (2,1) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v1 : AllGood 191 8994000 650783 (193,14) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v2 : AllGood 191 8994000 650783 (4351742,314881) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v3 : AllGood 191 8994000 650783 (106311553,7692434) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done191 : IsSquare 191 ∨ NoPoint 191 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack191 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (193,14), (4351742,314881), (106311553,7692434)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed191v0
  · exact seed191v1
  · exact seed191v2
  · exact seed191v3)


private def pack192 : Packet := ⟨97,7,[(14,1), (83,6), (97,7), (2605,188)],[(2,1), (82,6), (110,8), (1150,83)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v0 : AllGood 192 97 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v1 : AllGood 192 97 7 (82,6) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v2 : AllGood 192 97 7 (110,8) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v3 : AllGood 192 97 7 (1150,83) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done192 : IsSquare 192 ∨ NoPoint 192 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack192 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (82,6), (110,8), (1150,83)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed192v0
  · exact seed192v1
  · exact seed192v2
  · exact seed192v3)


private def pack193 : Packet := ⟨6224323426849,448036604040,[(14,1), (125,9), (389,28), (903,65), (1292,93), (4779,344), (15629,1125), (20408,1469), (56445,4063), (189743,13658), (1574389,113327), (1764132,126985), (47441821,3414937), (49205953,3541922), (441089445,31750313), (1372474288,98792861), (3186038021,229336035), (4558512309,328128896), (16861574948,1213722723), (55143237153,3969297065), (72004812101,5183019788), (199152861355,14335336641), (669463396166,48189029711), (5554860030683,399847574329), (6224323426849,448036604040), (167387269128757,12048799279369)],[(2,1), (1542,111), (399894,28785), (5671882,408271), (103704302,7464799), (1470886194,105876705), (381444147762,27456950559), (74022417726022,5328250218769)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v0 : AllGood 193 6224323426849 448036604040 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v1 : AllGood 193 6224323426849 448036604040 (1542,111) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v2 : AllGood 193 6224323426849 448036604040 (399894,28785) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v3 : AllGood 193 6224323426849 448036604040 (5671882,408271) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v4 : AllGood 193 6224323426849 448036604040 (103704302,7464799) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v5 : AllGood 193 6224323426849 448036604040 (1470886194,105876705) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v6 : AllGood 193 6224323426849 448036604040 (381444147762,27456950559) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v7 : AllGood 193 6224323426849 448036604040 (74022417726022,5328250218769) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done193 : IsSquare 193 ∨ NoPoint 193 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack193 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1542,111), (399894,28785), (5671882,408271), (103704302,7464799), (1470886194,105876705), (381444147762,27456950559), (74022417726022,5328250218769)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed193v0
  · exact seed193v1
  · exact seed193v2
  · exact seed193v3
  · exact seed193v4
  · exact seed193v5
  · exact seed193v6
  · exact seed193v7)


private theorem checked182 (k : ℕ) (lo : 182≤k) (hi : k<194) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done182
  · exact done183
  · exact done184
  · exact done185
  · exact done186
  · exact done187
  · exact done188
  · exact done189
  · exact done190
  · exact done191
  · exact done192
  · exact done193

private def pack194 : Packet := ⟨195,14,[(14,1), (181,13), (195,14), (5251,377)],[(2,1), (2326,167)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed194v0 : AllGood 194 195 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed194v1 : AllGood 194 195 14 (2326,167) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done194 : IsSquare 194 ∨ NoPoint 194 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack194 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2326,167)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed194v0
  · exact seed194v1)


private def pack195 : Packet := ⟨14,1,[(14,1), (377,27)],[(2,1), (167,12)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed195v0 : AllGood 195 14 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed195v1 : AllGood 195 14 1 (167,12) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done195 : IsSquare 195 ∨ NoPoint 195 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack195 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (167,12)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed195v0
  · exact seed195v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done196 : IsSquare 196 ∨ NoPoint 196 := Or.inl ⟨14,by decide⟩


private def pack197 : Packet := ⟨393,28,[(393,28), (11018,785)],[(2,1), (4730,337)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v0 : AllGood 197 393 28 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v1 : AllGood 197 393 28 (4730,337) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done197 : IsSquare 197 ∨ NoPoint 197 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack197 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (4730,337)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed197v0
  · exact seed197v1)


private def pack198 : Packet := ⟨197,14,[(197,14), (5530,393)],[(2,1), (2378,169)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed198v0 : AllGood 198 197 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed198v1 : AllGood 198 197 14 (2378,169) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done198 : IsSquare 198 ∨ NoPoint 198 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack198 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2378,169)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed198v0
  · exact seed198v1)


private def pack199 : Packet := ⟨16266196520,1153080099,[(127,9), (268,19), (395,28), (1058,75), (2511,178), (13613,965), (56963,4038), (70576,5003), (127539,9041), (1728583,122536), (1856122,131577), (3584705,254113), (16194942,1148029), (84559415,5994258), (185313772,13136545), (455186959,32267348), (640500731,45403893), (1736188421,123075134), (16266196520,1153080099), (457189690981,32409317906)],[(2,1), (197,14), (1594,113), (51941,3682), (30533762,2164481), (994933333,70528954), (8040441374,569971777), (196930546661,13960036322)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v0 : AllGood 199 16266196520 1153080099 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v1 : AllGood 199 16266196520 1153080099 (197,14) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v2 : AllGood 199 16266196520 1153080099 (1594,113) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v3 : AllGood 199 16266196520 1153080099 (51941,3682) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v4 : AllGood 199 16266196520 1153080099 (30533762,2164481) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v5 : AllGood 199 16266196520 1153080099 (994933333,70528954) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v6 : AllGood 199 16266196520 1153080099 (8040441374,569971777) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v7 : AllGood 199 16266196520 1153080099 (196930546661,13960036322) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done199 : IsSquare 199 ∨ NoPoint 199 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack199 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (197,14), (1594,113), (51941,3682), (30533762,2164481), (994933333,70528954), (8040441374,569971777), (196930546661,13960036322)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed199v0
  · exact seed199v1
  · exact seed199v2
  · exact seed199v3
  · exact seed199v4
  · exact seed199v5
  · exact seed199v6
  · exact seed199v7)


private def pack200 : Packet := ⟨99,7,[(99,7), (2786,197)],[(2,1), (98,7), (1202,85)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v0 : AllGood 200 99 7 (2,1) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v1 : AllGood 200 99 7 (98,7) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v2 : AllGood 200 99 7 (1202,85) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done200 : IsSquare 200 ∨ NoPoint 200 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack200 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (98,7), (1202,85)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed200v0
  · exact seed200v1
  · exact seed200v2)


private def pack201 : Packet := ⟨515095,36332,[(71,5), (85,6), (156,11), (241,17), (638,45), (879,62), (7670,541), (8549,603), (24768,1747), (33317,2350), (58085,4097), (91402,6447), (515095,36332), (14514062,1023743)],[(2,1), (6272542,442431)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed201v0 : AllGood 201 515095 36332 (2,1) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed201v1 : AllGood 201 515095 36332 (6272542,442431) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done201 : IsSquare 201 ∨ NoPoint 201 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack201 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6272542,442431)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed201v0
  · exact seed201v1)


private def pack202 : Packet := ⟨19731763,1388322,[(57,4), (71,5), (199,14), (469,33), (668,47), (3141,221), (88616,6235), (357605,25161), (446221,31396), (1250047,87953), (2946315,207302), (4196362,295255), (19731763,1388322), (556685726,39168271)],[(2,1), (810,57), (18178,1279), (107462,7561), (2411478,169671), (240977518,16955119)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v0 : AllGood 202 19731763 1388322 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v1 : AllGood 202 19731763 1388322 (810,57) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v2 : AllGood 202 19731763 1388322 (18178,1279) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v3 : AllGood 202 19731763 1388322 (107462,7561) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v4 : AllGood 202 19731763 1388322 (2411478,169671) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v5 : AllGood 202 19731763 1388322 (240977518,16955119) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done202 : IsSquare 202 ∨ NoPoint 202 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack202 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (810,57), (18178,1279), (107462,7561), (2411478,169671), (240977518,16955119)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed202v0
  · exact seed202v1
  · exact seed202v2
  · exact seed202v3
  · exact seed202v4
  · exact seed202v5)


private def pack203 : Packet := ⟨57,4,[(57,4), (1610,113)],[(2,1), (698,49)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed203v0 : AllGood 203 57 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed203v1 : AllGood 203 57 4 (698,49) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done203 : IsSquare 203 ∨ NoPoint 203 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack203 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (698,49)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed203v0
  · exact seed203v1)


private def pack204 : Packet := ⟨4999,350,[(43,3), (57,4), (100,7), (657,46), (757,53), (1414,99), (4999,350), (141386,9899)],[(2,1), (70,5), (614,43), (814,57), (7070,495), (61402,4299)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v0 : AllGood 204 4999 350 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v1 : AllGood 204 4999 350 (70,5) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v2 : AllGood 204 4999 350 (614,43) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v3 : AllGood 204 4999 350 (814,57) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v4 : AllGood 204 4999 350 (7070,495) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v5 : AllGood 204 4999 350 (61402,4299) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done204 : IsSquare 204 ∨ NoPoint 204 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack204 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,5), (614,43), (814,57), (7070,495), (61402,4299)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed204v0
  · exact seed204v1
  · exact seed204v2
  · exact seed204v3
  · exact seed204v4
  · exact seed204v5)


private def pack205 : Packet := ⟨39689,2772,[(43,3), (272,19), (315,22), (1532,107), (1847,129), (12614,881), (39689,2772), (1123906,78497)],[(2,1), (488882,34145)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed205v0 : AllGood 205 39689 2772 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed205v1 : AllGood 205 39689 2772 (488882,34145) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done205 : IsSquare 205 ∨ NoPoint 205 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack205 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (488882,34145)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed205v0
  · exact seed205v1)


private theorem checked194 (k : ℕ) (lo : 194≤k) (hi : k<206) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done194
  · exact done195
  · exact done196
  · exact done197
  · exact done198
  · exact done199
  · exact done200
  · exact done201
  · exact done202
  · exact done203
  · exact done204
  · exact done205

private def pack206 : Packet := ⟨59535,4148,[(29,2), (43,3), (244,17), (3459,241), (17539,1222), (20998,1463), (59535,4148), (1687978,117607)],[(2,1), (735418,51239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v0 : AllGood 206 59535 4148 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v1 : AllGood 206 59535 4148 (735418,51239) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done206 : IsSquare 206 ∨ NoPoint 206 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack206 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (735418,51239)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed206v0
  · exact seed206v1)


private def pack207 : Packet := ⟨1151,80,[(29,2), (43,3), (72,5), (187,13), (259,18), (446,31), (1151,80), (32674,2271)],[(2,1), (25,2), (4345,302), (14258,991)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v0 : AllGood 207 1151 80 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v1 : AllGood 207 1151 80 (25,2) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v2 : AllGood 207 1151 80 (4345,302) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v3 : AllGood 207 1151 80 (14258,991) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done207 : IsSquare 207 ∨ NoPoint 207 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack207 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (25,2), (4345,302), (14258,991)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed207v0
  · exact seed207v1
  · exact seed207v2
  · exact seed207v3)


private def pack208 : Packet := ⟨649,45,[(29,2), (72,5), (101,7), (274,19), (649,45), (18446,1279)],[(2,1), (158,11), (418,29), (8062,559)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v0 : AllGood 208 649 45 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v1 : AllGood 208 649 45 (158,11) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v2 : AllGood 208 649 45 (418,29) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v3 : AllGood 208 649 45 (8062,559) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done208 : IsSquare 208 ∨ NoPoint 208 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack208 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (158,11), (418,29), (8062,559)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed208v0
  · exact seed208v1
  · exact seed208v2
  · exact seed208v3)


private def pack209 : Packet := ⟨46551,3220,[(29,2), (159,11), (506,35), (1171,81), (4019,278), (21266,1471), (46551,3220), (1324694,91631)],[(2,1), (1142,79), (4178,289), (579878,40111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v0 : AllGood 209 46551 3220 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v1 : AllGood 209 46551 3220 (1142,79) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v2 : AllGood 209 46551 3220 (4178,289) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v3 : AllGood 209 46551 3220 (579878,40111) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done209 : IsSquare 209 ∨ NoPoint 209 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack209 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1142,79), (4178,289), (579878,40111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed209v0
  · exact seed209v1
  · exact seed209v2
  · exact seed209v3)


private def pack210 : Packet := ⟨29,2,[(29,2), (826,57)],[(2,1), (362,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v0 : AllGood 210 29 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v1 : AllGood 210 29 2 (362,25) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done210 : IsSquare 210 ∨ NoPoint 210 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack210 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (362,25)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed210v0
  · exact seed210v1)


private def pack211 : Packet := ⟨278354373650,19162705353,[(15,1), (29,2), (276,19), (1409,97), (1685,116), (4779,329), (11243,774), (16022,1103), (27265,1877), (125082,8611), (402511,27710), (527593,36321), (7261220,499883), (7788813,536204), (30627659,2108495), (130299449,8970184), (160927108,11078679), (291226557,20048863), (743380222,51176405), (1777987001,122401673), (2521367223,173578078), (14384823116,990292063), (131984775267,9086206645), (146369598383,10076498708), (278354373650,19162705353), (7940292060583,546632248592)],[(2,1), (9282,639), (2763047,190216), (10426778,717809), (3103820337,213675804), (3486622082183,240028962944)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v0 : AllGood 211 278354373650 19162705353 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v1 : AllGood 211 278354373650 19162705353 (9282,639) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v2 : AllGood 211 278354373650 19162705353 (2763047,190216) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v3 : AllGood 211 278354373650 19162705353 (10426778,717809) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v4 : AllGood 211 278354373650 19162705353 (3103820337,213675804) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v5 : AllGood 211 278354373650 19162705353 (3486622082183,240028962944) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done211 : IsSquare 211 ∨ NoPoint 211 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack211 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (9282,639), (2763047,190216), (10426778,717809), (3103820337,213675804), (3486622082183,240028962944)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed211v0
  · exact seed211v1
  · exact seed211v2
  · exact seed211v3
  · exact seed211v4
  · exact seed211v5)


private def pack212 : Packet := ⟨66249,4550,[(15,1), (29,2), (102,7), (131,9), (233,16), (364,25), (2417,166), (2781,191), (5198,357), (7979,548), (29135,2001), (37114,2549), (66249,4550), (1892086,129949)],[(2,1), (320,22), (422,29), (16322,1121), (21520,1478), (832102,57149)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v0 : AllGood 212 66249 4550 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v1 : AllGood 212 66249 4550 (320,22) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v2 : AllGood 212 66249 4550 (422,29) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v3 : AllGood 212 66249 4550 (16322,1121) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v4 : AllGood 212 66249 4550 (21520,1478) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v5 : AllGood 212 66249 4550 (832102,57149) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done212 : IsSquare 212 ∨ NoPoint 212 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack212 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (320,22), (422,29), (16322,1121), (21520,1478), (832102,57149)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed212v0
  · exact seed212v1
  · exact seed212v2
  · exact seed212v3
  · exact seed212v4
  · exact seed212v5)


private def pack213 : Packet := ⟨194399,13320,[(15,1), (29,2), (73,5), (467,32), (540,37), (4787,328), (5327,365), (36749,2518), (78825,5401), (115574,7919), (194399,13320), (5558746,380879)],[(2,1), (2554,175), (7954,545), (2448362,167759)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v0 : AllGood 213 194399 13320 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v1 : AllGood 213 194399 13320 (2554,175) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v2 : AllGood 213 194399 13320 (7954,545) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v3 : AllGood 213 194399 13320 (2448362,167759) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done213 : IsSquare 213 ∨ NoPoint 213 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack213 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2554,175), (7954,545), (2448362,167759)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed213v0
  · exact seed213v1
  · exact seed213v2
  · exact seed213v3)


private theorem checked206 (k : ℕ) (lo : 206≤k) (hi : k<214) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done206
  · exact done207
  · exact done208
  · exact done209
  · exact done210
  · exact done211
  · exact done212
  · exact done213

theorem all_checked (k : ℕ) (lo : 25<k) (hi : k<214) : IsSquare k ∨ NoPoint k := by
  by_cases h38 : k<38
  · exact checked26 k (by omega) h38
  by_cases h50 : k<50
  · exact checked38 k (by omega) h50
  by_cases h62 : k<62
  · exact checked50 k (by omega) h62
  by_cases h74 : k<74
  · exact checked62 k (by omega) h74
  by_cases h86 : k<86
  · exact checked74 k (by omega) h86
  by_cases h98 : k<98
  · exact checked86 k (by omega) h98
  by_cases h110 : k<110
  · exact checked98 k (by omega) h110
  by_cases h122 : k<122
  · exact checked110 k (by omega) h122
  by_cases h134 : k<134
  · exact checked122 k (by omega) h134
  by_cases h146 : k<146
  · exact checked134 k (by omega) h146
  by_cases h158 : k<158
  · exact checked146 k (by omega) h158
  by_cases h170 : k<170
  · exact checked158 k (by omega) h170
  by_cases h182 : k<182
  · exact checked170 k (by omega) h182
  by_cases h194 : k<194
  · exact checked182 k (by omega) h194
  by_cases h206 : k<206
  · exact checked194 k (by omega) h206
  exact checked206 k (by omega) hi

end OrdowskiThree

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := OrdowskiThree.finish OrdowskiThree.all_checked
