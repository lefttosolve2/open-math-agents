import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Ordowski's square-count conjecture, four distinct odd prime factors and quotient
16 < k < 256, with unrestricted positive exponents. Credit: @ECqwq, with Codex.
Thomas Ordowski posed the conjecture (OEIS A000224). The local count and CRT
identities are imported from @HudZah's earlier reductions. The use of prime and
prime-power scales is related to @MrSeizy's general finiteness bound (#9720),
and the four-prime Pell normalization was previously given in #121117.
Source: https://github.com/lefttosolve2/open-math-agents/pull/9720
Source: https://github.com/lefttosolve2/open-math-agents/pull/121117

An exponent-one prime needs only one approximation scale. If c of the four
exponents are one and all those primes are at least B, then
256 B^(2c) < k (B+1)^(2c). This bounds both the size of a simple prime and
the number of scales. Integer separation bounds each successive scale by a
constant times the square of the preceding product. A checked table gives an
effective bit bound for each k. A Pell unit, seed descent, and determinant
bounds certify complete orbit coverage. Prime-power counts and the remaining
large-prime ratios eliminate the points at four successive prime cutoffs.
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
end OrdowskiThree

namespace OrdowskiFamily
open OrdowskiScales

/-- A simple prime needs only one scale because its local count is (p+1)/2. -/
inductive Atom where
  | single (p : ℕ) (lower : 3≤p)
  | power (v : Component)

def Atom.value : Atom → ℕ
  | .single p _ => p | .power v => v.u
def Atom.scales : Atom → List ℕ
  | .single p _ => [p] | .power v => [v.p,v.u]
def Atom.ratio : Atom → ℚ
  | .single p _ => ((p:ℚ)+1)/p | .power v => v.ratio
def Atom.num (s : Atom) (x : ℕ) : ℕ := match s with
  | .single p _ => if p<x then p+1 else 1 | .power v => v.num x
def Atom.den (s : Atom) (x : ℕ) : ℕ := match s with
  | .single p _ => if p<x then p else 1 | .power v => v.den x
def Atom.approx (s : Atom) (x : ℕ) : ℚ := (s.num x:ℚ)/(s.den x:ℚ)

theorem Atom.pos (s : Atom) : 0 < s.value ∧ ∀ t∈s.scales, 0<t ∧ t ≤ s.value := by
  cases s with
  | single p lower => simp [value,scales]; omega
  | power v =>
    have h := v.base
    have b := v.power
    simp [value,scales]
    omega

theorem Atom.den_bounds (s : Atom) (x : ℕ) :
    0<s.num x ∧ 0<s.den x ∧ s.den x≤2*(s.scales.map (known x)).prod := by
  cases s with
  | single p lower =>
    by_cases flag : p<x <;> simp [num,den,scales,known,flag] <;> omega
  | power v =>
    have hh := v.base
    have hu := v.power
    refine ⟨?_,(v.den_bound x).1,?_⟩
    · change 0<v.num x
      unfold Component.num
      split
      · exact Nat.add_pos_left (mul_pos (by omega) (by omega)) _
      · split <;> omega
    · simpa [den,scales] using (v.den_bound x).2

theorem Atom.estimates (s : Atom) (x : ℕ) (px : 0<x) :
    0 ≤ s.ratio ∧ s.ratio≤2 ∧ 0 ≤ s.approx x ∧ s.approx x≤2 ∧
      (x:ℚ)*|s.ratio-s.approx x|≤2 := by
  cases s with
  | power v => exact v.estimates x px
  | single p lower =>
    have pos : 0<(p:ℚ) := by exact_mod_cast (by omega : 0<p)
    have lp : 3≤(p:ℚ) := by exact_mod_cast lower
    have bounds : 0≤((p:ℚ)+1)/p ∧ ((p:ℚ)+1)/p≤2 :=
      ⟨by positivity,(div_le_iff₀ pos).mpr (by linarith)⟩
    by_cases flag : p<x
    · simp [ratio,approx,num,den,flag,bounds.1,bounds.2]
    · simp only [ratio,approx,num,den,if_neg flag,Nat.cast_one,div_one]
      refine ⟨bounds.1,bounds.2,by norm_num,by norm_num,?_⟩
      have e : ((p:ℚ)+1)/p-1=1/p := by field_simp; ring
      have xp : (x:ℚ)≤p := by exact_mod_cast (le_of_not_gt flag)
      rw [e,abs_of_pos (by positivity),mul_one_div,div_le_iff₀ pos]
      linarith

def value (l : List Atom) := (l.map Atom.value).prod
def scales (l : List Atom) := l.flatMap Atom.scales
def ratio (l : List Atom) := (l.map Atom.ratio).prod
def approx (l : List Atom) (x : ℕ) := (l.map (fun s => s.approx x)).prod
def numer (l : List Atom) (x : ℕ) := (l.map (fun s => s.num x)).prod
def denom (l : List Atom) (x : ℕ) := (l.map (fun s => s.den x)).prod

theorem family_estimates (l : List Atom) {x : ℕ} (px : 0<x) :
    0≤ratio l ∧ ratio l≤(2:ℚ)^l.length ∧ 0≤approx l x ∧ approx l x≤(2:ℚ)^l.length ∧
    (x:ℚ)*|ratio l-approx l x|≤l.length*(2:ℚ)^l.length := by
  induction l with
  | nil => simp [ratio,approx]
  | cons s l ih =>
    obtain ⟨rpos,rub,apos,aub,close⟩ := ih
    obtain ⟨sp,su,tp,tu,diff⟩ := s.estimates x px
    have xx : 0≤(x:ℚ) := by positivity
    let R := ratio l
    let A := approx l x
    have e : s.ratio*R-s.approx x*A=(s.ratio-s.approx x)*R+s.approx x*(R-A) := by ring
    have triangle := abs_add_le ((s.ratio-s.approx x)*R) (s.approx x*(R-A))
    rw [←e,abs_mul,abs_mul,abs_of_nonneg rpos,abs_of_nonneg tp] at triangle
    have t1 := mul_le_mul diff rub rpos (by norm_num)
    have t2 := mul_le_mul close tu tp (by positivity)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    change 0 ≤ s.ratio*R ∧ s.ratio*R≤_ ∧ 0 ≤ s.approx x*A ∧ s.approx x*A≤_ ∧ _
    refine ⟨mul_nonneg sp rpos,?_,mul_nonneg tp apos,?_,?_⟩
    · simpa [mul_comm] using mul_le_mul su rub rpos (by norm_num)
    · simpa [mul_comm] using mul_le_mul tu aub apos (by norm_num)
    · change (x:ℚ)*|s.ratio*R-s.approx x*A|≤_
      dsimp only [R,A] at *
      nlinarith only [mul_le_mul_of_nonneg_left triangle xx,t1,t2]

theorem family_den (l : List Atom) (x : ℕ) :
    0<numer l x ∧ 0<denom l x ∧
    denom l x≤2^l.length*((scales l).map (known x)).prod ∧
    approx l x*(denom l x:ℚ)=numer l x := by
  induction l with
  | nil => simp [numer,denom,approx,scales]
  | cons s l ih =>
    obtain ⟨un,ud,ub⟩ := s.den_bounds x
    obtain ⟨vn,vd,vb,vval⟩ := ih
    have eq : s.approx x*(s.den x:ℚ)=s.num x := by
      exact div_mul_cancel₀ _ (by exact_mod_cast ud.ne')
    refine ⟨mul_pos un vn,mul_pos ud vd,?_,?_⟩
    · simp only [List.length_cons,pow_succ,scales,List.flatMap_cons,List.map_append,List.prod_append]
      change s.den x*denom l x≤_
      simpa only [scales,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul ub vb
    · change s.approx x*approx l x*((s.den x*denom l x:ℕ):ℚ)=((s.num x*numer l x:ℕ):ℚ)
      push_cast
      linear_combination (approx l x*denom l x)*eq+(s.num x:ℚ)*vval
end OrdowskiFamily

namespace OrdowskiFamily
open OrdowskiScales

private theorem model_error {x N b k S T : ℚ} (xp : 0≤x) (xn : x≤N) (np : 0<N)
    (kp : 1≤k) (bp : 1≤b) (bn : b≤N) (eqn : N^2=k*b*(b-1)+1) (scale : S*N=T*b) :
    x*|T^2-k*S^2|≤T^2*k := by
  have K : 0≤k := by linarith
  have delta : (k*S^2-T^2)*N^2=T^2*(k*b-1) := by
    linear_combination k*(congrArg (fun z : ℚ => z^2) scale) - T^2*eqn
  have kb : 0≤k*b-1 := by nlinarith only [mul_le_mul kp bp (by norm_num : (0:ℚ)≤1) K]
  have sign : T^2≤k*S^2 := by
    by_contra! h
    nlinarith only [delta,mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_pos np),mul_nonneg (sq_nonneg T) kb]
  rw [abs_of_nonpos (sub_nonpos.mpr sign)]
  apply le_of_mul_le_mul_right (a:=N^2) _ (sq_pos_of_pos np)
  have xb := mul_le_mul xn bn (by linarith : 0≤b) np.le
  nlinarith only [congrArg (fun z : ℚ => x*z) delta,
    mul_le_mul_of_nonneg_left xb (mul_nonneg (sq_nonneg T) K),mul_nonneg (sq_nonneg T) xp]

private theorem separation {T k B A : ℕ} (ap : 0<A) (ns : ¬IsSquare k) :
    (1:ℚ) ≤ |(T:ℚ)^2*(B:ℚ)^2-(k:ℚ)*(A:ℚ)^2| := by
  have ne : T^2*B^2≠k*A^2 := by
    intro h
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(T:ℚ)*B/A,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (by positivity),mul_pow]
    exact_mod_cast h.symm
  rcases lt_or_gt_of_ne ne with h|h
  · have t : (T:ℚ)^2*B^2+1≤k*(A:ℚ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [t,neg_le_abs ((T:ℚ)^2*B^2-k*(A:ℚ)^2)]
  · have t : (k:ℚ)*A^2+1≤(T:ℚ)^2*B^2 := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [t,le_abs_self ((T:ℚ)^2*B^2-k*(A:ℚ)^2)]

theorem scale_bound (l : List Atom) {x N b k : ℕ} (xp : 0<x) (xn : x≤N) (kp : 1≤k)
    (bp : 1≤b) (ns : ¬IsSquare k) (E : N^2=k*b*(b-1)+1)
    (scale : ratio l*(N:ℚ)=((2:ℚ)^l.length)*b) :
    x≤(1+2*l.length)*k*(2^l.length)^4*(((scales l).map (known x)).prod)^2 := by
  let T := (2:ℕ)^l.length
  let S := ratio l
  let R := approx l x
  let A := numer l x
  let B := denom l x
  have tr : (T:ℚ)=(2:ℚ)^l.length := by simp [T]
  obtain ⟨sp,su,rp,ru,diff⟩ := family_estimates l xp
  rw [←tr] at su ru diff scale
  change 0≤S at sp
  change S≤(T:ℚ) at su
  change 0≤R at rp
  change R≤(T:ℚ) at ru
  change (x:ℚ)*|S-R|≤l.length*(T:ℚ) at diff
  have xx : 0≤(x:ℚ) := by positivity
  have kk : 0≤(k:ℚ) := by positivity
  have tt : 0<(T:ℚ) := by rw [tr]; positivity
  have bn : (b:ℚ)≤N := by
    apply le_of_mul_le_mul_left (a:=(T:ℚ)) _ tt
    rw [←scale]
    exact mul_le_mul_of_nonneg_right su (by positivity)
  have eqQ : (N:ℚ)^2=(k:ℚ)*b*((b:ℚ)-1)+1 := by
    exact_mod_cast (show ((N^2:ℕ):ℚ)=((k*b*(b-1)+1:ℕ):ℚ) by exact_mod_cast E)
  have er : (x:ℚ)*|(T:ℚ)^2-k*S^2|≤(T:ℚ)^2*k :=
    model_error xx (by exact_mod_cast xn) (by exact_mod_cast (xp.trans_le xn))
      (by exact_mod_cast kp) (by exact_mod_cast bp) bn eqQ scale
  have diff2 : (x:ℚ)*|(k:ℚ)*(S^2-R^2)|≤2*l.length*(T:ℚ)^2*k := by
    rw [show S^2-R^2=(S-R)*(S+R) by ring,abs_mul,abs_mul,abs_of_nonneg kk,abs_of_nonneg (add_nonneg sp rp)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul diff (show S+R≤2*(T:ℚ) by linarith)
      (add_nonneg sp rp) (by positivity)) kk]
  have err : (x:ℚ)*|(T:ℚ)^2-k*R^2|≤(1+2*l.length)*(T:ℚ)^2*k := by
    have tri := abs_add_le ((T:ℚ)^2-k*S^2) ((k:ℚ)*(S^2-R^2))
    rw [show (T:ℚ)^2-k*S^2+k*(S^2-R^2)=(T:ℚ)^2-k*R^2 by ring] at tri
    nlinarith only [er,diff2,mul_le_mul_of_nonneg_left tri xx]
  obtain ⟨ap,_,db,val⟩ := family_den l x
  change R*(B:ℚ)=A at val
  have sep := separation (T:=T) (B:=B) ap ns
  have Bp := sq_nonneg (B:ℚ)
  have unit : (1:ℚ) ≤ |(T:ℚ)^2-k*R^2| * (B:ℚ)^2 := by
    rw [←abs_of_nonneg Bp,←abs_mul,show ((T:ℚ)^2-k*R^2)*(B:ℚ)^2=(T:ℚ)^2*B^2-k*A^2 by
      nlinarith only [congrArg (fun t : ℚ => k*t^2) val]]
    exact sep
  have both : (x:ℚ)≤(1+2*l.length)*(T:ℚ)^2*k*(B:ℚ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left unit xx,mul_le_mul_of_nonneg_right err Bp]
  have result : x≤(1+2*l.length)*T^2*k*B^2 := by exact_mod_cast both
  change B≤T*_ at db
  calc
    x ≤ _ := result
    _ ≤ (1+2*l.length)*T^2*k*(T*((scales l).map (known x)).prod)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left db 2)
    _ = _ := by dsimp only [T]; ring
end OrdowskiFamily

namespace OrdowskiFamily
open OrdowskiScales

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

private theorem iter_power (m j s : ℕ) :
    (fun P : ℕ => 2^m*P^3)^[j] (2^s)=2^((fun t : ℕ => m+t*3)^[j] s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f:=fun t : ℕ => m+t*3)]
    have step : 2^m*(2^s)^3=(2:ℕ)^(m+s*3) := by rw [pow_add,pow_mul]
    exact (congrArg ((fun P : ℕ => 2^m*P^3)^[j]) step).trans (ih _)

private theorem value_le_scales (v : Atom) : v.value≤v.scales.prod := by
  cases v with
  | single p lower => simp [Atom.value,Atom.scales]
  | power v =>
    simpa [Atom.value,Atom.scales] using Nat.le_mul_of_pos_left v.u (by have := v.base; omega : 0<v.p)

private theorem scale_sizes (l : List Atom) :
    0<value l ∧ value l≤(scales l).prod ∧ ∀ x∈scales l, 0<x ∧ x≤value l := by
  induction l with
  | nil => simp [value,scales]
  | cons v l ih =>
    obtain ⟨pos,big,items⟩ := ih
    have vp := v.pos
    change 0<v.value*value l ∧ v.value*value l≤_ ∧ _
    refine ⟨Nat.mul_pos vp.1 pos,?_,?_⟩
    · simp only [scales,List.flatMap_cons,List.prod_append]
      exact Nat.mul_le_mul (value_le_scales v) big
    · intro x hx
      change x∈v.scales++scales l at hx
      rcases List.mem_append.mp hx with h|h
      · exact ⟨(vp.2 x h).1,(vp.2 x h).2.trans (Nat.le_mul_of_pos_right _ pos)⟩
      · exact ⟨(items x h).1,(items x h).2.trans (Nat.le_mul_of_pos_left _ vp.1)⟩

theorem family_size (l : List Atom) {b k m p s : ℕ} (mem : p∈scales l) (first : p≤2^s)
    (kp : 1≤k) (bp : 1≤b) (ns : ¬IsSquare k) (eqn : (value l)^2=k*b*(b-1)+1)
    (scale : ratio l*(value l:ℚ)=((2:ℚ)^l.length)*b)
    (coefficient : (1+2*l.length)*k*(2^l.length)^4≤2^m) :
    value l≤2^((fun t : ℕ => m+t*3)^[((scales l).length-1)] s) := by
  let rest := ((scales l).erase p).mergeSort (·≤·)
  have p0 : rest.Perm ((scales l).erase p) := List.mergeSort_perm _ _
  have perm : (p::rest).Perm (scales l) := (p0.cons p).trans (List.perm_cons_erase mem).symm
  have sizes := scale_sizes l
  have pos (y : ℕ) (hy : y∈p::rest) := sizes.2.2 y (perm.mem_iff.mp hy)
  have bound := sorted_bound (2^m) [p] rest (List.pairwise_mergeSort' (·≤·) ((scales l).erase p))
    (fun y hy => (pos y hy).1) (by
      intro x hx
      have xp := pos x (List.mem_cons_of_mem _ hx)
      have h := scale_bound l xp.1 xp.2 kp bp ns eqn scale
      change x≤2^m*(((p::rest).map (known x)).prod)^2
      rw [(perm.map (known x)).prod_eq]
      exact h.trans (Nat.mul_le_mul_right _ coefficient))
  have len : rest.length=(scales l).length-1 := by have := perm.length_eq; simp at this; omega
  simp only [List.singleton_append,perm.prod_eq,List.prod_cons,List.prod_nil,mul_one] at bound
  have mono : Monotone (fun P : ℕ => 2^m*P^3) :=
    fun _ _ le => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  exact sizes.2.1.trans ((bound.trans ((mono.iterate rest.length) first)).trans_eq (by
    rw [iter_power,len]))
end OrdowskiFamily

open OrdowskiThree
namespace OrdowskiFamily

def encode (v : PrimePower) : Atom :=
  if v.e=1 then .single v.p v.lower else .power (component v.p v.e v.lower v.ep)

theorem encoded_value (v : PrimePower) : (encode v).value=v.value := by
  by_cases h : v.e=1 <;> simp [encode,h,Atom.value,PrimePower.value,component]

theorem encoded_member (v : PrimePower) : v.p∈(encode v).scales := by
  by_cases h : v.e=1 <;> simp [encode,h,Atom.scales,component]

theorem encoded_ratio (v : PrimePower) : (encode v).ratio*(v.value:ℚ)=2*(v.count:ℚ) := by
  by_cases h : v.e=1
  · rw [encode,if_pos h]
    simp only [Atom.ratio,PrimePower.value,h,pow_one]
    have pos : (v.p:ℚ)≠0 := by exact_mod_cast v.prime.ne_zero
    rw [div_mul_cancel₀ _ pos]
    have eqn := v.eqn
    have val : v.value=v.p := by simp [PrimePower.value,h]
    simp only [val,correction,h,show ¬Even (1:ℕ) by decide,if_false] at eqn
    have prodEq : (v.p+1)*(2*v.count)=(v.p+1)*(v.p+1) := by nlinarith only [eqn]
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) prodEq).symm
  · exact (by simpa [encode,h,Atom.ratio,PrimePower.value,PrimePower.count] using ratio_count v.prime v.lower v.ep)

theorem encoded_list (l : List PrimePower) :
    value (l.map encode)=productN l ∧
    ratio (l.map encode)*(productN l:ℚ)=(2:ℚ)^l.length*(productA l:ℚ) := by
  induction l with
  | nil => simp [value,ratio,productN,productA]
  | cons v l ih =>
    obtain ⟨val,eqn⟩ := ih
    constructor
    · change (encode v).value*value (l.map encode)=v.value*productN l
      rw [encoded_value,val]
    · simp only [List.length_cons,pow_succ]
      change (encode v).ratio*ratio (l.map encode)*((v.value*productN l:ℕ):ℚ)=_*((v.count*productA l:ℕ):ℚ)
      push_cast
      linear_combination (ratio (l.map encode)*productN l)*(encoded_ratio v)+(2*v.count:ℚ)*eqn
end OrdowskiFamily

open OrdowskiThree
namespace OrdowskiFamily

def singles : List PrimePower → ℕ
  | [] => 0
  | v::l => if v.e=1 then singles l+1 else singles l

private theorem length_singles (l : List PrimePower) :
    singles l≤l.length ∧ (scales (l.map encode)).length+singles l=2*l.length := by
  induction l with
  | nil => simp [singles,scales]
  | cons v l ih =>
    have split : (scales ((v::l).map encode)).length=(encode v).scales.length+(scales (l.map encode)).length := by
      change ((encode v).scales++scales (l.map encode)).length=_
      exact List.length_append
    rw [split]
    by_cases h : v.e=1 <;> simp [singles,h,encode,Atom.scales,List.length_cons] <;> omega

private theorem count_single (v : PrimePower) (h : v.e=1) : 2*v.count=v.p+1 := by
  have e := v.eqn
  have val : v.value=v.p := by simp [PrimePower.value,h]
  simp only [val,correction,h,show ¬Even (1:ℕ) by decide,if_false] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos v.p)
  nlinarith only [e]

private theorem simple_upper (l : List PrimePower) (B : ℕ) (lower : ∀ v∈l,v.e=1 → B≤v.p) :
    2^l.length*productA l*B^(singles l) ≤ productN l*(B+1)^(singles l) := by
  induction l with
  | nil => simp [singles,productA,productN]
  | cons v l ih =>
    have tail := ih (fun w mem => lower w (List.mem_cons_of_mem _ mem))
    by_cases h : v.e=1
    · have lp := lower v (by simp) h
      have head : 2*v.count*B ≤ v.value*(B+1) := by
        rw [count_single v h]
        simp only [PrimePower.value,h,pow_one]
        nlinarith only [lp]
      simp only [singles,if_pos h,List.length_cons,pow_succ]
      change _*(v.count*productA l)*_≤v.value*productN l*_
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul head tail
    · have head := v.repeat_upper h
      simp only [singles,if_neg h,List.length_cons,pow_succ]
      change _*(v.count*productA l)*_≤v.value*productN l*_
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul head tail

private theorem strict_limit (l : List PrimePower) (four : l.length=4) {k B : ℕ}
    (pb : 0<B) (kp : 16<k) (bp : 0<productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) (lower : ∀ v∈l,v.e=1 → B≤v.p) :
    256*B^(2*singles l)<k*(B+1)^(2*singles l) := by
  let n := productN l
  let b := productA l
  let c := singles l
  have bnd := simple_upper l B lower
  rw [four] at bnd
  change 16*b*B^c≤n*(B+1)^c at bnd
  change n^2=k*b*(b-1)+1 at E
  have gt : 1<k*b := (by omega : 1<k).trans_le (Nat.le_mul_of_pos_right k bp)
  have pred : b-1+1=b := Nat.sub_add_cancel bp
  have strict : n^2<k*b^2 := by nlinarith only [gt,E,congrArg (fun t => k*b*t) pred]
  change 256*B^(2*c)<k*(B+1)^(2*c)
  apply Nat.lt_of_mul_lt_mul_left (a:=n^2)
  have ex : 2*c=c*2 := Nat.mul_comm _ _
  calc
    _ < k*b^2*(256*B^(2*c)) := Nat.mul_lt_mul_of_pos_right strict (by positivity)
    _ = k*(16*b*B^c)^2 := by rw [ex,pow_mul]; ring
    _ ≤ k*(n*(B+1)^c)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bnd 2)
    _ = _ := by rw [ex,pow_mul]; ring

def sizeBits (k : ℕ) : ℕ :=
  if k<26 then 0 else if k<43 then 418 else if k<46 then 445 else if k<68 then 1282
  else if k<82 then 1363 else if k<105 then 3874 else if k<145 then 4117 else if k<164 then 11650
  else if k<203 then 12379 else if k<227 then 13108 else if k<241 then 13837 else if k<249 then 14566
  else if k<253 then 15295 else if k<255 then 16024 else 16753

private def seedBits (k c : ℕ) : ℕ :=
  ((List.range 17).find? (fun s => decide (k*(2^s+1)^(2*c)≤256*(2^s)^(2*c)))).getD 16

private def coverage (k c : ℕ) : Prop :=
  k*4^(2*c)≤256*3^(2*c) ∨
  let s := seedBits k c
  k*(2^s+1)^(2*c)≤256*(2^s)^(2*c) ∧ (fun t : ℕ => 28+t*3)^[7-c] s ≤ sizeBits k

private instance (k c : ℕ) : Decidable (coverage k c) := by unfold coverage; infer_instance

set_option maxHeartbeats 2000000 in
private theorem coverage_blocks (i : Fin 16) : ∀ j : Fin 16,∀ c : Fin 5,coverage (16*i.val+j.val) c.val := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem dynamic_size (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (kl : 16<k) (ku : k<256) (ns : ¬IsSquare k) (bp : 0<productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : productN l≤2^(sizeBits k) := by
  obtain ⟨cs,lens⟩ := length_singles l
  have h := coverage_blocks ⟨k/16,by omega⟩ ⟨k%16,by omega⟩ ⟨singles l,by omega⟩
  change coverage (16*(k/16)+k%16) (singles l) at h
  rw [show 16*(k/16)+k%16=k by omega] at h
  rcases h with imp|⟨cap,bits⟩
  · exact False.elim ((not_lt_of_ge imp) (strict_limit l four (by decide : 0<3) kl bp E (fun v _ _ => v.lower)))
  let s := seedBits k (singles l)
  have small : ∃ v∈l,v.e=1 ∧ v.p<2^s := by
    by_contra! big
    exact (not_lt_of_ge cap) (strict_limit l four (by positivity : 0<2^s) kl bp E big)
  obtain ⟨v,mem,_,sm⟩ := small
  have pm : v.p∈scales (l.map encode) := List.mem_flatMap.mpr ⟨encode v,List.mem_map_of_mem mem,encoded_member v⟩
  obtain ⟨vals,rat⟩ := encoded_list l
  have d : (l.map encode).length=4 := by simpa using four
  have coef : (1+2*(l.map encode).length)*k*(2^(l.map encode).length)^4≤2^28 := by rw [d]; omega
  have size := family_size (l.map encode) pm sm.le (by omega : 1≤k) bp ns (by simpa [vals] using E)
    (by simpa [vals] using rat) coef
  rw [vals,show (scales (l.map encode)).length-1=7-singles l by omega] at size
  exact size.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bits)
end OrdowskiFamily

namespace OrdowskiWheel

/-- Least common multiple of the 2^h integers beginning immediately after b. -/
def tree : ℕ → ℕ → ℕ
  | 0,b => b+1
  | h+1,b => (tree h b).lcm (tree h (b+2^h))

theorem tree_dvd (h b x : ℕ) (low : b<x) (hi : x≤b+2^h) : x∣tree h b := by
  induction h generalizing b with
  | zero =>
    simp only [pow_zero] at hi
    have hx : x=b+1 := by omega
    simp [tree,hx]
  | succ h ih =>
    rw [tree]
    by_cases small : x≤b+2^h
    · exact (ih _ low small).trans (Nat.dvd_lcm_left ..)
    · apply Dvd.dvd.trans _ (Nat.dvd_lcm_right ..)
      apply ih _ (by omega)
      rw [pow_succ] at hi
      omega

structure Cut where
  bound : ℕ
  wheel : ℕ
  positive : 0<wheel
  covers : ∀ d, 0<d → d≤bound → d∣wheel

def firstDiv (limit n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => limit+1
  | fuel+1,d => if n<d*d then min n (limit+1) else if n%d=0 then d else firstDiv limit n fuel (d+1)

private theorem first_spec {n limit : ℕ} (pos : 0<n) (fuel d : ℕ)
    (lo : 2≤d) (hi : d≤n.minFac) (last : d+fuel=limit+1) :
    firstDiv limit n fuel d=min n.minFac (limit+1) := by
  induction fuel generalizing d with
  | zero => simp [firstDiv]; omega
  | succ fuel ih =>
    rw [firstDiv]
    split
    · rename_i upper
      have prime : n.Prime := by
        by_contra composite
        have bad := Nat.minFac_sq_le_self pos composite
        nlinarith only [bad,Nat.pow_le_pow_left hi 2,upper]
      rw [prime.minFac_eq]
    · split
      · rename_i divides
        have := Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero divides)
        omega
      · rename_i no
        apply ih _ (by omega) _ (by omega)
        by_contra! bad
        have eqn : d=n.minFac := by omega
        exact no (eqn ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def find (cut : Cut) (n : ℕ) :=
  let g := n.gcd cut.wheel
  if g=1 then cut.bound+1 else firstDiv cut.bound g (cut.bound-1) 2

theorem find_spec (cut : Cut) (nontrivial : 1≤cut.bound) {n p : ℕ} (prime : p.Prime)
    (dv : p∣n) (least : ∀ d,2≤d → d∣n → p≤d) : find cut n=min p (cut.bound+1) := by
  rw [find]
  split
  · rename_i one
    by_contra! bad
    have small : p≤cut.bound := by omega
    have share := Nat.dvd_gcd dv (cut.covers _ prime.pos small)
    rw [one] at share
    have := Nat.le_of_dvd Nat.one_pos share
    have := prime.two_le
    omega
  · rename_i hn
    have gp := Nat.minFac_prime hn
    have le := least _ gp.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n cut.wheel))
    rw [first_spec (Nat.gcd_pos_of_pos_right _ cut.positive) _ _ (by decide) gp.two_le (by omega)]
    by_cases small : p≤cut.bound
    · have := Nat.minFac_le_of_dvd prime.two_le (Nat.dvd_gcd dv (cut.covers _ prime.pos small))
      omega
    · omega
end OrdowskiWheel

namespace OrdowskiWheel
private def w64 : ℕ := 1182266884102822267511361600
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree64 : tree 6 0=w64 := by decide +kernel
def cut64 : Cut := ⟨64,w64,by decide,fun d pos lo => by
  rw [←tree64]; exact tree_dvd 6 0 d pos lo⟩

private def w512 : ℕ := 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree512 : tree 9 0=w512 := by decide +kernel
def cut512 : Cut := ⟨512,w512,by decide,fun d pos lo => by
  rw [←tree512]; exact tree_dvd 9 0 d pos lo⟩

private def w4096 : ℕ := 30775068816701134298207426969956249464889492250759610008953942871958345023607415651718561640076862588289151161014914885838383595000589437531779091217718444413042260933800586775731372356680018323349333639964179046087670924256844033023976357294465609837450896293470092363846597394119591147041820947728511577908597258937440448691028574113193082192256282521623141369722116564576291006772932683843223020535777443974782766685045588727737830062549515944486076320242513264645325050850314035151522103645363855180521430199812544536785080574799545414895316213153065707391507474649948494031013979774842329773328527619587273065023375841436788087361553872383524160912781058479973203647725738216832496930699453145954860671353600141323604350756466379670010161755529634798210656938394970456954147767894958883347543933508318081176447378021037038430137948930174739191815943316377457736015204434676547529016610820783455770257348481657283825396069451069788089106264394178683874382222775691961203063164077705582770820460075660712461568134253046293493355839884813875874365360136006362392826210010012899558680116246518407899801002969488044149110244972628209061248963893120367195235629751860866410741709407480985718287351558306349152284599607390566295904113504518699900753571671949913717879782134957489931053214662957559529015781388948439423308088586244536448614340485773410276639114149202697905398516429234210131052738474334737855097823779968757304304244220362723445581122327623605272661142224349931601167857126951880680263741187519638701863179829573543524703057358108643221224920065635288859939933713033060415960979338157107720469072980604510644806045341445027645345314190890888126597045288160250428514683552233600759289271101459214666203013436741790431180840659114316559267241245075997095302435263142400000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree4096 : tree 12 0=w4096 := by decide +kernel
def cut4096 : Cut := ⟨4096,w4096,by decide,fun d pos lo => by
  rw [←tree4096]; exact tree_dvd 12 0 d pos lo⟩

private def w32768 : ℕ := 2907279900485348344937662640421539294611587980764380421373608274476321461245531692434942114843712486334092013269446718950798126932520228413548286254761962735368614429085985151465263532360951438440015558804229197716579304951164534647241442018310185306129951645415512051446295935963906628675663609196450450871919831373755999120463236495189826871893995411172728421520864821759093614000877131366001333384283634685107231762093302724183240695068622510584994254162809819727725910127197566764182704454085381426275278449262375380089241899907433324069505502537276263611715083165138693298376750189830973281387261065378566212464147167737529954936907960492361120581642305406620790886366905386001541688590268339622606571660961769872783621972324946181765303293986047895944172148538483080551645845426403058354258815081035351588040811888806798546488487464184038641509759188717935722139596809866017794996312956703194901941270866053155938588349597061282276853116881365471398120608960571056763281331594906535283186328492018065780630792728173778333119239013426214097194809960982598035178379082887599199445879467057967597405029706181354164968318621418149253588273880544391180565359882338395882374846298563683227076889250259713903601369928413763464826754821329817603927852913564807420139312700652379259134764990277052786110659460610380663878153890620730090386483727427089590100492514807054508005636228552867749143650653704445556043602282803405068640113771077075498720222016577731975317863130044248200222856874791439553059017541671094264310049318381564726205023142211753213963587119617678258103688897974415341895117452414909211475196556865790983560195064900190991140314716063000659528290661362678056413168687302762893526925603664089980091611487883174110177559144471605300469817288535530609630009613431888574800508441994541923606898026805891758920488848201255980517153740049031013075729583653722835250981863996913408606875311450158561557998208276445508426184973273301330644902724728750509905327543680926321958039487336983561727566492748335348131192079320299473316530720489427638608868723523389417084152337811754862817963282303597615829552756573311130525429944475472300990928270266167729723847814594661019620188492172339612962261943724926170963126923732876203649526405699723415361021050412525156385865016517860133173420685615411986465190184860429379437396358126006858469077683562159805536270787764718474620415483513628256859767785138221591789588288675239484812530068954530133340347699488366983157445054779126758384943792087721809145024504205735457231377838004508093057656532663082258370297460927756396509584073831561642421129611405002846065432967276810308695636405488187642119514667856916856098307346699341542574263324756819116433501864954130827220019916655376136332181315533225373713529442614146670359612136003706920674603990829477491182871519094580324127847654451664975278320749608817724346740156560190328596850289109429025453051807582444568694077204528703747901247035133221774675583846369729428283981036711735581813347948903935493753767835323050155798124599495537884538010110500513066580437787330260793525065180060998295853143431273069906296413715907247516556369320904293861249338140599375529845448019537510098427106654780221083640465199566386198899089413603699780310202037743023925336576833563985870157850638607668110784905018642113939411896519432202550482923898202784274473109178303647831452448742164466746633174582451674505081504655474228275094285469921275218996255649530932412389085581168014582791646298115603677260461401994144979731476810582611572670248869579944917151339530647029927975276910147858309022551904282607137690746126368908409966719547301025727974671717340551560503871802721071232688020803013866299198392784334296162235567484848576461140442584930881221408047926185904391115805202214159462884317013153273119997119588827626631326426282926597663068630696667447615033279305413819891279480118248118619577641785911257314252432430297900251095056805441919262364319648382851861507201189758890415382764322171690755790784586412949118198414389570800882051874947391119954640011503027038354602372536548661012449850739871304573203715275691791168455663651786245585870258038482476754547326379813815197250588492415734552087982904970791360268735410411562666059866276768523370482838246268056994853218442027338804324313691393896230751356614550361457396752397981937443605208506048176925282995108221345101200093218949093368783627749005069291926041683363307192177481051612024468450011813706054050561482234936167374124200812418646195287778165698007336564482362388368012786088746485628683870839167665466973218040913441748462062262239840219420494459833926385208688981723286352061350307049245858584114897215013148477390990968533794763975343635856437336099801139093180633903389153554321502230076510117346208295746991497360738917542395632889758336063542824326609677924107636773497883892284668277185373431611289085859337048182603696620862029310791410201011115755996299308621192380740197788581724700968577009750859267834731810523742084258341864144273543119844906548603070749330023496185505714094346173509180701104902457957407980102147183664004177858306658892557270865691232946745270889247948755973065769438032076792152334731612504548570223702708289086795170441880579662194414355316410625675335946102725156363284769644487505282948365458562238588819866501890983651383664269065338447445452880992077392831913861664651857529640148080775208055703347361730540410330614983020407515397989809284538977044186118664853650079951168358497306001730428440338911878487183418656024696967994181782302773509002186448214661590691999455252094933547899486532490548950837964569753127499646199780848849703736828993404438788261953523062666922870006523957751519236438157053142718661812397326543066396659050371151350085867639137512385746250384555438557777841236466904834420170607838971770256909944523767293352800550375374957293434129406565132912420501266319394364359505820685356540413355250260319400394324862454167182190446919337427041965553664934858638107301485159323599146834878855650331461399658508758031415382131473511787515217160874495047394245468380746429446626407956566556222393106483986760395879355464187732329455101173531136755632216199984778217932848392800234170797362017841352141511953173570984326087885225086365506579771992927639766432520638130334263473356112434648947967997596107065170487722307452530249632372724238098164683503631194174543100613692218991982847108431151419743193337346463088228591301805294852448253752702308699703876978073296102028922659897373502805198933858891433484821221939419857724067481306087620752437073916155648538915417456115479391091010981413657048008352091416900545250568336083855416723418143770870191885818357112773359831847006887020765396462029257357195725034021566141364834126560500113619278012632378887587546217839976023638255048926399935517487684718251189360341225544918793522542581095906688235479598461278569624603739807107867347313655224979158410923154489779433645978084117559825769008195349651262531842122803719042436664060968715118833816194097560986707054506269980287035106948176510666875840184268860483321157700102477322440789841664078861004823530610297393238933366968257518593731496353981261535720946842308445246719746657810011201933062218965104545923009086053279414969433208399935367846670959475688684067527775027152612171232045592063002330127081064588622338106139732704430617550938947423669901299946926745817002328599113179828389156046993600511206805039907425975253313659731901786622186143112638367524892297137483010398541543915182273196168287892902984976375390024469427804431314987577207283388611965206081260534042914247229247324114403703246487669623057285800445323151812473215067563683890497844147257613862367044359820840602915612542306615920647147294686368966268103400730198066738895261874613900394601990438914746275476694813337226977390084178583919947157795386430515193569324511530457406465173102502327027295030874001514225688253371732063875923039019204775008167960410075617976556028436234935619687187013033746852896219683566528918886851799307334947455602899059502645757320583412375440980591712932932342125690348921108894276315998051456709592795746631479224576348810880785916174056289742476089011280582332728336083767108524913839860241744457389509678892912297937433713422911799580398231826783740823856186953636169981396653896669628788019215089500762858927239338179844790623454969543863304414902670314404149020566811576491231876700396648714780451239371241768289927420230590219643965755219453271617111905594592104116041255548078521907255663227608256860848782641560334169515959067362760036102304152228585354506591166710171562023794775568926352403957587363071621103603705387905859656757489139075864510409547892467187741261392210705738488839634306071698176564023894896412415410403922421293936760941661612621297116863968163813754268246545716499077182974409083977739627661506966126461139506325442158002045550398222426069219454258814370607010207090539510154410442532692728605873283564473409563144480804013580948999972943016051753408364152292119748693616278497809504658267747009949480620394980176926244926314211421622511929614810799728845858021278835273991442812838475275229246594933005116750567620094351469758359764120455341499111097409039471687314123952425781088732982418862517300644322871607554075022668999585663147498115953893086697038298163153582752447092945236424759167745974450907545369288594121209262417338356100914591212254803760517970353535451173973247004774389352274362885674569649800907356223510685613637838591109355976474375147820359814812254288392863389912078230777016604324265747651196655391148131418575549431949523618062117362791216528007181221708716650741168219803869192926244422603603442443424763370837346635099964783886198019601106136611219573299608031174864883549926622734851094660777535015795923877623697360096933487255978763808805385259067478774748009292277072974842684827553139935751651196581679166930155393585474709980661969691523065203610073663376809576139443277024022740521541045625931775009019258084983755832811258019186287144517066738255019257959873549851542065372063633226521606225284917277089295312829118501230547690862368187897073206245623244873156592249262911280365786328261503150794129789921601095337046857700171808527006172934864269667588092400948123128618456764107087500677524575588349976180152423782701038279136595565320730942888691913129052740837519199677842328447174757239900199240571580061212134488891811422630479547326645224528714177830772517710274493548184134909087370358525798281524472667385126512025139345425115122161504885631925756158979989182738043556250694866897949524610471380682583761073553605565251699165848165508519679567914323229792635657711580174576944749607809377721367947214147848178976533237565207052225049839744052606145334677456124857490950325851748177752536857947469799911218090097362712346376538989353505563620308473512160881261430702724539423722979137265384624148339874042983565725876279067371446984693474885321579764890033770635884305217036651734087795669132797402323270293039801962560907685983989590506436998649795679883040815834758330888814474815442895537088952741794252074326134738573996332875695601160409068138774360753476690808803062281391827992044397517249166519121635614422496493934516382352249642678449680994737733916505612941425901975776831857600021958460405462289205732087065711230711287854390666134991161448296151961689560586700032955564730810597934819479352274959346887818380435054109818816207807685106098074358275060508547398509585949305640766888977451337951318684083922772309767803183218664602011746308025025118760045658754457500531018506139865202868754979652420017022661088281035140623188811216602992573744152656607120681665460047490152268926164280068490355620442024821999534687467993945803317946767366450427753673678868022936690200294067431878139353942837257299128076829923210948734665299350108080609722640066862579874664155968783500898416987432982998553496321763641543716344180197958522712080226237055799706872517120581416831709283759026663860525704911975935617704706749646879108560446911102779851751184670266110548588652180473018011553767921646043408057858427557595753331584035347499700402562483086220804204103463720343017272824496834935560897219845639027223328096666513447888218109926662482559766063413119379957024698436341766123296189156629992248948501327955303512436942457451581214799298698754097918802148809956453687053283197208226783953856993706228013596429878604386517202750276421493423193437609479592007855382220415206388345394779409191678990685373063028574921152131015176576253742153676748769072130592161879969798931354317412213495490254997424786992270667212778115662808323580169796868276694935509188408284507232106800380578856427604051819561204436169570073855553965149993043101041689156527014118861760251943837123344368357372611020384915696551599378885897547339523118919930369262462084343056423898646666406288178497898810275805901619362779400300236672713185089465472765086521099339238233392026885128742710860891982043381891861182972431517281835490063734756276705014722012669801017588326343353690363958231585055823349240956335581575199694880059282528126806425107284512143809241946468959605987641330236553241501573978586160238251451923743549442513389210620230124696491846646623139351880489438885736260563960862238672820386661043613823476028075717905632359401913497415522232533598353447643821531488619146179095679909268750039237272038218124164818353024085906375062734908440988005755861953522795956375566053672330227631863466022897704194634649985767754205292725437101610852281847942565285476102950937198305176015133833667243190742853719915701272953118439933779452457472082577917479063748250012750084174438227170945211943191394991141500571075806766484428062446993192905246869351348243938057044976117889727219554109699396263891881974445753329807158387499876900309211870154200368870812257456593628711315631911108447067083314142754771824137119192903979387552917083251469204531024964370451793150746930896389491891689308581244268928798688921731701106182206957532882188687871360485808814952294868668028082535953538352028603507174977500834898419376450617128617294219603112926116436740126835915063004770878505198216630793162909329642624505661730770811757056000000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem tree32768 : tree 15 0=w32768 := by decide +kernel
def cut32768 : Cut := ⟨32768,w32768,by decide,fun d pos lo => by
  rw [←tree32768]; exact tree_dvd 15 0 d pos lo⟩

end OrdowskiWheel

namespace OrdowskiMixed
open OrdowskiThree OrdowskiWheel

def strip (p : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0,n => (0,n)
  | f+1,n => if n%p=0 then
      let z := strip p f (n/p)
      (z.1+1,z.2)
    else (0,n)

def tailCheck (B t n b : ℕ) : Bool :=
  decide (n<(B+1)^t ∨ 2^t*b*(B+1)^t<n*B^t ∨ n*(B+1)^t<2^t*b*B^t)

def scan (cut : Cut) : ℕ → ℕ → ℕ → Bool
  | 0,n,b => decide (n≠1 ∨ b≠1)
  | t+1,n,b =>
    let p := find cut n
    if cut.bound<p then tailCheck cut.bound (t+1) n b
    else
      let z := strip p n n
      let c := (p*(p^z.1)+(if z.1%2=0 then p+2 else 2*p+1))/(2*(p+1))
      if b%c≠0 then true else scan cut t z.2 (b/c)

def screen (n b : ℕ) : Bool :=
  scan cut64 4 n b || scan cut512 4 n b || scan cut4096 4 n b || scan cut32768 4 n b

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

theorem positive_prod (l : List PrimePower) : 0<productN l := by
  induction l with
  | nil => simp [productN]
  | cons v l ih => exact Nat.mul_pos v.pos ih

theorem positive_count (l : List PrimePower) : 0<productA l := by
  induction l with
  | nil => simp [productA]
  | cons v l ih => exact Nat.mul_pos v.nonempty ih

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

private theorem small_head (cut : Cut) (lo : 1≤cut.bound)
    (v : PrimePower) (l : List PrimePower) (ord : ∀ w∈l,v.p<w.p) :
    find cut (productN (v::l))=min v.p (cut.bound+1) := by
  have least (t : ℕ) (ht : t.Prime) (dv : t∣productN (v::l)) : v.p≤t := by
    obtain ⟨w,mem,rfl⟩ := prime_source ht _ dv
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_rfl
    · exact (ord _ hm).le
  exact find_spec cut lo v.prime ((dvd_pow_self v.p v.ep.ne').trans (dvd_mul_right v.value (productN l)))
    (fun d low dv => (least d.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd _).trans dv)).trans
      (Nat.minFac_le (by omega)))

private theorem tail_sound (B : ℕ) (l : List PrimePower) (high : ∀ v∈l,B<v.p) :
    tailCheck B l.length (productN l) (productA l)=false := by
  have bounds := list_bounds (B:=B) l (fun w h => (high w h).le)
  have lb := (list_bounds (B:=B+1) l high).2.2
  simp only [tailCheck,decide_eq_false_iff_not]
  rintro (a|b|c)
  · exact (not_lt_of_ge lb) a
  · exact (not_lt_of_ge bounds.1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using b)
  · exact (not_lt_of_ge bounds.2.1) c

theorem scan_sound (cut : Cut) (lo : 1≤cut.bound) (l : List PrimePower)
    (ord : l.Pairwise (fun v w => v.p<w.p)) : scan cut l.length (productN l) (productA l)=false := by
  induction l with
  | nil => simp [scan,productN,productA]
  | cons v l ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    have spec := small_head cut lo v l ord1
    rw [List.length_cons,scan,spec]
    by_cases sm : v.p≤cut.bound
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
      have count : (v.p*v.p^v.e+(if v.e%2=0 then v.p+2 else 2*v.p+1))/(2*(v.p+1))=v.count := by
        simp only [←Nat.even_iff]
        rw [←show 2*(v.p+1)*v.count=v.p*v.p^v.e+(if Even v.e then v.p+2 else 2*v.p+1) from v.eqn]
        exact Nat.mul_div_cancel_left _ (by positivity)
      rw [count]
      have divides : productA (v::l)%v.count=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      rw [if_neg (not_not_intro divides),show productA (v::l)/v.count=productA l from
        Nat.mul_div_cancel_left _ v.nonempty]
      exact ih ord2
    · rw [min_eq_right (by omega),if_pos (by omega)]
      apply tail_sound cut.bound (v::l)
      intro w h
      rcases List.mem_cons.mp h with rfl|mem
      · omega
      · have := ord1 w mem; omega

theorem screen_false (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) : screen (productN l) (productA l)=false := by
  unfold screen
  rw [←four,scan_sound _ (by decide) _ ord,scan_sound _ (by decide) _ ord,
    scan_sound _ (by decide) _ ord,scan_sound _ (by decide) _ ord]
  rfl
end OrdowskiMixed

namespace OrdowskiMixed
open OeisA224 OrdowskiThree

private theorem count_prod (n : ℕ) (nz : n≠0) :
    a n=∏ p ∈ n.primeFactors,a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 nz
  intro x y cp
  by_cases hx : x=0
  · subst x
    have := (show y=1 by simpa using cp)
    simp [this,OeisA224.a_1]
  by_cases hy : y=0
  · subst y
    have := (show x=1 by simpa using cp)
    simp [this,OeisA224.a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) cp

private theorem four_elements {α : Type} (l : List α) (len : l.length=4) :
    ∃ p q r s,l=[p,q,r,s] := by
  rcases l with _|⟨p,tl⟩
  · simp at len
  rcases tl with _|⟨q,tl⟩
  · simp at len
  rcases tl with _|⟨r,tl⟩
  · simp at len
  rcases tl with _|⟨s,tl⟩
  · simp at len
  cases tl with
  | nil => exact ⟨p,q,r,s,rfl⟩
  | cons => simp at len

theorem four_list {n : ℕ} (odd : Odd n) (card : n.primeFactors.card=4) :
    ∃ l : List PrimePower,l.length=4 ∧ l.Pairwise (fun v w => v.p<w.p) ∧
    productN l=n ∧ productA l=a n := by
  classical
  have nz : n≠0 := by rintro rfl; simp at card
  let F := n.primeFactors
  let ps := F.sort (·≤·)
  have len : ps.length=4 := (Finset.length_sort _).trans card
  obtain ⟨p,q,r,s,es⟩ := four_elements ps len
  have sorted : ps.Pairwise (·<·) := F.sortedLT_sort.pairwise
  rw [es] at sorted
  simp [List.pairwise_cons] at sorted
  have ordpq : p<q := by grind
  have ordqr : q<r := by grind
  have ordrs : r<s := by grind
  have ne1 := ordpq.ne
  have ne2 := ordqr.ne
  have ne3 := ordrs.ne
  have ne4 := (ordpq.trans ordqr).ne
  have ne5 := (ordqr.trans ordrs).ne
  have ne6 := ((ordpq.trans ordqr).trans ordrs).ne
  have FE : n.primeFactors={p,q,r,s} := by
    ext v
    have mem : v∈ps ↔ v∈n.primeFactors := Finset.mem_sort _
    rw [←mem,es]
    simp
  have prime (t : ℕ) (h : t∈n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have lower (t : ℕ) (h : t∈n.primeFactors) : 3≤t := by
    have dv := Nat.dvd_of_mem_primeFactors h
    have nt : t≠2 := by rintro rfl; exact odd.not_two_dvd_nat dv
    have := (prime t h).two_le
    omega
  let pp (t : ℕ) (h : t∈n.primeFactors) : PrimePower :=
    ⟨t,n.factorization t,prime t h,lower t h,(prime t h).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors h)⟩
  have hp : p∈n.primeFactors := by simp [FE]
  have hq : q∈n.primeFactors := by simp [FE]
  have hr : r∈n.primeFactors := by simp [FE]
  have hs : s∈n.primeFactors := by simp [FE]
  refine ⟨[pp p hp,pp q hq,pp r hr,pp s hs],rfl,?_,?_,?_⟩
  · simpa [pp,ordpq,ordqr,ordrs,ordpq.trans ordqr,ordqr.trans ordrs,(ordpq.trans ordqr).trans ordrs]
  · have eqn := Nat.prod_primeFactors_pow_factorization nz
    rw [FE] at eqn
    simpa [productN,PrimePower.value,pp,ne1,ne2,ne3,ne4,ne5,ne6,mul_assoc] using eqn.symm
  · have eqn := (count_prod n nz).symm
    rw [FE] at eqn
    simpa [productA,PrimePower.value,PrimePower.count,pp,ne1,ne2,ne3,ne4,ne5,ne6,mul_assoc] using eqn
end OrdowskiMixed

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

namespace OrdowskiMixed

def orbitLimit (k : ℕ) : ℕ := 2^(OrdowskiFamily.sizeBits k+1)

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit k → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiMixed

namespace OrdowskiMixed

structure Packet where
  u : ℕ
  v : ℕ
  rays : List (ℕ×ℕ)
  seeds : List (ℕ×ℕ)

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
  decide (orbitLimit k<(leap k 14 u v (blocks*width) z).2)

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
  change orbitLimit k<(leap k 14 u v (blocks*width) z).2 at big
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
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit k) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiFour.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit k →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiMixed

open OeisA224 OrdowskiThree OrdowskiFamily
namespace OrdowskiMixed

theorem finish (complete : ∀ k,16<k → k<256 → IsSquare k ∨ NoPoint k) :
    OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n k odd card _ kl ku eqn
  obtain ⟨l,four,ord,nv,av⟩ := four_list odd card
  have cnt := positive_count l
  have eqL : (productN l)^2=k*productA l*(productA l-1)+1 := by rwa [nv,av]
  have big := (list_bounds (B:=3) l (fun t _ => t.lower)).2.2
  rw [four,nv] at big
  change 81≤n at big
  have bp : 0<a n := av ▸ cnt
  have ns : ¬IsSquare k := by
    rintro ⟨t,ht⟩
    exact OMA.RoughSquares.impossible_square (by omega : 0<n) bp
      (by simpa only [pow_two] using ht.symm) (by omega : 4<k) (by omega)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eqn)
  have limit := dynamic_size l four kl ku ns cnt eqL
  rw [nv] at limit
  have bn : a n≤n := by
    by_contra! less
    have le := Nat.pow_le_pow_left (show n≤a n-1 by omega) 2
    have mid := Nat.mul_le_mul (show a n-1≤a n by omega) (le_refl (a n-1))
    have more := Nat.le_mul_of_pos_left (a n*(a n-1)) (show 0<k by omega)
    nlinarith only [eqn,le,mid,more]
  have ymax : 2*a n-1≤orbitLimit k :=
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ bn)).trans
      ((Nat.mul_le_mul_left 2 limit).trans_eq (pow_succ' (2:ℕ) (sizeBits k)).symm)
  have norm : (2*n)^2+k=k*(2*a n-1)^2+4 := by
    zify [show 1≤a n by omega,show 1≤2*a n by omega] at eqn ⊢
    linear_combination 4*eqn
  obtain sq|points := complete k kl ku
  · exact ns sq
  have passed := points (2*n) (2*a n-1) (by omega) (by omega) ymax norm
  have parity : 2*n%4=2 := by obtain ⟨j,h⟩ := odd; omega
  have yp : (2*a n-1)%2=1 := by omega
  have pass : screen n (a n)=true := by simpa [point,parity,yp,show 2*a n-1+1=2*a n by omega] using passed
  have fail := screen_false l four ord
  rw [nv,av,pass] at fail
  exact Bool.false_ne_true fail.symm
end OrdowskiMixed

namespace OrdowskiMixed

private def pack17 : Packet := ⟨33,8,[(33,8), (268,65)],[(2,1), (70,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed17v0 : AllGood 17 33 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed17v1 : AllGood 17 33 8 (70,17) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done17 : IsSquare 17 ∨ NoPoint 17 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack17 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (70,17)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed17v0
  · exact seed17v1)


private def pack18 : Packet := ⟨17,4,[(17,4), (140,33)],[(2,1), (38,9)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed18v0 : AllGood 18 17 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed18v1 : AllGood 18 17 4 (38,9) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done18 : IsSquare 18 ∨ NoPoint 18 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack18 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (38,9)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed18v0
  · exact seed18v1)


private def pack19 : Packet := ⟨170,39,[(9,2), (13,3), (48,11), (61,14), (170,39), (1421,326)],[(2,1), (17,4), (74,17), (401,92)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v0 : AllGood 19 170 39 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v1 : AllGood 19 170 39 (17,4) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v2 : AllGood 19 170 39 (74,17) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed19v3 : AllGood 19 170 39 (401,92) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done19 : IsSquare 19 ∨ NoPoint 19 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack19 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (17,4), (74,17), (401,92)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed19v0
  · exact seed19v1
  · exact seed19v2
  · exact seed19v3)


private def pack20 : Packet := ⟨9,2,[(9,2), (76,17)],[(2,1), (8,2), (22,5)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v0 : AllGood 20 9 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v1 : AllGood 20 9 2 (8,2) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed20v2 : AllGood 20 9 2 (22,5) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done20 : IsSquare 20 ∨ NoPoint 20 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack20 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8,2), (22,5)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed20v0
  · exact seed20v1
  · exact seed20v2)


private def pack21 : Packet := ⟨55,12,[(5,1), (9,2), (23,5), (32,7), (55,12), (472,103)],[(2,1), (142,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed21v0 : AllGood 21 55 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed21v1 : AllGood 21 55 12 (142,31) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done21 : IsSquare 21 ∨ NoPoint 21 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack21 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (142,31)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed21v0
  · exact seed21v1)


private def pack22 : Packet := ⟨197,42,[(5,1), (14,3), (61,13), (136,29), (197,42), (1712,365)],[(2,1), (42,9), (530,113)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v0 : AllGood 22 197 42 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v1 : AllGood 22 197 42 (42,9) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed22v2 : AllGood 22 197 42 (530,113) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done22 : IsSquare 22 ∨ NoPoint 22 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack22 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (42,9), (530,113)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed22v0
  · exact seed22v1
  · exact seed22v2)


private def pack23 : Packet := ⟨24,5,[(5,1), (19,4), (24,5), (211,44)],[(2,1), (67,14)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed23v0 : AllGood 23 24 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed23v1 : AllGood 23 24 5 (67,14) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done23 : IsSquare 23 ∨ NoPoint 23 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack23 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (67,14)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed23v0
  · exact seed23v1)


private def pack24 : Packet := ⟨5,1,[(5,1), (44,9)],[(2,1), (14,3)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed24v0 : AllGood 24 5 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed24v1 : AllGood 24 5 1 (14,3) := by
  apply block_cover (width:=48) (blocks:=0) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done24 : IsSquare 24 ∨ NoPoint 24 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack24 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14,3)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed24v0
  · exact seed24v1)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done25 : IsSquare 25 ∨ NoPoint 25 := Or.inl ⟨5,by decide⟩


private def pack26 : Packet := ⟨51,10,[(51,10), (515,101)],[(2,1), (158,31)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v0 : AllGood 26 51 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed26v1 : AllGood 26 51 10 (158,31) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed27v1 : AllGood 27 26 5 (83,16) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v1 : AllGood 28 127 24 (26,5) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v2 : AllGood 28 127 24 (58,11) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed28v3 : AllGood 28 127 24 (418,79) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked17 (k : ℕ) (lo : 17≤k) (hi : k<29) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done17
  · exact done18
  · exact done19
  · exact done20
  · exact done21
  · exact done22
  · exact done23
  · exact done24
  · exact done25
  · exact done26
  · exact done27
  · exact done28

private def pack29 : Packet := ⟨9801,1820,[(11,2), (16,3), (27,5), (70,13), (727,135), (1524,283), (2251,418), (3775,701), (9801,1820), (101785,18901)],[(2,1), (350,65), (33178,6161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v0 : AllGood 29 9801 1820 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v1 : AllGood 29 9801 1820 (350,65) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed29v2 : AllGood 29 9801 1820 (33178,6161) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed30v1 : AllGood 30 11 2 (38,7) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v1 : AllGood 31 1520 273 (33,6) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v2 : AllGood 31 1520 273 (618,111) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed31v3 : AllGood 31 1520 273 (5423,974) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v1 : AllGood 32 17 3 (10,2) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v2 : AllGood 32 17 3 (22,4) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed32v3 : AllGood 32 17 3 (62,11) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed33v1 : AllGood 33 23 4 (86,15) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed34v1 : AllGood 34 35 6 (134,23) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed35v1 : AllGood 35 6 1 (23,4) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed37v1 : AllGood 37 73 12 (298,49) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack38 : Packet := ⟨37,6,[(37,6), (450,73)],[(2,1), (154,25)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v0 : AllGood 38 37 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed38v1 : AllGood 38 37 6 (154,25) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v1 : AllGood 39 25 4 (11,2) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v2 : AllGood 39 25 4 (37,6) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed39v3 : AllGood 39 25 4 (106,17) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v1 : AllGood 40 19 3 (18,3) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed40v2 : AllGood 40 19 3 (82,13) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked29 (k : ℕ) (lo : 29≤k) (hi : k<41) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37
  · exact done38
  · exact done39
  · exact done40

private def pack41 : Packet := ⟨2049,320,[(13,2), (32,5), (397,62), (826,129), (2049,320), (25414,3969)],[(2,1), (9022,1409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v0 : AllGood 41 2049 320 (2,1) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed41v1 : AllGood 41 2049 320 (9022,1409) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed42v1 : AllGood 42 13 2 (58,9) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v1 : AllGood 43 3482 531 (131,20) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v2 : AllGood 43 3482 531 (518,79) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed43v3 : AllGood 43 3482 531 (15869,2420) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v1 : AllGood 44 199 30 (46,7) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v2 : AllGood 44 199 30 (86,13) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed44v3 : AllGood 44 199 30 (922,139) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed45v1 : AllGood 45 161 24 (758,113) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v1 : AllGood 46 24335 3588 (278,41) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v2 : AllGood 46 24335 3588 (1838,271) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed46v3 : AllGood 46 24335 3588 (116378,17159) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed47v1 : AllGood 47 48 7 (233,34) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed48v1 : AllGood 48 7 1 (34,5) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack50 : Packet := ⟨99,14,[(99,14), (1393,197)],[(2,1), (502,71)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v0 : AllGood 50 99 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed50v1 : AllGood 50 99 14 (502,71) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed51v1 : AllGood 51 50 7 (257,36) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v1 : AllGood 52 649 90 (28,4) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v2 : AllGood 52 649 90 (50,7) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v3 : AllGood 52 649 90 (310,43) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v4 : AllGood 52 649 90 (548,76) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed52v5 : AllGood 52 649 90 (3382,469) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked41 (k : ℕ) (lo : 41≤k) (hi : k<53) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49
  · exact done50
  · exact done51
  · exact done52

private def pack53 : Packet := ⟨66249,9100,[(22,3), (29,4), (51,7), (182,25), (2599,357), (7979,1096), (10578,1453), (18557,2549), (66249,9100), (946043,129949)],[(2,1), (1274,175), (349802,48049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v0 : AllGood 53 66249 9100 (2,1) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v1 : AllGood 53 66249 9100 (1274,175) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed53v2 : AllGood 53 66249 9100 (349802,48049) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v1 : AllGood 54 485 66 (110,15) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed54v2 : AllGood 54 485 66 (2594,353) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v1 : AllGood 55 89 12 (13,2) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v2 : AllGood 55 89 12 (163,22) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed55v3 : AllGood 55 89 12 (482,65) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed56v1 : AllGood 56 15 2 (82,11) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed57v1 : AllGood 57 151 20 (838,111) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v1 : AllGood 58 19603 2574 (114,15) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v2 : AllGood 58 19603 2574 (4638,609) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed58v3 : AllGood 58 19603 2574 (110086,14455) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v1 : AllGood 59 530 69 (61,8) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v2 : AllGood 59 530 69 (238,31) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed59v3 : AllGood 59 530 69 (3011,392) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v1 : AllGood 60 31 4 (22,3) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v2 : AllGood 60 31 4 (38,5) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed60v3 : AllGood 60 31 4 (178,23) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v1 : AllGood 61 1766319049 226153980 (242,31) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v2 : AllGood 61 1766319049 226153980 (207966322,26627359) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed61v3 : AllGood 61 1766319049 226153980 (10262754682,1314011089) := by
  apply block_cover (width:=48) (blocks:=1) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack62 : Packet := ⟨63,8,[(8,1), (55,7), (63,8), (937,119)],[(2,1), (370,47)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v0 : AllGood 62 63 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed62v1 : AllGood 62 63 8 (370,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed63v1 : AllGood 63 8 1 (47,6) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked53 (k : ℕ) (lo : 53≤k) (hi : k<65) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done53
  · exact done54
  · exact done55
  · exact done56
  · exact done57
  · exact done58
  · exact done59
  · exact done60
  · exact done61
  · exact done62
  · exact done63
  · exact done64

private def pack65 : Packet := ⟨129,16,[(129,16), (2072,257)],[(2,1), (782,97)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v0 : AllGood 65 129 16 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed65v1 : AllGood 65 129 16 (782,97) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed66v1 : AllGood 66 65 8 (398,49) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v1 : AllGood 67 48842 5967 (65,8) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v2 : AllGood 67 48842 5967 (270,33) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v3 : AllGood 67 48842 5967 (5697,696) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v4 : AllGood 67 48842 5967 (23582,2881) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed67v5 : AllGood 67 48842 5967 (302105,36908) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v1 : AllGood 68 33 4 (32,4) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed68v2 : AllGood 68 33 4 (206,25) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v1 : AllGood 69 7775 936 (274,33) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v2 : AllGood 69 7775 936 (922,111) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed69v3 : AllGood 69 7775 936 (49034,5903) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v1 : AllGood 70 251 30 (58,7) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v2 : AllGood 70 251 30 (142,17) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed70v3 : AllGood 70 251 30 (1598,191) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed71v1 : AllGood 71 3480 413 (22363,2654) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed72v1 : AllGood 72 17 2 (110,13) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v1 : AllGood 73 2281249 267000 (2042,239) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v2 : AllGood 73 2281249 267000 (38542,4511) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed73v3 : AllGood 73 2281249 267000 (14928502,1747249) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack74 : Packet := ⟨3699,430,[(9,1), (17,2), (26,3), (43,5), (714,83), (757,88), (1471,171), (2228,259), (3699,430), (61412,7139)],[(2,1), (146,17), (886,103), (24422,2839)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v0 : AllGood 74 3699 430 (2,1) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v1 : AllGood 74 3699 430 (146,17) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v2 : AllGood 74 3699 430 (886,103) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed74v3 : AllGood 74 3699 430 (24422,2839) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed75v1 : AllGood 75 26 3 (173,20) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v1 : AllGood 76 57799 6630 (78,9) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v2 : AllGood 76 57799 6630 (1142,131) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v3 : AllGood 76 57799 6630 (1822,209) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v4 : AllGood 76 57799 6630 (26598,3051) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed76v5 : AllGood 76 57799 6630 (388282,44539) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked65 (k : ℕ) (lo : 65≤k) (hi : k<77) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done65
  · exact done66
  · exact done67
  · exact done68
  · exact done69
  · exact done70
  · exact done71
  · exact done72
  · exact done73
  · exact done74
  · exact done75
  · exact done76

private def pack77 : Packet := ⟨351,40,[(9,1), (35,4), (79,9), (272,31), (351,40), (5888,671)],[(2,1), (2378,271)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v0 : AllGood 77 351 40 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed77v1 : AllGood 77 351 40 (2378,271) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed78v1 : AllGood 78 53 6 (362,41) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed79v1 : AllGood 79 80 9 (551,62) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed80v1 : AllGood 80 9 1 (62,7) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed82v1 : AllGood 82 163 18 (1150,127) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed83v1 : AllGood 83 82 9 (583,64) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v1 : AllGood 84 55 6 (16,2) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v2 : AllGood 84 55 6 (26,3) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v3 : AllGood 84 55 6 (82,9) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v4 : AllGood 84 55 6 (128,14) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed84v5 : AllGood 84 55 6 (394,43) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v1 : AllGood 85 285769 30996 (138,15) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v2 : AllGood 85 285769 30996 (3402,369) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v3 : AllGood 85 285769 30996 (83778,9087) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed85v4 : AllGood 85 285769 30996 (2063122,223777) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack86 : Packet := ⟨10405,1122,[(28,3), (37,4), (65,7), (102,11), (881,95), (983,106), (1864,201), (2847,307), (10405,1122), (190137,20503)],[(2,1), (75682,8161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v0 : AllGood 86 10405 1122 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed86v1 : AllGood 86 10405 1122 (75682,8161) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed87v1 : AllGood 87 28 3 (205,22) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v1 : AllGood 88 197 21 (46,5) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v2 : AllGood 88 197 21 (178,19) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed88v3 : AllGood 88 197 21 (1454,155) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked77 (k : ℕ) (lo : 77≤k) (hi : k<89) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done77
  · exact done78
  · exact done79
  · exact done80
  · exact done81
  · exact done82
  · exact done83
  · exact done84
  · exact done85
  · exact done86
  · exact done87
  · exact done88

private def pack89 : Packet := ⟨500001,53000,[(19,2), (66,7), (217,23), (500,53), (9217,977), (18934,2007), (66019,6998), (216991,23001), (500001,53000), (9217009,977001)],[(2,1), (1066,113), (19934,2113), (3716998,394001)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v0 : AllGood 89 500001 53000 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v1 : AllGood 89 500001 53000 (1066,113) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v2 : AllGood 89 500001 53000 (19934,2113) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed89v3 : AllGood 89 500001 53000 (3716998,394001) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed90v1 : AllGood 90 19 2 (142,15) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v1 : AllGood 91 1574 165 (37,4) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v2 : AllGood 91 1574 165 (1822,191) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed91v3 : AllGood 91 1574 165 (11867,1244) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v1 : AllGood 92 1151 120 (182,19) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v2 : AllGood 92 1151 120 (278,29) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed92v3 : AllGood 92 1151 120 (8738,911) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed93v1 : AllGood 93 12151 1260 (92878,9631) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v1 : AllGood 94 2143295 221064 (378,39) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v2 : AllGood 94 2143295 221064 (3946,407) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v3 : AllGood 94 2143295 221064 (24442,2521) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v4 : AllGood 94 2143295 221064 (255114,26313) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed94v5 : AllGood 94 2143295 221064 (16493426,1701167) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v1 : AllGood 95 39 4 (17,2) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v2 : AllGood 95 39 4 (97,10) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed95v3 : AllGood 95 39 4 (302,31) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v1 : AllGood 96 49 5 (38,4) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v2 : AllGood 96 49 5 (58,6) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed96v3 : AllGood 96 49 5 (382,39) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v1 : AllGood 97 62809633 6377352 (778,79) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v2 : AllGood 97 62809633 6377352 (3753902,381151) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed97v3 : AllGood 97 62809633 6377352 (492983878,50054929) := by
  apply block_cover (width:=48) (blocks:=3) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack98 : Packet := ⟨99,10,[(10,1), (89,9), (99,10), (1871,189)],[(2,1), (782,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v0 : AllGood 98 99 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed98v1 : AllGood 98 99 10 (782,79) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed99v1 : AllGood 99 10 1 (79,8) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked89 (k : ℕ) (lo : 89≤k) (hi : k<101) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done89
  · exact done90
  · exact done91
  · exact done92
  · exact done93
  · exact done94
  · exact done95
  · exact done96
  · exact done97
  · exact done98
  · exact done99
  · exact done100

private def pack101 : Packet := ⟨201,20,[(201,20), (4030,401)],[(2,1), (1618,161)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v0 : AllGood 101 201 20 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed101v1 : AllGood 101 201 20 (1618,161) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v1 : AllGood 102 101 10 (70,7) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed102v2 : AllGood 102 101 10 (818,81) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v1 : AllGood 103 227528 22419 (101,10) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v2 : AllGood 103 227528 22419 (822,81) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v3 : AllGood 103 227528 22419 (13701,1350) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v4 : AllGood 103 227528 22419 (111242,10961) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed103v5 : AllGood 103 227528 22419 (1854101,182690) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v1 : AllGood 104 51 5 (50,5) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed104v2 : AllGood 104 51 5 (418,41) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed105v1 : AllGood 105 41 4 (338,33) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v1 : AllGood 106 32080051 3115890 (422,41) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v2 : AllGood 106 32080051 3115890 (3876418,376511) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed106v3 : AllGood 106 32080051 3115890 (266124238,25848271) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed107v1 : AllGood 107 962 93 (8027,776) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v1 : AllGood 108 1351 130 (218,21) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v2 : AllGood 108 1351 130 (322,31) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed108v3 : AllGood 108 1351 130 (11338,1091) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v1 : AllGood 109 158070671986249 15140424455100 (2182,209) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v2 : AllGood 109 158070671986249 15140424455100 (31394,3007) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v3 : AllGood 109 158070671986249 15140424455100 (11012926,1054847) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v4 : AllGood 109 158070671986249 15140424455100 (753542726,72176303) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v5 : AllGood 109 158070671986249 15140424455100 (264340640194,25319241343) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v6 : AllGood 109 158070671986249 15140424455100 (3803237637782,364284097841) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed109v7 : AllGood 109 158070671986249 15140424455100 (1334164921633402,127789823076049) := by
  apply block_cover (width:=48) (blocks:=2) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack110 : Packet := ⟨21,2,[(21,2), (430,41)],[(2,1), (178,17)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v0 : AllGood 110 21 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed110v1 : AllGood 110 21 2 (178,17) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed111v1 : AllGood 111 295 28 (2518,239) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v1 : AllGood 112 127 12 (30,3) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v2 : AllGood 112 127 12 (222,21) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed112v3 : AllGood 112 127 12 (1090,103) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked101 (k : ℕ) (lo : 101≤k) (hi : k<113) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done101
  · exact done102
  · exact done103
  · exact done104
  · exact done105
  · exact done106
  · exact done107
  · exact done108
  · exact done109
  · exact done110
  · exact done111
  · exact done112

private def pack113 : Packet := ⟨1204353,113296,[(11,1), (21,2), (32,3), (85,8), (202,19), (287,27), (489,46), (776,73), (16009,1506), (16785,1579), (32794,3085), (49579,4664), (131952,12413), (313483,29490), (445435,41903), (758918,71393), (1204353,113296), (24845978,2337313)],[(2,1), (10393742,977761)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v0 : AllGood 113 1204353 113296 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed113v1 : AllGood 113 1204353 113296 (10393742,977761) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v1 : AllGood 114 1025 96 (74,7) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v2 : AllGood 114 1025 96 (758,71) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed114v3 : AllGood 114 1025 96 (8894,833) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v1 : AllGood 115 1126 105 (182,17) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v2 : AllGood 115 1126 105 (343,32) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed115v3 : AllGood 115 1126 105 (9823,916) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v1 : AllGood 116 9801 910 (118,11) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v2 : AllGood 116 9801 910 (172,16) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v3 : AllGood 116 9801 910 (3188,296) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v4 : AllGood 116 9801 910 (4642,431) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed116v5 : AllGood 116 9801 910 (85958,7981) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed117v1 : AllGood 117 649 60 (5722,529) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v1 : AllGood 118 306917 28254 (706,65) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v2 : AllGood 118 306917 28254 (24778,2281) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed118v3 : AllGood 118 306917 28254 (2720138,250409) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v1 : AllGood 119 120 11 (19,2) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v2 : AllGood 119 120 11 (338,31) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed119v3 : AllGood 119 120 11 (1069,98) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed120v1 : AllGood 120 11 1 (98,9) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack122 : Packet := ⟨243,22,[(243,22), (5357,485)],[(2,1), (2198,199)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed122v0 : AllGood 122 243 22 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed122v1 : AllGood 122 243 22 (2198,199) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v1 : AllGood 123 122 11 (43,4) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v2 : AllGood 123 122 11 (166,15) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed123v3 : AllGood 123 122 11 (1109,100) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v1 : AllGood 124 4620799 414960 (122,11) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v2 : AllGood 124 4620799 414960 (746,67) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v3 : AllGood 124 4620799 414960 (13886,1247) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v4 : AllGood 124 4620799 414960 (19966,1793) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v5 : AllGood 124 4620799 414960 (371626,33373) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v6 : AllGood 124 4620799 414960 (2267962,203669) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed124v7 : AllGood 124 4620799 414960 (42213442,3790879) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked113 (k : ℕ) (lo : 113≤k) (hi : k<125) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done113
  · exact done114
  · exact done115
  · exact done116
  · exact done117
  · exact done118
  · exact done119
  · exact done120
  · exact done121
  · exact done122
  · exact done123
  · exact done124

private def pack125 : Packet := ⟨930249,83204,[(56,5), (67,6), (123,11), (682,61), (15127,1353), (76317,6826), (91444,8179), (167761,15005), (930249,83204), (20633239,1845493)],[(2,1), (7502,671), (8540002,763841)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v0 : AllGood 125 930249 83204 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v1 : AllGood 125 930249 83204 (7502,671) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed125v2 : AllGood 125 930249 83204 (8540002,763841) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed126v1 : AllGood 126 449 40 (4142,369) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v1 : AllGood 127 4730624 419775 (383,34) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v2 : AllGood 127 4730624 419775 (759458,67391) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed127v3 : AllGood 127 4730624 419775 (43850177,3891074) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v1 : AllGood 128 577 51 (158,14) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v2 : AllGood 128 577 51 (226,20) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed128v3 : AllGood 128 577 51 (5374,475) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v1 : AllGood 129 16855 1484 (170,15) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v2 : AllGood 129 16855 1484 (6190,545) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed129v3 : AllGood 129 16855 1484 (157726,13887) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v1 : AllGood 130 6499 570 (102,9) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v2 : AllGood 130 6499 570 (262,23) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v3 : AllGood 130 6499 570 (1562,137) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v4 : AllGood 130 6499 570 (4002,351) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed130v5 : AllGood 130 6499 570 (61102,5359) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed131v1 : AllGood 131 10610 927 (100217,8756) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v1 : AllGood 132 23 2 (20,2) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v2 : AllGood 132 23 2 (68,6) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed132v3 : AllGood 132 23 2 (218,19) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v1 : AllGood 133 2588599 224460 (4786,415) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v2 : AllGood 133 2588599 224460 (34886,3025) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed133v3 : AllGood 133 2588599 224460 (24675982,2139679) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack134 : Packet := ⟨145925,12606,[(12,1), (23,2), (58,5), (81,7), (301,26), (382,33), (4121,356), (4503,389), (17630,1523), (22133,1912), (61896,5347), (84029,7259), (145925,12606), (3294379,284591)],[(2,1), (266,23), (35642,3079), (1397354,120713)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v0 : AllGood 134 145925 12606 (2,1) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v1 : AllGood 134 145925 12606 (266,23) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v2 : AllGood 134 145925 12606 (35642,3079) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed134v3 : AllGood 134 145925 12606 (1397354,120713) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed135v1 : AllGood 135 244 21 (2347,202) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed136v1 : AllGood 136 35 3 (338,29) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked125 (k : ℕ) (lo : 125≤k) (hi : k<137) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done125
  · exact done126
  · exact done127
  · exact done128
  · exact done129
  · exact done130
  · exact done131
  · exact done132
  · exact done133
  · exact done134
  · exact done135
  · exact done136

private def pack137 : Packet := ⟨6083073,519712,[(12,1), (35,3), (82,7), (117,10), (199,17), (515,44), (1229,105), (1744,149), (39597,3383), (41341,3532), (122279,10447), (285899,24426), (408178,34873), (694077,59299), (1796332,153471), (4286741,366241), (6083073,519712), (138114347,11799905)],[(2,1), (550,47), (735418,62831), (59034398,5043649)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v0 : AllGood 137 6083073 519712 (2,1) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v1 : AllGood 137 6083073 519712 (550,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v2 : AllGood 137 6083073 519712 (735418,62831) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed137v3 : AllGood 137 6083073 519712 (59034398,5043649) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed138v1 : AllGood 138 47 4 (458,39) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v1 : AllGood 139 77563250 6578829 (141,12) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v2 : AllGood 139 77563250 6578829 (554,47) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v3 : AllGood 139 77563250 6578829 (15987,1356) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v4 : AllGood 139 77563250 6578829 (327486,27777) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v5 : AllGood 139 77563250 6578829 (9449357,801484) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v6 : AllGood 139 77563250 6578829 (37068522,3144111) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed139v7 : AllGood 139 77563250 6578829 (759330731,64405592) := by
  apply block_cover (width:=48) (blocks:=4) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v1 : AllGood 140 71 6 (58,5) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v2 : AllGood 140 71 6 (82,7) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed140v3 : AllGood 140 71 6 (698,59) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed141v1 : AllGood 141 95 8 (938,79) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed142v1 : AllGood 142 143 12 (1418,119) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed143v1 : AllGood 143 12 1 (119,10) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed145v1 : AllGood 145 289 24 (2902,241) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack146 : Packet := ⟨145,12,[(145,12), (3492,289)],[(2,1), (1462,121)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v0 : AllGood 146 145 12 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed146v1 : AllGood 146 145 12 (1462,121) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v1 : AllGood 147 97 8 (47,4) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v2 : AllGood 147 97 8 (145,12) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed147v3 : AllGood 147 97 8 (982,81) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v1 : AllGood 148 73 6 (72,6) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed148v2 : AllGood 148 73 6 (742,61) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked137 (k : ℕ) (lo : 137≤k) (hi : k<149) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done137
  · exact done138
  · exact done139
  · exact done140
  · exact done141
  · exact done142
  · exact done143
  · exact done144
  · exact done145
  · exact done146
  · exact done147
  · exact done148

private def pack149 : Packet := ⟨25801741449,2113761020,[(49,4), (61,5), (354,29), (1123,92), (3723,305), (19738,1617), (23461,1922), (113582,9305), (2749429,225242), (11111298,910273), (13860727,1135515), (80414933,6587848), (255105526,20899059), (845731511,69285025), (4483763081,367324184), (5329494592,436609209), (25801741449,2113761020), (624571289368,51166873689)],[(2,1), (598,49), (3127820518,256241041), (263346909082,21574219409)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v0 : AllGood 149 25801741449 2113761020 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v1 : AllGood 149 25801741449 2113761020 (598,49) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v2 : AllGood 149 25801741449 2113761020 (3127820518,256241041) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed149v3 : AllGood 149 25801741449 2113761020 (263346909082,21574219409) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed150v1 : AllGood 150 49 4 (502,41) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v1 : AllGood 151 1728148040 140634693 (602,49) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v2 : AllGood 151 1728148040 140634693 (50738,4129) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v3 : AllGood 151 1728148040 140634693 (2503427,203726) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v4 : AllGood 151 1728148040 140634693 (210973427,17168774) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed151v5 : AllGood 151 1728148040 140634693 (17779542563,1446878654) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed152v1 : AllGood 152 37 3 (382,31) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed153v1 : AllGood 153 2177 176 (22574,1825) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v1 : AllGood 154 21295 1716 (86,7) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v2 : AllGood 154 21295 1716 (310,25) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v3 : AllGood 154 21295 1716 (5150,415) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v4 : AllGood 154 21295 1716 (18478,1489) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed154v5 : AllGood 154 21295 1716 (221674,17863) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed155v1 : AllGood 155 249 20 (2602,209) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed156v1 : AllGood 156 25 2 (262,21) := by
  apply block_cover (width:=48) (blocks:=43) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v1 : AllGood 157 46698728731849 3726964292220 (4398,351) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v2 : AllGood 157 46698728731849 3726964292220 (3673798,293201) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v3 : AllGood 157 46698728731849 3726964292220 (972414038,77607089) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v4 : AllGood 157 46698728731849 3726964292220 (812288695638,64827695439) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed157v5 : AllGood 157 46698728731849 3726964292220 (491735936414842,39244800147409) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack158 : Packet := ⟨7743,616,[(13,1), (25,2), (88,7), (1081,86), (3331,265), (4412,351), (7743,616), (190244,15135)],[(2,1), (314,25), (1898,151), (81842,6511)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v0 : AllGood 158 7743 616 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v1 : AllGood 158 7743 616 (314,25) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v2 : AllGood 158 7743 616 (1898,151) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed158v3 : AllGood 158 7743 616 (81842,6511) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v1 : AllGood 159 1324 105 (214,17) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v2 : AllGood 159 1324 105 (479,38) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed159v3 : AllGood 159 1324 105 (14047,1114) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v1 : AllGood 160 721 57 (22,2) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v2 : AllGood 160 721 57 (62,5) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v3 : AllGood 160 721 57 (202,16) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v4 : AllGood 160 721 57 (278,22) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v5 : AllGood 160 721 57 (898,71) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v6 : AllGood 160 721 57 (2378,188) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed160v7 : AllGood 160 721 57 (7678,607) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked149 (k : ℕ) (lo : 149≤k) (hi : k<161) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done149
  · exact done150
  · exact done151
  · exact done152
  · exact done153
  · exact done154
  · exact done155
  · exact done156
  · exact done157
  · exact done158
  · exact done159
  · exact done160

private def pack161 : Packet := ⟨11775,928,[(13,1), (38,3), (165,13), (203,16), (571,45), (774,61), (3667,289), (8108,639), (11775,928), (290708,22911)],[(2,1), (125858,9919)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v0 : AllGood 161 11775 928 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed161v1 : AllGood 161 11775 928 (125858,9919) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed162v1 : AllGood 162 19601 1540 (210278,16521) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v1 : AllGood 163 64080026 5019135 (817,64) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v2 : AllGood 163 64080026 5019135 (6235078,488369) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed163v3 : AllGood 163 64080026 5019135 (689958953,54041756) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v1 : AllGood 164 2049 160 (166,13) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v2 : AllGood 164 2049 160 (986,77) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed164v3 : AllGood 164 2049 160 (22142,1729) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v1 : AllGood 165 1079 84 (218,17) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v2 : AllGood 165 1079 84 (398,31) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed165v3 : AllGood 165 1079 84 (11702,911) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v1 : AllGood 166 1700902565 132015642 (1662,129) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v2 : AllGood 166 1700902565 132015642 (371178,28809) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v3 : AllGood 166 1700902565 132015642 (82894758,6433881) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed166v4 : AllGood 166 1700902565 132015642 (18512791442,1436871281) := by
  apply block_cover (width:=48) (blocks:=9) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed167v1 : AllGood 167 168 13 (1835,142) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=55) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed168v1 : AllGood 168 13 1 (142,11) := by
  apply block_cover (width:=48) (blocks:=55) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack170 : Packet := ⟨339,26,[(339,26), (8827,677)],[(2,1), (3742,287)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v0 : AllGood 170 339 26 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed170v1 : AllGood 170 339 26 (3742,287) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed171v1 : AllGood 171 170 13 (1883,144) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v1 : AllGood 172 24248647 1848942 (170,13) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v2 : AllGood 172 24248647 1848942 (1718,131) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v3 : AllGood 172 24248647 1848942 (38702,2951) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v4 : AllGood 172 24248647 1848942 (52630,4013) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v5 : AllGood 172 24248647 1848942 (1185598,90401) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v6 : AllGood 172 24248647 1848942 (11964322,912271) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed172v7 : AllGood 172 24248647 1848942 (269520730,20550763) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked161 (k : ℕ) (lo : 161≤k) (hi : k<173) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done161
  · exact done162
  · exact done163
  · exact done164
  · exact done165
  · exact done166
  · exact done167
  · exact done168
  · exact done169
  · exact done170
  · exact done171
  · exact done172

private def pack173 : Packet := ⟨2499849,190060,[(79,6), (92,7), (171,13), (1118,85), (29239,2223), (176552,13423), (205791,15646), (382343,29069), (2499849,190060), (65378417,4970629)],[(2,1), (14534,1105), (27880682,2119729)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v0 : AllGood 173 2499849 190060 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v1 : AllGood 173 2499849 190060 (14534,1105) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed173v2 : AllGood 173 2499849 190060 (27880682,2119729) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v1 : AllGood 174 1451 110 (118,9) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v2 : AllGood 174 1451 110 (1042,79) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed174v3 : AllGood 174 1451 110 (16238,1231) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v1 : AllGood 175 2024 153 (23,2) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v2 : AllGood 175 2024 153 (198,15) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v3 : AllGood 175 2024 153 (873,66) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v4 : AllGood 175 2024 153 (6998,529) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed175v5 : AllGood 175 2024 153 (22727,1718) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed176v1 : AllGood 176 199 15 (2242,169) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed177v1 : AllGood 177 62423 4692 (705638,53039) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed178v1 : AllGood 178 1601 120 (18158,1361) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v1 : AllGood 179 4190210 313191 (535,40) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v2 : AllGood 179 4190210 313191 (9847,736) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v3 : AllGood 179 4190210 313191 (37234,2783) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v4 : AllGood 179 4190210 313191 (685210,51215) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed179v5 : AllGood 179 4190210 313191 (47680769,3563828) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v1 : AllGood 180 161 12 (38,3) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v2 : AllGood 180 161 12 (52,4) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v3 : AllGood 180 161 12 (268,20) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v4 : AllGood 180 161 12 (362,27) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed180v5 : AllGood 180 161 12 (1838,137) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v1 : AllGood 181 2469645423824185801 183567298683461940 (167242,12431) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v2 : AllGood 181 2469645423824185801 183567298683461940 (1306870401350498,97138911922751) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed181v3 : AllGood 181 2469645423824185801 183567298683461940 (28286390214058239538,2102510826457261921) := by
  apply block_cover (width:=48) (blocks:=5) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack182 : Packet := ⟨27,2,[(27,2), (715,53)],[(2,1), (310,23)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v0 : AllGood 182 27 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed182v1 : AllGood 182 27 2 (310,23) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed183v1 : AllGood 183 487 36 (5614,415) := by
  apply block_cover (width:=48) (blocks:=26) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v1 : AllGood 184 24335 1794 (94,7) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v2 : AllGood 184 24335 1794 (366,27) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v3 : AllGood 184 24335 1794 (5982,441) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v4 : AllGood 184 24335 1794 (23182,1709) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed184v5 : AllGood 184 24335 1794 (281426,20747) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked173 (k : ℕ) (lo : 173≤k) (hi : k<185) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done173
  · exact done174
  · exact done175
  · exact done176
  · exact done177
  · exact done178
  · exact done179
  · exact done180
  · exact done181
  · exact done182
  · exact done183
  · exact done184

private def pack185 : Packet := ⟨9249,680,[(14,1), (27,2), (41,3), (68,5), (1809,133), (1877,138), (3686,271), (5563,409), (9249,680), (246037,18089)],[(2,1), (107302,7889)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v0 : AllGood 185 9249 680 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed185v1 : AllGood 185 9249 680 (107302,7889) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v1 : AllGood 186 7501 550 (122,9) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v2 : AllGood 186 7501 550 (5578,409) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed186v3 : AllGood 186 7501 550 (87298,6401) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v1 : AllGood 187 1682 123 (53,4) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v2 : AllGood 187 1682 123 (2858,209) := by
  apply block_cover (width:=48) (blocks:=23) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed187v3 : AllGood 187 1682 123 (19637,1436) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v1 : AllGood 188 4607 336 (562,41) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v2 : AllGood 188 4607 336 (754,55) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed188v3 : AllGood 188 4607 336 (53954,3935) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed189v1 : AllGood 189 55 4 (646,47) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v1 : AllGood 190 52021 3774 (758,55) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v2 : AllGood 190 52021 3774 (6382,463) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed190v3 : AllGood 190 52021 3774 (613018,44473) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v1 : AllGood 191 8994000 650783 (193,14) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v2 : AllGood 191 8994000 650783 (4351742,314881) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed191v3 : AllGood 191 8994000 650783 (106311553,7692434) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v1 : AllGood 192 97 7 (82,6) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v2 : AllGood 192 97 7 (110,8) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed192v3 : AllGood 192 97 7 (1150,83) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v1 : AllGood 193 6224323426849 448036604040 (1542,111) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v2 : AllGood 193 6224323426849 448036604040 (399894,28785) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v3 : AllGood 193 6224323426849 448036604040 (5671882,408271) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v4 : AllGood 193 6224323426849 448036604040 (103704302,7464799) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v5 : AllGood 193 6224323426849 448036604040 (1470886194,105876705) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v6 : AllGood 193 6224323426849 448036604040 (381444147762,27456950559) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed193v7 : AllGood 193 6224323426849 448036604040 (74022417726022,5328250218769) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack194 : Packet := ⟨195,14,[(14,1), (181,13), (195,14), (5251,377)],[(2,1), (2326,167)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed194v0 : AllGood 194 195 14 (2,1) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed194v1 : AllGood 194 195 14 (2326,167) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=54) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed195v1 : AllGood 195 14 1 (167,12) := by
  apply block_cover (width:=48) (blocks:=54) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked185 (k : ℕ) (lo : 185≤k) (hi : k<197) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done185
  · exact done186
  · exact done187
  · exact done188
  · exact done189
  · exact done190
  · exact done191
  · exact done192
  · exact done193
  · exact done194
  · exact done195
  · exact done196

private def pack197 : Packet := ⟨393,28,[(393,28), (11018,785)],[(2,1), (4730,337)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v0 : AllGood 197 393 28 (2,1) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed197v1 : AllGood 197 393 28 (4730,337) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed198v1 : AllGood 198 197 14 (2378,169) := by
  apply block_cover (width:=48) (blocks:=30) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v1 : AllGood 199 16266196520 1153080099 (197,14) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v2 : AllGood 199 16266196520 1153080099 (1594,113) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v3 : AllGood 199 16266196520 1153080099 (51941,3682) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v4 : AllGood 199 16266196520 1153080099 (30533762,2164481) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v5 : AllGood 199 16266196520 1153080099 (994933333,70528954) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v6 : AllGood 199 16266196520 1153080099 (8040441374,569971777) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed199v7 : AllGood 199 16266196520 1153080099 (196930546661,13960036322) := by
  apply block_cover (width:=48) (blocks:=8) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v1 : AllGood 200 99 7 (98,7) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed200v2 : AllGood 200 99 7 (1202,85) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed201v1 : AllGood 201 515095 36332 (6272542,442431) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v1 : AllGood 202 19731763 1388322 (810,57) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v2 : AllGood 202 19731763 1388322 (18178,1279) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v3 : AllGood 202 19731763 1388322 (107462,7561) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v4 : AllGood 202 19731763 1388322 (2411478,169671) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed202v5 : AllGood 202 19731763 1388322 (240977518,16955119) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed203v1 : AllGood 203 57 4 (698,49) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v1 : AllGood 204 4999 350 (70,5) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v2 : AllGood 204 4999 350 (614,43) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v3 : AllGood 204 4999 350 (814,57) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v4 : AllGood 204 4999 350 (7070,495) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed204v5 : AllGood 204 4999 350 (61402,4299) := by
  apply block_cover (width:=48) (blocks:=21) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed205v1 : AllGood 205 39689 2772 (488882,34145) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack206 : Packet := ⟨59535,4148,[(29,2), (43,3), (244,17), (3459,241), (17539,1222), (20998,1463), (59535,4148), (1687978,117607)],[(2,1), (735418,51239)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v0 : AllGood 206 59535 4148 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed206v1 : AllGood 206 59535 4148 (735418,51239) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v1 : AllGood 207 1151 80 (25,2) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v2 : AllGood 207 1151 80 (4345,302) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed207v3 : AllGood 207 1151 80 (14258,991) := by
  apply block_cover (width:=48) (blocks:=25) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v1 : AllGood 208 649 45 (158,11) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v2 : AllGood 208 649 45 (418,29) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed208v3 : AllGood 208 649 45 (8062,559) := by
  apply block_cover (width:=48) (blocks:=27) (by decide) (by decide) (by decide) (by decide +kernel)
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


private theorem checked197 (k : ℕ) (lo : 197≤k) (hi : k<209) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done197
  · exact done198
  · exact done199
  · exact done200
  · exact done201
  · exact done202
  · exact done203
  · exact done204
  · exact done205
  · exact done206
  · exact done207
  · exact done208

private def pack209 : Packet := ⟨46551,3220,[(29,2), (159,11), (506,35), (1171,81), (4019,278), (21266,1471), (46551,3220), (1324694,91631)],[(2,1), (1142,79), (4178,289), (579878,40111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v0 : AllGood 209 46551 3220 (2,1) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v1 : AllGood 209 46551 3220 (1142,79) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v2 : AllGood 209 46551 3220 (4178,289) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed209v3 : AllGood 209 46551 3220 (579878,40111) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=47) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed210v1 : AllGood 210 29 2 (362,25) := by
  apply block_cover (width:=48) (blocks:=47) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v1 : AllGood 211 278354373650 19162705353 (9282,639) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v2 : AllGood 211 278354373650 19162705353 (2763047,190216) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v3 : AllGood 211 278354373650 19162705353 (10426778,717809) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v4 : AllGood 211 278354373650 19162705353 (3103820337,213675804) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed211v5 : AllGood 211 278354373650 19162705353 (3486622082183,240028962944) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v1 : AllGood 212 66249 4550 (320,22) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v2 : AllGood 212 66249 4550 (422,29) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v3 : AllGood 212 66249 4550 (16322,1121) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v4 : AllGood 212 66249 4550 (21520,1478) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed212v5 : AllGood 212 66249 4550 (832102,57149) := by
  apply block_cover (width:=48) (blocks:=17) (by decide) (by decide) (by decide) (by decide +kernel)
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
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v1 : AllGood 213 194399 13320 (2554,175) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v2 : AllGood 213 194399 13320 (7954,545) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed213v3 : AllGood 213 194399 13320 (2448362,167759) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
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


private def pack214 : Packet := ⟨695359189925,47533775646,[(15,1), (29,2), (44,3), (117,8), (395,27), (512,35), (2443,167), (22499,1538), (24942,1705), (47441,3243), (262147,17920), (833882,57003), (11936495,815962), (36643367,2504889), (195153330,13340407), (231796697,15845296), (426950027,29185703), (4074346940,278516623), (16724337787,1143252195), (20798684727,1421768818), (79120391968,5408558649), (179039468663,12238886116), (258159860631,17647444765), (437199329294,29886330881), (695359189925,47533775646), (19907256647194,1360832048969)],[(2,1), (6422,439), (65054,4447), (1453058,99329), (50247626,3434857), (1122340118,76721591), (11369140766,777178463), (8781509608394,600291638633)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v0 : AllGood 214 695359189925 47533775646 (2,1) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v1 : AllGood 214 695359189925 47533775646 (6422,439) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v2 : AllGood 214 695359189925 47533775646 (65054,4447) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v3 : AllGood 214 695359189925 47533775646 (1453058,99329) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v4 : AllGood 214 695359189925 47533775646 (50247626,3434857) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v5 : AllGood 214 695359189925 47533775646 (1122340118,76721591) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v6 : AllGood 214 695359189925 47533775646 (11369140766,777178463) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed214v7 : AllGood 214 695359189925 47533775646 (8781509608394,600291638633) := by
  apply block_cover (width:=48) (blocks:=7) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done214 : IsSquare 214 ∨ NoPoint 214 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack214 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6422,439), (65054,4447), (1453058,99329), (50247626,3434857), (1122340118,76721591), (11369140766,777178463), (8781509608394,600291638633)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed214v0
  · exact seed214v1
  · exact seed214v2
  · exact seed214v3
  · exact seed214v4
  · exact seed214v5
  · exact seed214v6
  · exact seed214v7)


private def pack215 : Packet := ⟨44,3,[(15,1), (29,2), (44,3), (1261,86)],[(2,1), (557,38)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed215v0 : AllGood 215 44 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=43) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed215v1 : AllGood 215 44 3 (557,38) := by
  apply block_cover (width:=48) (blocks:=43) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done215 : IsSquare 215 ∨ NoPoint 215 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack215 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (557,38)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed215v0
  · exact seed215v1)


private def pack216 : Packet := ⟨485,33,[(15,1), (44,3), (147,10), (338,23), (485,33), (13918,947)],[(2,1), (6158,419)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed216v0 : AllGood 216 485 33 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed216v1 : AllGood 216 485 33 (6158,419) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done216 : IsSquare 216 ∨ NoPoint 216 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack216 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6158,419)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed216v0
  · exact seed216v1)


private def pack217 : Packet := ⟨3844063,260952,[(15,1), (44,3), (59,4), (162,11), (221,15), (383,26), (3668,249), (15055,1022), (139163,9447), (154218,10469), (293381,19916), (740980,50301), (1034361,70217), (2809702,190735), (3844063,260952), (110443466,7497391)],[(2,1), (250,17), (1636178,111071), (48938458,3322159)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v0 : AllGood 217 3844063 260952 (2,1) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v1 : AllGood 217 3844063 260952 (250,17) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v2 : AllGood 217 3844063 260952 (1636178,111071) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed217v3 : AllGood 217 3844063 260952 (48938458,3322159) := by
  apply block_cover (width:=48) (blocks:=12) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done217 : IsSquare 217 ∨ NoPoint 217 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack217 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (250,17), (1636178,111071), (48938458,3322159)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed217v0
  · exact seed217v1
  · exact seed217v2
  · exact seed217v3)


private def pack218 : Packet := ⟨126003,8534,[(15,1), (59,4), (192,13), (251,17), (7220,489), (7471,506), (29633,2007), (96370,6527), (126003,8534), (3624454,245479)],[(2,1), (1608406,108935)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed218v0 : AllGood 218 126003 8534 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed218v1 : AllGood 218 126003 8534 (1608406,108935) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done218 : IsSquare 218 ∨ NoPoint 218 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack218 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1608406,108935)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed218v0
  · exact seed218v1)


private def pack219 : Packet := ⟨74,5,[(15,1), (59,4), (74,5), (2131,144)],[(2,1), (947,64)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed219v0 : AllGood 219 74 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed219v1 : AllGood 219 74 5 (947,64) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done219 : IsSquare 219 ∨ NoPoint 219 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack219 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (947,64)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed219v0
  · exact seed219v1)


private def pack220 : Packet := ⟨89,6,[(15,1), (74,5), (89,6), (2566,173)],[(2,1), (42,3), (222,15), (1142,77)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v0 : AllGood 220 89 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v1 : AllGood 220 89 6 (42,3) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v2 : AllGood 220 89 6 (222,15) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed220v3 : AllGood 220 89 6 (1142,77) := by
  apply block_cover (width:=48) (blocks:=37) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done220 : IsSquare 220 ∨ NoPoint 220 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack220 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (42,3), (222,15), (1142,77)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed220v0
  · exact seed220v1
  · exact seed220v2
  · exact seed220v3)


private theorem checked209 (k : ℕ) (lo : 209≤k) (hi : k<221) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done209
  · exact done210
  · exact done211
  · exact done212
  · exact done213
  · exact done214
  · exact done215
  · exact done216
  · exact done217
  · exact done218
  · exact done219
  · exact done220

private def pack221 : Packet := ⟨1665,112,[(15,1), (104,7), (223,15), (1442,97), (1665,112), (48062,3233)],[(2,1), (21422,1441)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed221v0 : AllGood 221 1665 112 (2,1) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed221v1 : AllGood 221 1665 112 (21422,1441) := by
  apply block_cover (width:=48) (blocks:=24) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done221 : IsSquare 221 ∨ NoPoint 221 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack221 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (21422,1441)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed221v0
  · exact seed221v1)


private def pack222 : Packet := ⟨149,10,[(15,1), (134,9), (149,10), (4306,289)],[(2,1), (1922,129)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed222v0 : AllGood 222 149 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed222v1 : AllGood 222 149 10 (1922,129) := by
  apply block_cover (width:=48) (blocks:=34) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done222 : IsSquare 222 ∨ NoPoint 222 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack222 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1922,129)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed222v0
  · exact seed222v1)


private def pack223 : Packet := ⟨224,15,[(15,1), (209,14), (224,15), (6481,434)],[(2,1), (2897,194)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed223v0 : AllGood 223 224 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=32) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed223v1 : AllGood 223 224 15 (2897,194) := by
  apply block_cover (width:=48) (blocks:=31) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done223 : IsSquare 223 ∨ NoPoint 223 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack223 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2897,194)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed223v0
  · exact seed223v1)


private def pack224 : Packet := ⟨15,1,[(15,1), (434,29)],[(2,1), (26,2), (58,4), (194,13)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v0 : AllGood 224 15 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v1 : AllGood 224 15 1 (26,2) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v2 : AllGood 224 15 1 (58,4) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed224v3 : AllGood 224 15 1 (194,13) := by
  apply block_cover (width:=48) (blocks:=56) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done224 : IsSquare 224 ∨ NoPoint 224 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack224 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (26,2), (58,4), (194,13)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed224v0
  · exact seed224v1
  · exact seed224v2
  · exact seed224v3)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done225 : IsSquare 225 ∨ NoPoint 225 := Or.inl ⟨15,by decide⟩


private def pack226 : Packet := ⟨451,30,[(451,30), (13545,901)],[(2,1), (5878,391)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed226v0 : AllGood 226 451 30 (2,1) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed226v1 : AllGood 226 451 30 (5878,391) := by
  apply block_cover (width:=48) (blocks:=28) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done226 : IsSquare 226 ∨ NoPoint 226 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack226 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (5878,391)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed226v0
  · exact seed226v1)


private def pack227 : Packet := ⟨226,15,[(226,15), (6795,451)],[(2,1), (2953,196)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed227v0 : AllGood 227 226 15 (2,1) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed227v1 : AllGood 227 226 15 (2953,196) := by
  apply block_cover (width:=48) (blocks:=33) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done227 : IsSquare 227 ∨ NoPoint 227 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack227 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (2953,196)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed227v0
  · exact seed227v1)


private def pack228 : Packet := ⟨151,10,[(151,10), (4545,301)],[(2,1), (74,5), (226,15), (1978,131)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v0 : AllGood 228 151 10 (2,1) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v1 : AllGood 228 151 10 (74,5) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v2 : AllGood 228 151 10 (226,15) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed228v3 : AllGood 228 151 10 (1978,131) := by
  apply block_cover (width:=48) (blocks:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done228 : IsSquare 228 ∨ NoPoint 228 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack228 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (74,5), (226,15), (1978,131)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed228v0
  · exact seed228v1
  · exact seed228v2
  · exact seed228v3)


private def pack229 : Packet := ⟨5848201,386460,[(106,7), (121,8), (227,15), (1710,113), (51527,3405), (362399,23948), (413926,27353), (776325,51301), (5848201,386460), (176222355,11645101)],[(2,1), (25650,1695), (76802938,5075281)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v0 : AllGood 229 5848201 386460 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v1 : AllGood 229 5848201 386460 (25650,1695) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed229v2 : AllGood 229 5848201 386460 (76802938,5075281) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done229 : IsSquare 229 ∨ NoPoint 229 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack229 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (25650,1695), (76802938,5075281)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed229v0
  · exact seed229v1
  · exact seed229v2)


private def pack230 : Packet := ⟨91,6,[(91,6), (2745,181)],[(2,1), (1198,79)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed230v0 : AllGood 230 91 6 (2,1) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed230v1 : AllGood 230 91 6 (1198,79) := by
  apply block_cover (width:=48) (blocks:=39) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done230 : IsSquare 230 ∨ NoPoint 230 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack230 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1198,79)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed230v0
  · exact seed230v1)


private def pack231 : Packet := ⟨76,5,[(76,5), (2295,151)],[(2,1), (1003,66)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed231v0 : AllGood 231 76 5 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed231v1 : AllGood 231 76 5 (1003,66) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done231 : IsSquare 231 ∨ NoPoint 231 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack231 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1003,66)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed231v0
  · exact seed231v1)


private def pack232 : Packet := ⟨19603,1287,[(61,4), (198,13), (1447,95), (4539,298), (19603,1287), (592629,38908)],[(2,1), (350,23), (6382,419), (259378,17029)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v0 : AllGood 232 19603 1287 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v1 : AllGood 232 19603 1287 (350,23) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v2 : AllGood 232 19603 1287 (6382,419) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed232v3 : AllGood 232 19603 1287 (259378,17029) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done232 : IsSquare 232 ∨ NoPoint 232 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack232 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (350,23), (6382,419), (259378,17029)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed232v0
  · exact seed232v1
  · exact seed232v2
  · exact seed232v3)


private theorem checked221 (k : ℕ) (lo : 221≤k) (hi : k<233) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done221
  · exact done222
  · exact done223
  · exact done224
  · exact done225
  · exact done226
  · exact done227
  · exact done228
  · exact done229
  · exact done230
  · exact done231
  · exact done232

private def pack233 : Packet := ⟨1072400673,70255304,[(46,3), (61,4), (229,15), (290,19), (519,34), (809,53), (1328,87), (4793,314), (6121,401), (23156,1517), (700801,45911), (2125559,139250), (2826360,185161), (10604639,694733), (13430999,879894), (24035638,1574627), (37466637,2454521), (61502275,4029148), (221973462,14541965), (283475737,18571113), (1072400673,70255304), (32455495927,2126230233)],[(2,1), (14224684486,931890065)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed233v0 : AllGood 233 1072400673 70255304 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed233v1 : AllGood 233 1072400673 70255304 (14224684486,931890065) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done233 : IsSquare 233 ∨ NoPoint 233 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack233 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (14224684486,931890065)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed233v0
  · exact seed233v1)


private def pack234 : Packet := ⟨5201,340,[(46,3), (107,7), (153,10), (413,27), (566,37), (1545,101), (5201,340), (157575,10301)],[(2,1), (106,7), (5614,367), (69158,4521)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v0 : AllGood 234 5201 340 (2,1) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v1 : AllGood 234 5201 340 (106,7) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v2 : AllGood 234 5201 340 (5614,367) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed234v3 : AllGood 234 5201 340 (69158,4521) := by
  apply block_cover (width:=48) (blocks:=22) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done234 : IsSquare 234 ∨ NoPoint 234 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack234 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (106,7), (5614,367), (69158,4521)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed234v0
  · exact seed234v1
  · exact seed234v2
  · exact seed234v3)


private def pack235 : Packet := ⟨46,3,[(46,3), (1395,91)],[(2,1), (613,40)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed235v0 : AllGood 235 46 3 (2,1) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed235v1 : AllGood 235 46 3 (613,40) := by
  apply block_cover (width:=48) (blocks:=45) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done235 : IsSquare 235 ∨ NoPoint 235 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack235 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (613,40)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed235v0
  · exact seed235v1)


private def pack236 : Packet := ⟨561799,36570,[(31,2), (46,3), (169,11), (891,58), (1060,69), (7251,472), (8311,541), (48806,3177), (154729,10072), (203535,13249), (561799,36570), (17057505,1110349)],[(2,1), (7082,461), (9202,599), (7506922,488659)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v0 : AllGood 236 561799 36570 (2,1) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v1 : AllGood 236 561799 36570 (7082,461) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v2 : AllGood 236 561799 36570 (9202,599) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed236v3 : AllGood 236 561799 36570 (7506922,488659) := by
  apply block_cover (width:=48) (blocks:=15) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done236 : IsSquare 236 ∨ NoPoint 236 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack236 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (7082,461), (9202,599), (7506922,488659)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed236v0
  · exact seed236v1
  · exact seed236v2
  · exact seed236v3)


private def pack237 : Packet := ⟨228151,14820,[(31,2), (46,3), (77,5), (585,38), (5927,385), (42074,2733), (48001,3118), (90075,5851), (228151,14820), (6934605,450451)],[(2,1), (3056038,198511)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed237v0 : AllGood 237 228151 14820 (2,1) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed237v1 : AllGood 237 228151 14820 (3056038,198511) := by
  apply block_cover (width:=48) (blocks:=16) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done237 : IsSquare 237 ∨ NoPoint 237 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack237 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3056038,198511)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed237v0
  · exact seed237v1)


private def pack238 : Packet := ⟨11663,756,[(31,2), (77,5), (108,7), (1589,103), (1697,110), (4983,323), (11663,756), (354873,23003)],[(2,1), (138,9), (478,31), (2854,185), (9858,639), (156602,10151)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v0 : AllGood 238 11663 756 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v1 : AllGood 238 11663 756 (138,9) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v2 : AllGood 238 11663 756 (478,31) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v3 : AllGood 238 11663 756 (2854,185) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v4 : AllGood 238 11663 756 (9858,639) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed238v5 : AllGood 238 11663 756 (156602,10151) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done238 : IsSquare 238 ∨ NoPoint 238 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack238 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (138,9), (478,31), (2854,185), (9858,639), (156602,10151)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed238v0
  · exact seed238v1
  · exact seed238v2
  · exact seed238v3
  · exact seed238v4
  · exact seed238v5)


private def pack239 : Packet := ⟨6195120,400729,[(31,2), (170,11), (201,13), (572,37), (2489,161), (37907,2452), (154117,9969), (346141,22390), (500258,32359), (2847431,184185), (6195120,400729), (188701031,12206055)],[(2,1), (6694,433), (108743,7034), (83383991,5393662)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v0 : AllGood 239 6195120 400729 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v1 : AllGood 239 6195120 400729 (6694,433) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v2 : AllGood 239 6195120 400729 (108743,7034) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed239v3 : AllGood 239 6195120 400729 (83383991,5393662) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done239 : IsSquare 239 ∨ NoPoint 239 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack239 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (6694,433), (108743,7034), (83383991,5393662)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed239v0
  · exact seed239v1
  · exact seed239v2
  · exact seed239v3)


private def pack240 : Packet := ⟨31,2,[(31,2), (945,61)],[(2,1), (418,27)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed240v0 : AllGood 240 31 2 (2,1) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed240v1 : AllGood 240 31 2 (418,27) := by
  apply block_cover (width:=48) (blocks:=49) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done240 : IsSquare 240 ∨ NoPoint 240 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack240 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (418,27)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed240v0
  · exact seed240v1)


private def pack241 : Packet := ⟨10085143557001249,649641205044600,[(16,1), (31,2), (295,19), (326,21), (1925,124), (6101,393), (20228,1303), (26329,1696), (46557,2999), (166000,10693), (544557,35078), (2888785,186083), (3433342,221161), (33788863,2176532), (37222205,2397693), (71011068,4574225), (2167554245,139624443), (2238565313,144198668), (4406119558,283823111), (41893641335,2698606667), (46299760893,2982429778), (273392445800,17610755557), (866477098293,55814696449), (2872823740679,185054844904), (3739300838972,240869541353), (6612124579651,425924386257), (23575674577925,1518642700124), (77339148313426,4981852486629), (410271416145055,26427905133269), (487610564458481,31409757619898), (4798766496271384,309115723712351), (5286377060729865,340525481332249), (10085143557001249,649641205044600), (307840683770767335,19829761632670249)],[(2,1), (8678,559), (137714746628578,8870986659391), (136393243301746102,8785861146912049)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v0 : AllGood 241 10085143557001249 649641205044600 (2,1) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v1 : AllGood 241 10085143557001249 649641205044600 (8678,559) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v2 : AllGood 241 10085143557001249 649641205044600 (137714746628578,8870986659391) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed241v3 : AllGood 241 10085143557001249 649641205044600 (136393243301746102,8785861146912049) := by
  apply block_cover (width:=48) (blocks:=6) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done241 : IsSquare 241 ∨ NoPoint 241 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack241 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (8678,559), (137714746628578,8870986659391), (136393243301746102,8785861146912049)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed241v0
  · exact seed241v1
  · exact seed241v2
  · exact seed241v3)


private def pack242 : Packet := ⟨19601,1260,[(16,1), (31,2), (109,7), (140,9), (2069,133), (2209,142), (8696,559), (10905,701), (19601,1260), (598935,38501)],[(2,1), (482,31), (4838,311), (265718,17081)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v0 : AllGood 242 19601 1260 (2,1) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v1 : AllGood 242 19601 1260 (482,31) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v2 : AllGood 242 19601 1260 (4838,311) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed242v3 : AllGood 242 19601 1260 (265718,17081) := by
  apply block_cover (width:=48) (blocks:=20) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done242 : IsSquare 242 ∨ NoPoint 242 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack242 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (482,31), (4838,311), (265718,17081)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed242v0
  · exact seed242v1
  · exact seed242v2
  · exact seed242v3)


private def pack243 : Packet := ⟨70226,4505,[(16,1), (31,2), (78,5), (265,17), (4053,260), (12424,797), (28901,1854), (41325,2651), (70226,4505), (2148105,137801)],[(2,1), (954263,61216)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed243v0 : AllGood 243 70226 4505 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed243v1 : AllGood 243 70226 4505 (954263,61216) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done243 : IsSquare 243 ∨ NoPoint 243 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack243 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (954263,61216)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed243v0
  · exact seed243v1)


private def pack244 : Packet := ⟨1766319049,113076990,[(16,1), (31,2), (47,3), (78,5), (125,8), (328,21), (453,29), (2593,166), (3046,195), (5639,361), (53797,3444), (59436,3805), (410413,26274), (469849,30079), (4639054,296985), (5108903,327064), (9747957,624049), (53848688,3447309), (63596645,4071358), (181041978,11590025), (244638623,15661383), (425680601,27251408), (670319224,42912791), (1095999825,70164199), (1766319049,113076990), (54085571295,3462473899)],[(2,1), (124,8), (734,47), (10372,664), (13418,859), (189586,12137), (1118006,71573), (15796558,1011271), (20435612,1308256), (288739354,18484643), (1702722404,109005632), (24058147462,1540165069)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v0 : AllGood 244 1766319049 113076990 (2,1) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v1 : AllGood 244 1766319049 113076990 (124,8) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v2 : AllGood 244 1766319049 113076990 (734,47) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v3 : AllGood 244 1766319049 113076990 (10372,664) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v4 : AllGood 244 1766319049 113076990 (13418,859) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v5 : AllGood 244 1766319049 113076990 (189586,12137) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v6 : AllGood 244 1766319049 113076990 (1118006,71573) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v7 : AllGood 244 1766319049 113076990 (15796558,1011271) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v8 : AllGood 244 1766319049 113076990 (20435612,1308256) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v9 : AllGood 244 1766319049 113076990 (288739354,18484643) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v10 : AllGood 244 1766319049 113076990 (1702722404,109005632) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed244v11 : AllGood 244 1766319049 113076990 (24058147462,1540165069) := by
  apply block_cover (width:=48) (blocks:=10) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done244 : IsSquare 244 ∨ NoPoint 244 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack244 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (124,8), (734,47), (10372,664), (13418,859), (189586,12137), (1118006,71573), (15796558,1011271), (20435612,1308256), (288739354,18484643), (1702722404,109005632), (24058147462,1540165069)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed244v0
  · exact seed244v1
  · exact seed244v2
  · exact seed244v3
  · exact seed244v4
  · exact seed244v5
  · exact seed244v6
  · exact seed244v7
  · exact seed244v8
  · exact seed244v9
  · exact seed244v10
  · exact seed244v11)


private theorem checked233 (k : ℕ) (lo : 233≤k) (hi : k<245) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done233
  · exact done234
  · exact done235
  · exact done236
  · exact done237
  · exact done238
  · exact done239
  · exact done240
  · exact done241
  · exact done242
  · exact done243
  · exact done244

private def pack245 : Packet := ⟨51841,3312,[(16,1), (31,2), (47,3), (360,23), (2207,141), (15809,1010), (18016,1151), (33825,2161), (51841,3312), (1589055,101521)],[(2,1), (707758,45217)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed245v0 : AllGood 245 51841 3312 (2,1) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed245v1 : AllGood 245 51841 3312 (707758,45217) := by
  apply block_cover (width:=48) (blocks:=19) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done245 : IsSquare 245 ∨ NoPoint 245 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack245 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (707758,45217)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed245v0
  · exact seed245v1)


private def pack246 : Packet := ⟨88805,5662,[(16,1), (47,3), (251,16), (298,19), (4423,282), (4721,301), (28028,1787), (60777,3875), (88805,5662), (2724927,173735)],[(2,1), (3278,209), (1215242,77481)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v0 : AllGood 246 88805 5662 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v1 : AllGood 246 88805 5662 (3278,209) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed246v2 : AllGood 246 88805 5662 (1215242,77481) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done246 : IsSquare 246 ∨ NoPoint 246 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack246 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3278,209), (1215242,77481)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact seed246v0
  · exact seed246v1
  · exact seed246v2)


private def pack247 : Packet := ⟨85292,5427,[(16,1), (47,3), (63,4), (110,7), (1053,67), (1163,74), (11520,733), (12683,807), (24203,1540), (61089,3887), (85292,5427), (2619849,166697)],[(2,1), (93,6), (990,63), (10467,666), (110658,7041), (1169885,74438)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v0 : AllGood 247 85292 5427 (2,1) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v1 : AllGood 247 85292 5427 (93,6) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v2 : AllGood 247 85292 5427 (990,63) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v3 : AllGood 247 85292 5427 (10467,666) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v4 : AllGood 247 85292 5427 (110658,7041) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed247v5 : AllGood 247 85292 5427 (1169885,74438) := by
  apply block_cover (width:=48) (blocks:=18) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done247 : IsSquare 247 ∨ NoPoint 247 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack247 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (93,6), (990,63), (10467,666), (110658,7041), (1169885,74438)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed247v0
  · exact seed247v1
  · exact seed247v2
  · exact seed247v3
  · exact seed247v4
  · exact seed247v5)


private def pack248 : Packet := ⟨63,4,[(16,1), (47,3), (63,4), (1937,123)],[(2,1), (866,55)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed248v0 : AllGood 248 63 4 (2,1) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed248v1 : AllGood 248 63 4 (866,55) := by
  apply block_cover (width:=48) (blocks:=44) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done248 : IsSquare 248 ∨ NoPoint 248 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack248 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (866,55)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed248v0
  · exact seed248v1)


private def pack249 : Packet := ⟨8553815,542076,[(16,1), (63,4), (79,5), (142,9), (789,50), (931,59), (3582,227), (36751,2329), (113835,7214), (150586,9543), (866765,54929), (1017351,64472), (1884116,119401), (6669699,422675), (8553815,542076), (263284149,16684955)],[(2,1), (994,63), (7306,463), (143422,9089), (1054102,66801), (117869294,7469663)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v0 : AllGood 249 8553815 542076 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v1 : AllGood 249 8553815 542076 (994,63) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v2 : AllGood 249 8553815 542076 (7306,463) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v3 : AllGood 249 8553815 542076 (143422,9089) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v4 : AllGood 249 8553815 542076 (1054102,66801) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed249v5 : AllGood 249 8553815 542076 (117869294,7469663) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done249 : IsSquare 249 ∨ NoPoint 249 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack249 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (994,63), (7306,463), (143422,9089), (1054102,66801), (117869294,7469663)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed249v0
  · exact seed249v1
  · exact seed249v2
  · exact seed249v3
  · exact seed249v4
  · exact seed249v5)


private def pack250 : Packet := ⟨39480499,2496966,[(16,1), (79,5), (253,16), (838,53), (3605,228), (4443,281), (136895,8658), (141338,8939), (702247,44414), (2248079,142181), (7446484,470957), (32034015,2026009), (39480499,2496966), (1216448985,76934989)],[(2,1), (1502,95), (3233002,204473), (545280502,34486567)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v0 : AllGood 250 39480499 2496966 (2,1) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v1 : AllGood 250 39480499 2496966 (1502,95) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v2 : AllGood 250 39480499 2496966 (3233002,204473) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed250v3 : AllGood 250 39480499 2496966 (545280502,34486567) := by
  apply block_cover (width:=48) (blocks:=13) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done250 : IsSquare 250 ∨ NoPoint 250 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack250 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (1502,95), (3233002,204473), (545280502,34486567)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed250v0
  · exact seed250v1
  · exact seed250v2
  · exact seed250v3)


private def pack251 : Packet := ⟨3674890,231957,[(16,1), (95,6), (206,13), (301,19), (808,51), (1917,121), (29563,1866), (61043,3853), (151649,9572), (212692,13425), (577033,36422), (3097857,195535), (3674890,231957), (113344557,7154245)],[(2,1), (253,16), (1792142,113119), (50871427,3210976)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v0 : AllGood 251 3674890 231957 (2,1) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v1 : AllGood 251 3674890 231957 (253,16) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v2 : AllGood 251 3674890 231957 (1792142,113119) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed251v3 : AllGood 251 3674890 231957 (50871427,3210976) := by
  apply block_cover (width:=48) (blocks:=14) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done251 : IsSquare 251 ∨ NoPoint 251 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack251 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (253,16), (1792142,113119), (50871427,3210976)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed251v0
  · exact seed251v1
  · exact seed251v2
  · exact seed251v3)


private def pack252 : Packet := ⟨127,8,[(16,1), (111,7), (127,8), (3921,247)],[(2,1), (110,7), (142,9), (1762,111)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v0 : AllGood 252 127 8 (2,1) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v1 : AllGood 252 127 8 (110,7) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v2 : AllGood 252 127 8 (142,9) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed252v3 : AllGood 252 127 8 (1762,111) := by
  apply block_cover (width:=48) (blocks:=40) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done252 : IsSquare 252 ∨ NoPoint 252 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack252 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (110,7), (142,9), (1762,111)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed252v0
  · exact seed252v1
  · exact seed252v2
  · exact seed252v3)


private def pack253 : Packet := ⟨3222617399,202604220,[(16,1), (159,10), (175,11), (334,21), (509,32), (1352,85), (1861,117), (14379,904), (59377,3733), (133133,8370), (325643,20473), (784419,49316), (3463319,217737), (25027652,1573475), (28490971,1791212), (82009594,5155899), (110500565,6947111), (192510159,12103010), (303010724,19050121), (2919606675,183554099), (3222617399,202604220), (99598128645,6261680699)],[(2,1), (3038,191), (132064898,8302849), (44813632862,2817408959)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v0 : AllGood 253 3222617399 202604220 (2,1) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v1 : AllGood 253 3222617399 202604220 (3038,191) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v2 : AllGood 253 3222617399 202604220 (132064898,8302849) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed253v3 : AllGood 253 3222617399 202604220 (44813632862,2817408959) := by
  apply block_cover (width:=48) (blocks:=11) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done253 : IsSquare 253 ∨ NoPoint 253 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack253 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3038,191), (132064898,8302849), (44813632862,2817408959)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact seed253v0
  · exact seed253v1
  · exact seed253v2
  · exact seed253v3)


private def pack254 : Packet := ⟨255,16,[(16,1), (239,15), (255,16), (7889,495)],[(2,1), (3554,223)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed254v0 : AllGood 254 255 16 (2,1) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed254v1 : AllGood 254 255 16 (3554,223) := by
  apply block_cover (width:=48) (blocks:=38) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done254 : IsSquare 254 ∨ NoPoint 254 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack254 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (3554,223)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed254v0
  · exact seed254v1)


private def pack255 : Packet := ⟨16,1,[(16,1), (495,31)],[(2,1), (223,14)]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed255v0 : AllGood 255 16 1 (2,1) := by
  apply block_cover (width:=48) (blocks:=70) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem seed255v1 : AllGood 255 16 1 (223,14) := by
  apply block_cover (width:=48) (blocks:=70) (by decide) (by decide) (by decide) (by decide +kernel)
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem done255 : IsSquare 255 ∨ NoPoint 255 := Or.inr (by
  intro X Y hx hy size norm
  apply packet_blocks pack255 (by decide) (by decide +kernel) (by decide +kernel) _ hx hy size norm
  intro z hz
  change z ∈ [(2,1), (223,14)] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact seed255v0
  · exact seed255v1)


private theorem checked245 (k : ℕ) (lo : 245≤k) (hi : k<256) : IsSquare k ∨ NoPoint k := by
  interval_cases k
  · exact done245
  · exact done246
  · exact done247
  · exact done248
  · exact done249
  · exact done250
  · exact done251
  · exact done252
  · exact done253
  · exact done254
  · exact done255

theorem all_checked (k : ℕ) (lo : 16<k) (hi : k<256) : IsSquare k ∨ NoPoint k := by
  by_cases h29 : k<29
  · exact checked17 k (by omega) h29
  by_cases h41 : k<41
  · exact checked29 k (by omega) h41
  by_cases h53 : k<53
  · exact checked41 k (by omega) h53
  by_cases h65 : k<65
  · exact checked53 k (by omega) h65
  by_cases h77 : k<77
  · exact checked65 k (by omega) h77
  by_cases h89 : k<89
  · exact checked77 k (by omega) h89
  by_cases h101 : k<101
  · exact checked89 k (by omega) h101
  by_cases h113 : k<113
  · exact checked101 k (by omega) h113
  by_cases h125 : k<125
  · exact checked113 k (by omega) h125
  by_cases h137 : k<137
  · exact checked125 k (by omega) h137
  by_cases h149 : k<149
  · exact checked137 k (by omega) h149
  by_cases h161 : k<161
  · exact checked149 k (by omega) h161
  by_cases h173 : k<173
  · exact checked161 k (by omega) h173
  by_cases h185 : k<185
  · exact checked173 k (by omega) h185
  by_cases h197 : k<197
  · exact checked185 k (by omega) h197
  by_cases h209 : k<209
  · exact checked197 k (by omega) h209
  by_cases h221 : k<221
  · exact checked209 k (by omega) h221
  by_cases h233 : k<233
  · exact checked221 k (by omega) h233
  by_cases h245 : k<245
  · exact checked233 k (by omega) h245
  exact checked245 k (by omega) hi

end OrdowskiMixed

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := OrdowskiMixed.finish OrdowskiMixed.all_checked
