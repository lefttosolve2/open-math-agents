import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Upper quotient in Ordowski's conjecture (OEIS A000224) for four distinct odd
prime factors with arbitrary positive exponents. Credit: @ECqwq, with Codex.
The local counts and the CRT identity use @HudZah's work. @yy5652-hash
identified the need for a finite-box argument on this step. The multi-scale
bound is related to @MrSeizy's separation approach in #9720. The positive
generalized Pell normalization for the four-prime family occurs in #121117.
Source: https://github.com/lefttosolve2/open-math-agents/pull/9720
Source: https://github.com/lefttosolve2/open-math-agents/pull/121117

Write b=a(n). A putative solution with quotient k>=256 has b>=256 and k<1024.
For larger b, modular square conditions and local ratio inequalities restrict
the ordered repeated prime bases. These restrictions give an effective height
at each k via successive rational approximations. The remaining nonsquare
quotients are excluded by generalized Pell descent and finite orbit blocks.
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

theorem family_prefix (l : List Atom) (pre rest : List ℕ) (perm0 : (pre++rest).Perm (scales l))
    {b k m s : ℕ} (first : pre.prod≤2^s)
    (kp : 1≤k) (bp : 1≤b) (ns : ¬IsSquare k) (eqn : (value l)^2=k*b*(b-1)+1)
    (scale : ratio l*(value l:ℚ)=((2:ℚ)^l.length)*b)
    (coefficient : (1+2*l.length)*k*(2^l.length)^4≤2^m) :
    value l≤2^((fun t : ℕ => m+t*3)^[rest.length] s) := by
  let tail := rest.mergeSort (·≤·)
  have sp : tail.Perm rest := List.mergeSort_perm _ _
  have perm : (pre++tail).Perm (scales l) := (sp.append_left pre).trans perm0
  have sizes := scale_sizes l
  have pos (y : ℕ) (hy : y∈pre++tail) := sizes.2.2 y (perm.mem_iff.mp hy)
  have bound := sorted_bound (2^m) pre tail (List.pairwise_mergeSort' (·≤·) rest)
    (fun y hy => (pos y hy).1) (by
      intro x hx
      have xp := pos x (List.mem_append_right _ hx)
      have h := scale_bound l xp.1 xp.2 kp bp ns eqn scale
      rw [(perm.map (known x)).prod_eq]
      exact h.trans (Nat.mul_le_mul_right _ coefficient))
  rw [perm.prod_eq] at bound
  have mono : Monotone (fun P : ℕ => 2^m*P^3) :=
    fun _ _ le => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  exact sizes.2.1.trans ((bound.trans ((mono.iterate tail.length) first)).trans_eq (by
    rw [iter_power,sp.length_eq]))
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

namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

theorem local_lower (v : PrimePower) : v.p+1≤2*v.count := by
  have eqn := v.eqn
  have low := v.lower
  by_cases h : v.e=1
  · have val : v.value=v.p := by simp [PrimePower.value,h]
    simp only [val,correction,h,show ¬Even (1:ℕ) by decide,if_false] at eqn
    apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [eqn]
  · have sq : v.p^2≤v.value := Nat.pow_le_pow_right v.prime.pos (by have := v.ep; omega)
    have cor : v.p+2≤correction v.p v.e := by unfold correction; split <;> omega
    apply Nat.le_of_mul_le_mul_left (c:=v.p+1) _ (by omega)
    nlinarith only [eqn,cor,Nat.mul_le_mul_left v.p sq,Nat.mul_le_mul_right (v.p^2) low,
      Nat.mul_le_mul_right v.p low,low]

theorem local_repeated_lower (v : PrimePower) (h : v.e≠1) : v.p+1≤v.count := by
  have eqn := v.eqn
  have low := v.lower
  have sq : v.p^2≤v.value := Nat.pow_le_pow_right v.prime.pos (by have := v.ep; omega)
  have cor : v.p+2≤correction v.p v.e := by unfold correction; split <;> omega
  apply Nat.le_of_mul_le_mul_left (c:=2*(v.p+1)) _ (by omega)
  nlinarith only [eqn,cor,Nat.mul_le_mul_left v.p sq,Nat.mul_le_mul_right (v.p*(v.p+1)) low]

theorem count_single (v : PrimePower) (h : v.e=1) : 2*v.count=v.p+1 := by
  have eqn := v.eqn
  have val : v.value=v.p := by simp [PrimePower.value,h]
  simp only [val,correction,h,show ¬Even (1:ℕ) by decide,if_false] at eqn
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos v.p)
  nlinarith only [eqn]

private theorem ordered_bounds (v w x y : PrimePower) (vw : v.p<w.p) (wx : w.p<x.p) (xy : x.p<y.p) :
    3≤v.p ∧ 5≤w.p ∧ 7≤x.p ∧ 11≤y.p := by
  have state (z : PrimePower) : z.p%2=1 := Nat.odd_iff.mp (z.prime.odd_of_ne_two (by have := z.lower; omega))
  have a := state v
  have b := state w
  have c := state x
  have d := state y
  have nine : y.p≠9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ y.prime)
  have := v.lower
  omega

private theorem high_forces_repeat (v w x y : PrimePower) {k : ℕ} (high : 256≤k)
    (E : (v.value*w.value*x.value*y.value)^2=k*(v.count*w.count*x.count*y.count)*
      (v.count*w.count*x.count*y.count-1)+1) : v.e≠1 ∨ w.e≠1 ∨ x.e≠1 ∨ y.e≠1 := by
  by_contra! h
  obtain ⟨hv,hw,hx,hy⟩ := h
  let b := v.count*w.count*x.count*y.count
  have eqn : 16*b=(v.p+1)*(w.p+1)*(x.p+1)*(y.p+1) := by
    have mul := congrArg₂ (·*·) (congrArg₂ (·*·) (congrArg₂ (·*·) (count_single v hv) (count_single w hw))
      (count_single x hx)) (count_single y hy)
    dsimp only [b]
    nlinarith only [mul]
  have bound : v.p*w.p*x.p*y.p≤16*(b-1) := by
    have bp : 0<b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos v.nonempty w.nonempty) x.nonempty) y.nonempty
    have pred : b-1+1=b := Nat.sub_add_cancel bp
    have lows := Nat.mul_le_mul (Nat.mul_le_mul v.lower w.lower) x.lower
    nlinarith only [eqn,congrArg (fun z : ℕ => 16*z) pred,lows,Nat.zero_le (w.p*x.p*y.p),
      Nat.zero_le (v.p*x.p*y.p),Nat.zero_le (v.p*w.p*y.p),Nat.zero_le (v.p*w.p),
      Nat.zero_le (v.p*x.p),Nat.zero_le (v.p*y.p),Nat.zero_le (w.p*x.p),Nat.zero_le (w.p*y.p),Nat.zero_le (x.p*y.p)]
  simp only [PrimePower.value,hv,hw,hx,hy,pow_one] at E
  change (v.p*w.p*x.p*y.p)^2=k*b*(b-1)+1 at E
  have sq := Nat.pow_le_pow_left bound 2
  have prod := Nat.mul_le_mul high (Nat.mul_le_mul (Nat.sub_le b 1) (le_rfl (a:=b-1)))
  nlinarith only [sq,prod,E]

theorem high_bounds (v w x y : PrimePower) (vw : v.p<w.p) (wx : w.p<x.p) (xy : x.p<y.p)
    {k : ℕ} (high : 256≤k)
    (E : (v.value*w.value*x.value*y.value)^2=k*(v.count*w.count*x.count*y.count)*
      (v.count*w.count*x.count*y.count-1)+1) :
    256≤v.count*w.count*x.count*y.count ∧ k<1024 := by
  obtain ⟨vl,wl,xl,yl⟩ := ordered_bounds v w x y vw wx xy
  have vl' := local_lower v
  have wl' := local_lower w
  have xl' := local_lower x
  have yl' := local_lower y
  have vc : 2≤v.count := by omega
  have wc : 3≤w.count := by omega
  have xc : 4≤x.count := by omega
  have yc : 6≤y.count := by omega
  have helper {a b c d : ℕ} (A : a≤v.count) (B : b≤w.count) (C : c≤x.count) (D : d≤y.count) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul A B) C) D
  have repeated := high_forces_repeat v w x y high E
  let N := v.value*w.value*x.value*y.value
  let b := v.count*w.count*x.count*y.count
  have big : 288≤b := by
    rcases repeated with h|h|h|h
    · have := local_repeated_lower v h; exact helper (by omega : 4≤v.count) wc xc yc
    · have := local_repeated_lower w h; exact helper vc (by omega : 6≤w.count) xc yc
    · have := local_repeated_lower x h; exact helper vc wc (by omega : 8≤x.count) yc
    · have := local_repeated_lower y h; exact helper vc wc xc (by omega : 12≤y.count)
  have rat : 1155*N≤36864*b := by
    have prod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (v.ratio_bounds vl).1 (w.ratio_bounds wl).1)
      (x.ratio_bounds xl).1) (y.ratio_bounds yl).1
    dsimp only [N,b]
    nlinarith only [prod]
  refine ⟨by change 256≤b; omega,?_⟩
  by_contra! bad
  change N^2=k*b*(b-1)+1 at E
  have pos : 0<b := by omega
  have pred : b-1+1=b := Nat.sub_add_cancel pos
  have kbig := Nat.mul_le_mul_right (b*(b-1)) bad
  nlinarith only [Nat.pow_le_pow_left rat 2,kbig,E,congrArg (fun t : ℕ => b*t) pred,Nat.mul_le_mul_right b big,pos]
end OrdowskiHigh

namespace OrdowskiHigh

/-- Necessary congruences for an odd prime to divide a possible modulus. -/
def allowed (k p : ℕ) : Bool :=
  decide (3≤p ∧ p.Prime ∧ k%p≠0 ∧ ((k-4)%p≠0 ∨ (k-4)%(p^2)=0)) &&
    (List.range p).any (fun t => t^2%p=k*(k-4)%p)

theorem prime_allowed {n b k p : ℕ} (pr : p.Prime) (lo : 3≤p) (dv : p∣n) (hk : 4≤k)
    (bp : 0<b) (E : n^2=k*b*(b-1)+1) : allowed k p=true := by
  have no : ¬p∣k := by
    intro d
    have all : p∣k*b*(b-1)+1 := E ▸ (dv.trans (dvd_pow_self n (by decide : 2≠0)))
    have rest : p∣k*b*(b-1) := (d.trans (dvd_mul_right k b)).trans (dvd_mul_right (k*b) (b-1))
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right rest).mpr all)
  let t := k*(2*b-1)
  have identity : t^2=k*(k-4)+k*(2*n)^2 := by
    dsimp only [t]
    zify [hk,show 1≤b by omega,show 1≤2*b by omega] at E ⊢
    linear_combination (-4*(k:ℤ))*E
  have pd : p^2∣k*(2*n)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right dv 2) 2) k
  have eqMod : t^2%(p^2)=k*(k-4)%(p^2) := by rw [identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd pd]; simp
  have eqp : t^2%p=k*(k-4)%p := (show t^2 ≡ k*(k-4) [MOD p^2] from eqMod).of_dvd (dvd_pow_self p (by decide : 2≠0))
  have lift : p∣k-4 → p^2∣k-4 := by
    intro d
    have dt : p∣t^2 := Nat.dvd_of_mod_eq_zero (eqp.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d k)))
    have pt := pr.dvd_of_dvd_pow dt
    have share := Nat.dvd_of_mod_eq_zero (eqMod.symm.trans (Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd pt 2)))
    exact ((pr.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_left share
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨lo,pr,(fun e => no (Nat.dvd_of_mod_eq_zero e)),?_⟩,?_⟩
  · by_cases d : p∣k-4
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (lift d))
    · exact Or.inl (fun e => d (Nat.dvd_of_mod_eq_zero e))
  · apply List.any_eq_true.mpr
    refine ⟨t%p,List.mem_range.mpr (Nat.mod_lt _ pr.pos),?_⟩
    apply decide_eq_true
    exact (Nat.pow_mod t 2 p).symm.trans eqp

private def nextAux (k : ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | f+1,a => if allowed k a then a else nextAux k f (a+1)

def nextBase (k start : ℕ) : ℕ := min 65 (nextAux k (65-start) start)

theorem next_le {k p : ℕ} (ok : allowed k p=true) {a : ℕ} (le : a≤p) : nextBase k a≤p := by
  have go (f a : ℕ) (h : a≤p) : nextAux k f a≤p := by
    induction f generalizing a with
    | zero => exact h
    | succ f ih =>
      rw [nextAux]
      split
      · exact h
      · rename_i bad
        apply ih
        have : a≠p := by rintro rfl; contradiction
        omega
  exact (Nat.min_le_right _ _).trans (go _ _ le)

def floorList (k : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,s => let v := nextBase k s; v::floorList k n (v+1)

open OrdowskiThree
theorem floor_le (k : ℕ) (l : List PrimePower) (s : ℕ)
    (ok : ∀ v∈l, allowed k v.p=true) (sorted : l.Pairwise (fun v w => v.p<w.p))
    (lo : ∀ v∈l,s≤v.p) :
    List.Forall₂ (fun x (v : PrimePower) => x≤v.p) (floorList k l.length s) l := by
  induction l generalizing s with
  | nil => exact .nil
  | cons v l ih =>
    have ord := List.pairwise_cons.mp sorted
    have head := next_le (ok v (by simp)) (lo v (by simp))
    refine .cons head (ih _ (fun z h => ok z (List.mem_cons_of_mem _ h)) ord.2 ?_)
    intro z h
    have := ord.1 z h
    omega
end OrdowskiHigh

/-! Bounds for the ordered repeated prime divisors of a possible solution. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed

def repeated (l : List PrimePower) := l.filter (fun v => v.e≠1)
def numerator (L : List ℕ) := (L.map (·+1)).prod
def feasible (k : ℕ) (L : List ℕ) : Prop := 511*k*L.prod^2<512*256*(numerator L)^2
instance (k L) : Decidable (feasible k L) := by unfold feasible; infer_instance

theorem lower_ratio (l : List PrimePower) (L : List ℕ)
    (h : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L (repeated l)) :
    L.prod*productN l≤2^l.length*numerator L*productA l := by
  induction l generalizing L with
  | nil =>
    have e : L=[] := List.forall₂_nil_right_iff.mp h
    simp [e,numerator,productN,productA]
  | cons v l ih =>
    by_cases one : v.e=1
    · rw [show repeated (v::l)=repeated l by simp [repeated,one]] at h
      have tail := ih L h
      have head : v.value≤2*v.count := by rw [count_single v one]; simp [PrimePower.value,one]
      simp only [List.length_cons,pow_succ]
      change _*(v.value*productN l)≤_*_*(v.count*productA l)
      simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul head tail
    · rw [show repeated (v::l)=v::repeated l by simp [repeated,one]] at h
      obtain ⟨t,rest,low,rel,rfl⟩ := List.forall₂_cons_right_iff.mp h
      have tail := ih rest rel
      have head := (v.ratio_bounds low).1
      simp only [List.length_cons,pow_succ]
      change (t*rest.prod)*(v.value*productN l)≤_*((t+1)*numerator rest)*(v.count*productA l)
      simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul head tail

theorem feasible_of_solution (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (L : List ℕ) (h : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L (repeated l)) :
    feasible k L := by
  let n := productN l
  let b := productA l
  have rat := lower_ratio l L h
  rw [four] at rat
  change L.prod*n≤16*numerator L*b at rat
  change n^2=k*b*(b-1)+1 at E
  change 512≤b at big
  have pred : b-1+1=b := Nat.sub_add_cancel (by omega)
  have gap : 511*k*b^2<512*n^2 := by
    nlinarith only [E,Nat.mul_le_mul_left (k*b) big,congrArg (fun t : ℕ => k*b*t) pred]
  by_cases zp : L.prod=0
  · have np : 0<numerator L := List.prod_pos (by simp +contextual)
    simp [feasible,zp,np]
  apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
  calc
    _ = (511*k*b^2)*L.prod^2 := by ring
    _ < 512*n^2*L.prod^2 := Nat.mul_lt_mul_of_pos_right gap (pow_pos (Nat.pos_of_ne_zero zp) 2)
    _ = 512*(L.prod*n)^2 := by ring
    _ ≤ 512*(16*numerator L*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rat 2)
    _ = _ := by ring

theorem prime_dvd_product {v : PrimePower} (l : List PrimePower) (mem : v∈l) : v.p∣productN l := by
  induction l with
  | nil => simp at mem
  | cons w l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ v.ep.ne') _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem floor_valid (l : List PrimePower) (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ}
    (hk : 4≤k) (E : (productN l)^2=k*productA l*(productA l-1)+1) :
    List.Forall₂ (fun t (v : PrimePower) => t≤v.p) (floorList k (repeated l).length 3) (repeated l) := by
  apply floor_le
  · intro v hv
    have mem := (List.mem_filter.mp hv).1
    exact prime_allowed v.prime v.lower (prime_dvd_product l mem) hk (positive_count l) E
  · exact ord.filter _
  · exact fun v _ => v.lower
end OrdowskiHigh

/-! Turn upper bounds on a prefix of the repeated prime bases into a height bound. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

def raised (L : List ℕ) (j B : ℕ) := L.take j ++ (L.drop j).map (max B)

private theorem raise_valid {L : List ℕ} {rs : List PrimePower}
    (rel : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) L rs)
    (ord : rs.Pairwise (fun v w => v.p<w.p)) (j B : ℕ) (hj : j<rs.length) (low : B≤rs[j].p) :
    List.Forall₂ (fun t (v : PrimePower) => t≤v.p) (raised L j B) rs := by
  induction rel generalizing j with
  | nil => simp at hj
  | @cons t v fs vs h tail ih =>
    have sorted := List.pairwise_cons.mp ord
    cases j with
    | zero =>
      have ub : ∀ w∈v::vs,B≤w.p := by
        intro w mem
        rcases List.mem_cons.mp mem with rfl|hw
        · exact low
        · exact low.trans (sorted.1 w hw).le
      change List.Forall₂ _ (((t::fs).map (max B))) (v::vs)
      apply List.forall₂_map_left_iff.mpr
      have go {f : List ℕ} {s : List PrimePower}
          (linked : List.Forall₂ (fun t (v : PrimePower) => t≤v.p) f s)
          (all : ∀ w∈s,B≤w.p) : List.Forall₂ (fun t (w : PrimePower) => max B t≤w.p) f s := by
        induction linked with
        | nil => exact .nil
        | cons a b i =>
          apply List.Forall₂.cons
          · exact max_le (all _ (by simp)) a
          · exact i (fun w hw => all w (List.mem_cons_of_mem _ hw))
      exact go (.cons h tail) ub
    | succ j =>
      change List.Forall₂ _ (t::raised fs j B) (v::vs)
      exact .cons h (ih sorted.2 j (by simpa using hj) low)

def capsCheck (k : ℕ) (L : List ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | j,s::ss => decide (¬feasible k (raised L j (2^s))) && capsCheck k L (j+1) ss

theorem prefix_product (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (hk : 4≤k)
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (ss : List ℕ) (len : ss.length≤(repeated l).length)
    (check : capsCheck k (floorList k (repeated l).length 3) 0 ss=true) :
    (((repeated l).take ss.length).map PrimePower.p).prod≤2^ss.sum := by
  let rs := repeated l
  let L := floorList k rs.length 3
  have base := floor_valid l ord hk E
  have sorted : rs.Pairwise (fun v w => v.p<w.p) := ord.filter _
  have rank (i s : ℕ) (hi : i<rs.length) (bad : ¬feasible k (raised L i (2^s))) : rs[i].p≤2^s := by
    by_contra! gt
    exact bad (feasible_of_solution l four big E _ (raise_valid base sorted i _ hi gt.le))
  have go (vs : List PrimePower) (j : ℕ) (ex : List ℕ)
      (fit : ex.length≤vs.length) (good : capsCheck k L j ex=true)
      (rule : ∀ i s (hi : i<vs.length), ¬feasible k (raised L (j+i) (2^s)) → vs[i].p≤2^s) :
      ((vs.take ex.length).map PrimePower.p).prod≤2^ex.sum := by
    induction ex generalizing vs j with
    | nil => simp
    | cons s ex ih =>
      cases vs with
      | nil => simp at fit
      | cons v vs =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
        have h := rule 0 s (by simp) (by simpa using of_decide_eq_true first)
        have tail := ih vs (j+1) (by simpa using fit) rest (by
          intro i t hi bad
          apply rule (i+1) t (by simpa using hi)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bad)
        simpa [pow_add] using Nat.mul_le_mul h tail
  exact go rs 0 ss len check (by simpa using rank)

theorem scales_perm (l : List PrimePower) :
    (((repeated l).map PrimePower.p)++l.map PrimePower.value).Perm (scales (l.map encode)) := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    by_cases one : v.e=1
    · have e : repeated (v::l)=repeated l := by simp [repeated,one]
      rw [e]
      have hp : v.value=v.p := by simp [PrimePower.value,one]
      simpa [scales,encode,Atom.scales,one,hp] using
        (List.perm_middle (a:=v.value) (l₁:=(repeated l).map PrimePower.p) (l₂:=l.map PrimePower.value)).trans
          (ih.cons v.value)
    · have e : repeated (v::l)=v::repeated l := by simp [repeated,one]
      rw [e]
      simpa [scales,encode,Atom.scales,one,component,PrimePower.value] using
        (((List.perm_middle (a:=v.value) (l₁:=(repeated l).map PrimePower.p) (l₂:=l.map PrimePower.value)).trans
          (ih.cons v.value)).cons v.p)

theorem prefix_size (l : List PrimePower) (four : l.length=4) {k : ℕ}
    (ord : l.Pairwise (fun v w => v.p<w.p)) (lo : 256≤k) (hi : k<1024) (ns : ¬IsSquare k)
    (big : 512≤productA l) (E : (productN l)^2=k*productA l*(productA l-1)+1)
    (ss : List ℕ) (len : ss.length≤(repeated l).length)
    (check : capsCheck k (floorList k (repeated l).length 3) 0 ss=true) :
    productN l≤2^((fun t : ℕ => 30+t*3)^[4+(repeated l).length-ss.length] ss.sum) := by
  let ps := (repeated l).map PrimePower.p
  let pre := ps.take ss.length
  let rest := ps.drop ss.length++l.map PrimePower.value
  have perm : (pre++rest).Perm (scales (l.map encode)) := by
    simpa only [pre,rest,←List.append_assoc,List.take_append_drop] using scales_perm l
  have bound : pre.prod≤2^ss.sum := by
    simpa [pre,ps,List.map_take] using prefix_product l four ord (by omega) big E ss len check
  have size : rest.length=4+(repeated l).length-ss.length := by
    simp only [rest,List.length_append,List.length_drop,ps,List.length_map,four]; omega
  obtain ⟨vals,rat⟩ := encoded_list l
  have d : (l.map encode).length=4 := by simpa using four
  have coef : (1+2*(l.map encode).length)*k*(2^(l.map encode).length)^4≤2^30 := by rw [d]; omega
  have ans := family_prefix (l.map encode) pre rest perm bound (by omega : 1≤k) (by omega : 1≤productA l)
    ns (by simpa [vals] using E) (by simpa [vals] using rat) coef
  rwa [vals,size] at ans
end OrdowskiHigh

namespace OrdowskiHigh

private def heightRows : List (List ℕ) := [[0,61221,56847,54660,54660,52473,52473,52473,52473,50286,50286,50286,50286,50286,50286,50286],[50286,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099,48099],[48099,0,48099,45912,45912,21855,21126,45912,45912,45912,45912,21126,22584,45912,45912,45912],[45912,21126,24042,45912,9948,45912,45912,45912,45912,21126,21126,20397,45912,45912,45912,45912],[8247,0,43725,43725,0,45912,19668,43725,45912,43725,43725,18939,43725,8004,8004,19668],[18939,43725,0,21126,18939,8004,43725,2982,20397,0,43725,43725,0,0,8247,20397],[43725,19668,43725,41538,0,43725,19668,0,19668,0,43725,0,43725,19668,3063,43725],[3225,0,3387,0,21855,43725,8004,0,0,20397,0,20397,7275,8490,43725,7518],[2901,0,3144,19668,18210,0,0,43725,18939,8247,0,18210,7761,18210,0,0],[0,2982,19668,0,19668,2901,2739,18210,0,41538,0,0,18210,0,2901,0],[7518,18210,41538,0,0,3063,18210,7518,0,0,0,41538,7032,7518,7275,0],[8247,0,0,7275,39351,18210,0,0,0,0,18210,0,2901,41538,0,0],[0,3144,0,0,3144,0,41538,0,7032,7518,0,0,0,0,0,20397],[0,0,0,7518,0,0,2577,0,19668,0,0,0,0,16023,0,17481],[0,17481,7032,0,0,0,0,2901,0,0,18210,0,0,0,0,0],[0,2739,0,18210,2658,0,0,0,2820,2496,0,7032,17481,0,0,0],[7518,0,0,0,0,17481,0,0,0,0,2739,0,0,0,18210,2577],[0,0,0,0,0,0,0,17481,0,2577,0,0,0,0,2739,0],[8490,0,0,6546,0,0,0,0,0,0,2739,0,0,0,0,0],[0,0,16752,0,0,0,0,0,0,0,0,7275,0,0,0,0],[0,2820,0,0,0,0,2820,0,0,0,0,0,0,16752,0,0],[2739,0,0,0,0,0,8004,0,0,0,0,0,0,0,0,16752],[0,0,0,0,0,0,0,0,0,2415,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,2739,0,0,0,0,0,0,0,0,16752,0,0,0],[0,0,0,0,0,6546,0,0,0,0,0,0,0,0,2496,0],[0,0,0,0,0,0,0,7032,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,6546,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,2658,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,6789,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,6546,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,2415,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2334,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def choiceRows : List (List ℕ) := [[0,1,2,3,4,5,5,6,6,7,7,7,7,8,8,8],[8,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10],[10,0,11,12,12,13,14,12,12,12,12,14,15,12,12,12],[12,16,17,12,18,19,19,19,19,20,20,21,19,19,19,19],[22,0,23,24,0,25,26,27,28,27,27,29,27,30,31,26],[29,27,0,32,29,31,27,33,34,0,27,27,0,0,35,36],[37,38,27,39,0,27,40,0,41,0,27,0,42,26,43,27],[44,0,45,0,46,37,47,0,0,48,0,49,50,51,37,52],[53,0,54,55,56,0,0,42,57,58,0,56,59,60,0,0],[0,61,40,0,41,53,62,63,0,64,0,0,65,0,66,0],[67,68,69,0,0,70,56,71,0,0,0,69,72,73,74,0],[75,0,0,50,76,56,0,0,0,0,56,0,53,69,0,0],[0,77,0,0,78,0,79,0,80,81,0,0,0,0,0,82],[0,0,0,81,0,0,83,0,55,0,0,0,0,84,0,85],[0,86,87,0,0,0,0,88,0,0,89,0,0,0,0,0],[0,90,0,91,92,0,0,0,93,94,0,95,96,0,0,0],[97,0,0,0,0,98,0,0,0,0,99,0,0,0,100,83],[0,0,0,0,0,0,0,101,0,83,0,0,0,0,102,0],[103,0,0,104,0,0,0,0,0,0,99,0,0,0,0,0],[0,0,105,0,0,0,0,0,0,0,0,106,0,0,0,0],[0,107,0,0,0,0,108,0,0,0,0,0,0,109,0,0],[99,0,0,0,0,0,110,0,0,0,0,0,0,0,0,109],[0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,112,0,0,0,0,0,0,0,0,109,0,0,0],[0,0,0,0,0,113,0,0,0,0,0,0,0,0,114,0],[0,0,0,0,0,0,0,115,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,116,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,117,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,118,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,119,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,120,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,121,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def selectRow (rows : List (List ℕ)) (k : ℕ) : ℕ :=
  let row := (rows[(k-256)/16]?).getD []
  (row[k%16]?).getD 0

def height (k : ℕ) : ℕ := selectRow heightRows k

private def capRows : List (List ℕ) := [[0,0,0,0,0],[0,1,2,2,3],[0,4,5,1,1],[0,6,4,5,5],[0,6,4,4,5],[0,7,6,4,4],[0,7,6,6,4],[0,8,7,6,6],[0,8,7,7,6],[0,9,8,7,7],[0,9,8,8,7],[0,10,8,8,7],[0,10,9,8,8],[0,0,11,12,13],[0,0,14,15,12],[0,0,16,13,17],[0,0,11,12,12],[0,0,18,19,20],[0,0,0,21,22],[0,10,9,9,8],[0,0,11,16,12],[0,0,14,11,15],[0,0,0,23,24],[0,10,10,9,9],[0,10,9,9,9],[0,25,9,9,8],[0,0,26,14,11],[0,25,10,9,9],[0,25,10,9,8],[0,0,26,14,14],[0,0,0,27,23],[0,0,0,28,23],[0,0,29,30,30],[0,0,0,0,31],[0,0,32,16,16],[0,0,0,33,24],[0,0,34,11,16],[0,25,10,10,9],[0,0,34,11,11],[0,25,25,10,10],[0,0,26,34,11],[0,0,35,34,11],[0,25,25,10,9],[0,0,0,0,36],[0,0,0,0,37],[0,0,0,0,38],[0,0,39,40,18],[0,0,0,41,42],[0,0,43,44,39],[0,0,32,29,16],[0,0,0,45,46],[0,0,0,47,48],[0,0,0,45,28],[0,0,0,0,49],[0,0,0,0,50],[0,0,51,32,29],[0,0,52,26,34],[0,0,51,32,32],[0,0,0,47,53],[0,0,0,33,47],[0,0,35,51,43],[0,0,0,0,54],[0,0,0,0,55],[0,0,26,34,34],[0,56,10,10,10],[0,0,35,34,34],[0,0,0,0,57],[0,0,0,46,33],[0,0,52,34,34],[0,56,25,10,10],[0,0,0,0,58],[0,0,0,59,33],[0,0,0,60,59],[0,0,0,61,62],[0,0,0,60,46],[0,0,0,63,53],[0,56,25,25,25],[0,0,0,0,64],[0,0,0,0,65],[0,56,25,25,10],[0,0,0,66,67],[0,0,0,61,33],[0,0,44,68,39],[0,0,0,0,69],[0,0,70,52,52],[0,0,70,71,26],[0,0,72,73,73],[0,0,0,60,61],[0,0,0,0,74],[0,0,75,51,43],[0,0,0,0,76],[0,0,75,72,43],[0,0,0,0,77],[0,0,0,0,78],[0,0,0,0,79],[0,0,0,80,81],[0,0,75,51,51],[0,0,0,80,33],[0,0,52,35,51],[0,0,0,0,82],[0,0,83,35,34],[0,0,83,35,51],[0,0,0,0,84],[0,0,0,85,86],[0,0,0,87,60],[0,0,52,35,35],[0,0,0,88,41],[0,0,0,0,89],[0,0,0,0,90],[0,0,91,52,35],[0,0,0,92,85],[0,0,0,0,93],[0,0,0,0,94],[0,0,0,95,96],[0,0,0,0,97],[0,0,0,98,81],[0,0,0,98,99],[0,0,0,0,100],[0,0,0,101,80],[0,0,0,101,60],[0,0,0,0,102],[0,0,0,0,103]]

private def capValues : List (List ℕ) := [[],[11],[12],[13],[9],[10],[8],[7],[6],[5],[4],[5,7],[6,8],[6,9],[5,6],[6,7],[5,8],[6,10],[5,10],[5,11],[6,12],[5,6,12],[6,7,13],[5,6,7],[5,6,8],[3],[4,5],[5,5,5],[5,5,6],[4,8],[5,9],[5,5,6,6],[4,7],[4,5,7],[4,6],[3,5],[5,5,6,7],[5,5,6,9],[5,5,6,11],[4,9],[4,10],[3,5,7],[4,6,8],[3,7],[3,8],[4,4,5],[4,5,6],[4,5,8],[5,6,9],[4,5,5,7],[4,6,6,8],[3,6],[3,4],[4,6,9],[4,5,5,8],[4,4,5,6],[2],[3,4,6,8],[4,5,6,8],[4,4,6],[3,4,5],[3,5,6],[3,6,7],[3,5,8],[4,5,6,9],[3,5,6,10],[3,4,4],[4,5,5],[3,9],[3,4,5,5],[3,3],[4,4],[2,6],[2,7],[3,5,5,8],[2,5],[3,5,5,6],[4,4,5,5],[3,5,5,7],[3,4,4,5],[3,4,6],[3,4,7],[3,4,5,7],[2,4],[3,4,6,6],[3,5,10],[3,6,11],[3,3,4],[2,5,6],[3,4,4,9],[3,4,5,8],[2,3],[2,4,9],[3,3,4,5],[2,5,5,7],[2,4,5],[2,4,6],[2,4,5,5],[2,3,6],[2,3,7],[2,4,5,7],[2,3,4],[2,3,4,6],[2,3,4,5]]

def proposal (k r : ℕ) : List ℕ :=
  let row := (capRows[selectRow choiceRows k]?).getD []
  (capValues[(row[r]?).getD 0]?).getD []

end OrdowskiHigh

/-! Closed checks for each high quotient and each possible number of repeated bases. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed OrdowskiFamily

def validHeight (k r : ℕ) : Bool :=
  let L := floorList k r 3
  let ss := proposal k r
  decide (k.sqrt^2=k) || decide (¬feasible k L) ||
    (decide (ss.length≤r) && capsCheck k L 0 ss &&
      decide ((fun t : ℕ => 30+t*3)^[4+r-ss.length] ss.sum≤height k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem heightTable (i : Fin 48) : ∀ j : Fin 16,∀ r : Fin 5,
    validHeight (256+16*i.val+j.val) r.val=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem height_bound (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (lo : 256≤k) (hi : k<1024)
    (ns : ¬IsSquare k) (big : 512≤productA l)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : productN l≤2^(height k) := by
  let r := (repeated l).length
  have le : r≤4 := (List.length_filter_le ..).trans four.le
  have h := heightTable ⟨(k-256)/16,by omega⟩ ⟨(k-256)%16,by omega⟩ ⟨r,by omega⟩
  change validHeight (256+16*((k-256)/16)+(k-256)%16) r=true at h
  rw [show 256+16*((k-256)/16)+(k-256)%16=k by omega] at h
  have non : ¬k.sqrt^2=k := by
    intro eq; exact ns ⟨k.sqrt,by simpa [pow_two] using eq.symm⟩
  have possible := feasible_of_solution l four big E _ (floor_valid l ord (by omega) E)
  change feasible k (floorList k r 3) at possible
  simp only [validHeight,decide_eq_false non,not_true_eq_false,decide_eq_false (not_not.mpr possible),
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨fit,check⟩,limit⟩ := h
  have bnd := prefix_size l four ord lo hi ns big E (proposal k r) fit check
  exact bnd.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) limit)
end OrdowskiHigh

/-! Exhaustion of small counts in the high-quotient range. -/
namespace OrdowskiHigh
open OrdowskiThree OrdowskiMixed

def smallCell (k b : ℕ) : Bool :=
  let z := k*b*(b-1)+1
  let n := z.sqrt
  if n^2=z ∧ n%2=1 then screen n b else true

set_option maxHeartbeats 12000000 in
private theorem smallTable (i : Fin 24) :
    ∀ j : Fin 32,∀ c : Fin 256,smallCell (256+32*i.val+j.val) (256+c.val)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem small_impossible (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) (odd : Odd (productN l)) {k : ℕ}
    (kl : 256≤k) (ku : k<1024) (bl : 256≤productA l) (bu : productA l<512)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : False := by
  let n := productN l
  let b := productA l
  have h := smallTable ⟨(k-256)/32,by omega⟩ ⟨(k-256)%32,by omega⟩ ⟨b-256,by dsimp [b]; omega⟩
  change smallCell (256+32*((k-256)/32)+(k-256)%32) (256+(b-256))=true at h
  rw [show 256+32*((k-256)/32)+(k-256)%32=k by omega,show 256+(b-256)=b by dsimp [b]; omega] at h
  change n^2=k*b*(b-1)+1 at E
  have parity : n%2=1 := Nat.odd_iff.mp odd
  have passed : screen n b=true := by simpa [smallCell,←E,parity] using h
  exact Bool.false_ne_true ((screen_false l four ord).symm.trans passed)
end OrdowskiHigh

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

namespace OrdowskiHighSeeds

private theorem det_bound {P Q H k X Y D : ℤ} (hp : 0<P) (hq : 0<Q)
    (hk : 4<k) (hx : 0<X) (low : Q≤Y) (high : Y<H)
    (norm : D=P^2-k*Q^2) (eqn : X^2-k*Y^2=4-k)
    (approx : |D| * H ≤ 4*P) (scale : (k-4)*Q ≤ 36*P) : |P*Y-Q*X| ≤ 40 := by
  have yp : 0<Y := by omega
  have id : (P*Y-Q*X)*(P*Y+Q*X)=D*Y^2+(k-4)*Q^2 := by
    rw [norm]
    nlinarith only [congrArg (fun z => Q^2*z) eqn]
  have den : 0<P*Y+Q*X := by positivity
  have d1 := (mul_le_mul_of_nonneg_left high.le (abs_nonneg D)).trans approx
  have d2 := mul_le_mul_of_nonneg_right d1 yp.le
  have s1 := mul_le_mul scale low hq.le (show 0≤36*P by positivity)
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
  decide (0<P ∧ 0<Q ∧ D≠0 ∧ |D| * H≤4*P ∧ (k-4)*Q≤36*P) &&
    (List.range 81).all (fun i => detCheck test k P Q H u D ((i:ℤ)-40))

theorem band_sound {test : ℕ → ℕ → Bool} {k u P Q H X Y : ℤ}
    (ok : band test k u P Q H = true) (hk : 4<k) (hx : 0<X) (low : Q≤Y)
    (high : Y<H) (bound : Y≤u) (eqn : X^2-k*Y^2=4-k) : test X.toNat Y.toNat = true := by
  let D := P^2-k*Q^2
  let w := P*Y-Q*X
  let t := P*X-k*Q*Y
  obtain ⟨bounds,scanned⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,hq,dnz,near,scale⟩ := of_decide_eq_true bounds
  have wb : |w| ≤ 40 := det_bound hp hq hk hx low high (D:=D) rfl eqn near scale
  have norm : t^2=k*w^2-(k-4)*D := by
    dsimp [t,w,D]
    nlinarith only [congrArg (fun z => (P^2-k*Q^2)*z) eqn]
  have ex : P*t+k*Q*w=D*X := by dsimp [t,w,D]; ring
  have ey : Q*t+P*w=D*Y := by dsimp [t,w,D]; ring
  let i := (w+40).toNat
  have h := abs_le.mp wb
  have ei : (i:ℤ)-40=w := by dsimp [i]; omega
  have ci : i<81 := by dsimp [i]; omega
  have localCheck := List.all_eq_true.mp scanned i (List.mem_range.mpr ci)
  change detCheck test k P Q H u D ((i:ℤ)-40)=true at localCheck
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

end OrdowskiHighSeeds

namespace OrdowskiHighOrbit
open OrdowskiMixed

def orbitLimit (k : ℕ) : ℕ := 2^(OrdowskiHigh.height k+1)

def step (k u v : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  (u*z.1+k*v*z.2,v*z.1+u*z.2)

def point (_k : ℕ) (z : ℕ×ℕ) : Bool :=
  if z.1%4=2 ∧ z.2%2=1 ∧ 1023≤z.2 then screen (z.1/2) ((z.2+1)/2) else true

def AllGood (k u v : ℕ) (z : ℕ×ℕ) : Prop :=
  ∀ j : ℕ, ((step k u v)^[j] z).2≤orbitLimit k → point k ((step k u v)^[j] z)=true

theorem good_next {k u v : ℕ} {z : ℕ×ℕ} (good : AllGood k u v z) : AllGood k u v (step k u v z) := by
  intro j
  simpa only [Function.iterate_succ_apply] using good (j+1)
end OrdowskiHighOrbit

namespace OrdowskiHighOrbit
open OrdowskiMixed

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
  | f+1,x,y => (if x%4=2 ∧ y%2=1 ∧ 1023≤y then screen (x/2) ((y+1)/2) else true) &&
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
    (covers : OrdowskiHighSeeds.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (seeds : ∀ z∈c.seeds,AllGood k c.u c.v z)
    {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (size : Y≤orbitLimit k) (eqn : X^2+k=k*Y^2+4) :
    point k (X,Y)=true := by
  obtain ⟨hu,hv,unit⟩ := good
  have starts (x y : ℕ) (px : 0<x) (py : 0<y) (sm : y≤c.u) (eq : x^2+k=k*y^2+4) :
      AllGood k c.u c.v (x,y) := by
    apply seeds
    exact List.contains_iff_mem.mp (OrdowskiHighSeeds.bands_sound hk px sm eq c.rays k.sqrt 1 py covers)
  exact (OrdowskiFour.pell_induction hk hu hv unit (fun x y => AllGood k c.u c.v (x,y)) starts
    (fun _ _ h => good_next h) X Y hx hy eqn) 0 size

def NoPoint (k : ℕ) : Prop := ∀ X Y : ℕ, 0<X → 0<Y → Y≤orbitLimit k →
  X^2+k=k*Y^2+4 → point k (X,Y)=true
end OrdowskiHighOrbit

/-! Check all the bounded orbit blocks in one packet. -/
namespace OrdowskiHighOrbit

theorem packed {k width : ℕ} (c : Packet) (counts : List ℕ) (wp : 0<width) (hk : 4<k)
    (unit : 2≤c.u ∧ 0<c.v ∧ c.u^2=k*c.v^2+1)
    (coverage : OrdowskiHighSeeds.bands (fun x y => c.seeds.contains (x,y)) k c.u c.rays k.sqrt 1=true)
    (ends : ∀ i : Fin c.seeds.length, (counts[i.val]?.getD 0)*width<2^14 ∧
      pastEnd k c.u c.v width (counts[i.val]?.getD 0) c.seeds[i.val]=true)
    (test : ∀ i : Fin c.seeds.length, ∀ j : Fin (counts[i.val]?.getD 0),
      blockAt k c.u c.v width j.val c.seeds[i.val]=true) : NoPoint k := by
  intro X Y hx hy size norm
  apply packet_blocks c hk unit coverage _ hx hy size norm
  intro z mem
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  subst z
  let a : Fin c.seeds.length := ⟨i,hi⟩
  exact block_cover (by omega) wp (ends a).1 (ends a).2 (test a)
end OrdowskiHighOrbit

/-! Relate the high-quotient certificate to the four-prime Ordowski step. -/
namespace OrdowskiHigh
open OeisA224 OrdowskiThree OrdowskiMixed

private theorem bounds_list (l : List PrimePower) (four : l.length=4)
    (ord : l.Pairwise (fun v w => v.p<w.p)) {k : ℕ} (high : 256≤k)
    (E : (productN l)^2=k*productA l*(productA l-1)+1) : 256≤productA l ∧ k<1024 := by
  obtain ⟨v,w,x,y,rfl⟩ := List.length_eq_four.mp four
  simp [List.pairwise_cons] at ord
  have vw : v.p<w.p := by grind
  have wx : w.p<x.p := by grind
  have xy : x.p<y.p := by grind
  have res := high_bounds v w x y vw wx xy high (by simpa [productN,productA,mul_assoc] using E)
  simpa [productA,mul_assoc] using res

theorem finish (complete : ∀ k,256≤k → k<1024 → 0<height k → OrdowskiHighOrbit.NoPoint k) :
    OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n odd card _ _ k E
  by_contra! high
  obtain ⟨l,four,ord,nv,av⟩ := four_list odd card
  have eqL : (productN l)^2=k*productA l*(productA l-1)+1 := by rwa [nv,av]
  obtain ⟨bl,hi⟩ := bounds_list l four ord high eqL
  have big : 512≤productA l := by
    by_contra! small
    exact small_impossible l four ord (nv ▸ odd) high hi bl small eqL
  have nbig := (list_bounds (B:=3) l (fun t _ => t.lower)).2.2
  rw [four,nv] at nbig
  change 81≤n at nbig
  have bbig : 512≤a n := av ▸ big
  have bn : a n≤n := by
    by_contra! less
    have le := Nat.pow_le_pow_left (show n≤a n-1 by omega) 2
    have mid := Nat.mul_le_mul (show a n-1≤a n by omega) (le_refl (a n-1))
    have more := Nat.le_mul_of_pos_left (a n*(a n-1)) (show 0<k by omega)
    nlinarith only [E,le,mid,more]
  have ns : ¬IsSquare k := by
    rintro ⟨t,ht⟩
    exact OMA.RoughSquares.impossible_square (by omega : 0<n) (by omega : 0<a n)
      (by simpa only [pow_two] using ht.symm) (by omega : 4<k) (by omega)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using E)
  have bound := height_bound l four ord high hi ns big eqL
  rw [nv] at bound
  have active : 0<height k := by
    by_contra! no
    rw [show height k=0 by omega,pow_zero] at bound
    omega
  have cap : 2*a n-1≤OrdowskiHighOrbit.orbitLimit k :=
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ bn)).trans
      ((Nat.mul_le_mul_left 2 bound).trans_eq (pow_succ' (2:ℕ) (height k)).symm)
  have norm : (2*n)^2+k=k*(2*a n-1)^2+4 := by
    zify [show 1≤a n by omega,show 1≤2*a n by omega] at E ⊢
    linear_combination 4*E
  have test := complete k high hi active (2*n) (2*a n-1) (by omega) (by omega) cap norm
  have xp : 2*n%4=2 := by obtain ⟨j,h⟩ := odd; omega
  have yp : (2*a n-1)%2=1 := by omega
  have passed : screen n (a n)=true := by
    simpa [OrdowskiHighOrbit.point,xp,yp,show 1023≤2*a n-1 by omega,show 2*a n-1+1=2*a n by omega] using test
  have failed := screen_false l four ord
  rw [nv,av,passed] at failed
  contradiction
end OrdowskiHigh

namespace OrdowskiHighOrbit

private def pack257 : Packet := ⟨513,32,[(513,32),(16432,1025)],[(2,1),(7198,449)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked257 : NoPoint 257 := by
  apply packed (width:=48) pack257 [128,128] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack258 : Packet := ⟨257,16,[(257,16),(8240,513)],[(2,1),(3614,225)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked258 : NoPoint 258 := by
  apply packed (width:=48) pack258 [132,132] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack259 : Packet := ⟨847225,52644,[(161,10),(177,11),(515,32),(1722,107),(7403,460),(23931,1487),(55265,3434),(79196,4921),(847225,52644),(27190396,1689529)],[(2,1),(257,16),(1223,76),(3106,193),(34778,2161),(88321,5488),(419911,26092),(11940346,741937)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked259 : NoPoint 259 := by
  apply packed (width:=48) pack259 [56,56,56,56,56,56,56,56] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack260 : Packet := ⟨129,8,[(129,8),(4144,257)],[(2,1),(28,2),(128,8),(548,34),(1822,113)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked260 : NoPoint 260 := by
  apply packed (width:=48) pack260 [143,143,143,143,143] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack261 : Packet := ⟨192119201,11891880,[(97,6),(210,13),(727,45),(5299,328),(6026,373),(23377,1447),(29403,1820),(82183,5087),(111586,6907),(416941,25808),(528527,32715),(4116630,254813),(12878417,797154),(29873464,1849121),(192119201,11891880),(6177687896,382389281)],[(2,1),(2719542278,168335441)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked261 : NoPoint 261 := by
  apply packed (width:=48) pack261 [39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack262 : Packet := ⟨104980517,6485718,[(81,5),(178,11),(259,16),(696,43),(955,59),(10246,633),(164891,10187),(1659156,102503),(1824047,112690),(5307250,327883),(7131297,440573),(19569844,1209029),(104980517,6485718),(3378946388,208752005)],[(2,1),(1570,97),(8625562,532889),(1489297082,92009081)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked262 : NoPoint 262 := by
  apply packed (width:=48) pack262 [40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack263 : Packet := ⟨139128,8579,[(65,4),(81,5),(146,9),(227,14),(373,23),(5822,359),(6195,382),(12017,741),(18212,1123),(30229,1864),(139128,8579),(4482325,276392)],[(2,1),(1054,65),(17093,1054),(1978021,121970)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked263 : NoPoint 263 := by
  apply packed (width:=48) pack263 [61,61,61,61] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack264 : Packet := ⟨65,4,[(65,4),(2096,129)],[(2,1),(46,3),(178,11),(926,57)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked264 : NoPoint 264 := by
  apply packed (width:=48) pack264 [156,156,156,156] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack265 : Packet := ⟨73738369,4529712,[(49,3),(65,4),(114,7),(293,18),(700,43),(993,61),(1693,104),(6072,373),(195997,12040),(594063,36493),(790060,48533),(1384123,85026),(3558306,218585),(8500735,522196),(12059041,740781),(20559776,1262977),(73738369,4529712),(2380187584,146213761)],[(2,1),(1058,65),(8058,495),(1194198,73359),(9094798,558689),(1052896942,64678945)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked265 : NoPoint 265 := by
  apply packed (width:=48) pack265 [39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack266 : Packet := ⟨685,42,[(49,3),(212,13),(685,42),(22132,1357)],[(2,1),(9802,601)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked266 : NoPoint 266 := by
  apply packed (width:=48) pack266 [101,101] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack267 : Packet := ⟨2402,147,[(33,2),(49,3),(768,47),(817,50),(2402,147),(77681,4754)],[(2,1),(34445,2108)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked267 : NoPoint 267 := by
  apply packed (width:=48) pack267 [86,86] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack268 : Packet := ⟨4771081927,291440214,[(33,2),(49,3),(131,8),(442,27),(1457,89),(1899,116),(7154,437),(9053,553),(97684,5967),(790525,48289),(8002934,488857),(8793459,537146),(34383311,2100295),(43176770,2637441),(163913621,10012618),(534917633,32675295),(1233748887,75363208),(1768666520,108038503),(4771081927,291440214),(154443288184,9434125351)],[(2,1),(802,49),(8038,491),(701894,42875),(897262,54809),(78350606,4786025),(785184794,47962795),(68563813498,4188201499)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked268 : NoPoint 268 := by
  apply packed (width:=48) pack268 [32,32,32,32,32,32,32,32] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack269 : Packet := ⟨13449,820,[(33,2),(82,5),(2657,162),(5396,329),(13449,820),(435764,26569)],[(2,1),(193682,11809)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked269 : NoPoint 269 := by
  apply packed (width:=48) pack269 [72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack270 : Packet := ⟨5291,322,[(33,2),(115,7),(723,44),(2284,139),(5291,322),(171596,10443)],[(2,1),(542,33),(1298,79),(76358,4647)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked270 : NoPoint 270 := by
  apply packed (width:=48) pack270 [79,79,79,79] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack271 : Packet := ⟨115974983600,7044978537,[(33,2),(214,13),(2173,132),(2387,145),(11721,712),(14108,857),(25829,1569),(65766,3995),(91595,5564),(248956,15123),(340551,20687),(5357221,325428),(5697772,346115),(16752765,1017658),(22450537,1363773),(61653839,3745204),(84104376,5108977),(145758215,8854181),(667137236,40525701),(812895451,49379882),(8796091746,534324521),(53589445927,3255327008),(115974983600,7044978537),(3764788921127,228694640192)],[(2,1),(563678,34241),(27467207,1668514),(1677239216327,101885026526)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked271 : NoPoint 271 := by
  apply packed (width:=48) pack271 [28,28,28,28] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range256 (k : ℕ) (lo : 256≤k) (hi : k<272) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 256) h)
  · exact fun _ => checked257
  · exact fun _ => checked258
  · exact fun _ => checked259
  · exact fun _ => checked260
  · exact fun _ => checked261
  · exact fun _ => checked262
  · exact fun _ => checked263
  · exact fun _ => checked264
  · exact fun _ => checked265
  · exact fun _ => checked266
  · exact fun _ => checked267
  · exact fun _ => checked268
  · exact fun _ => checked269
  · exact fun _ => checked270
  · exact fun _ => checked271

private def pack272 : Packet := ⟨33,2,[(33,2),(1072,65)],[(2,1),(478,29)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked272 : NoPoint 272 := by
  apply packed (width:=48) pack272 [174,174] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack273 : Packet := ⟨727,44,[(17,1),(33,2),(347,21),(380,23),(727,44),(23644,1431)],[(2,1),(10558,639)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked273 : NoPoint 273 := by
  apply packed (width:=48) pack273 [96,96] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack274 : Packet := ⟨3959299,239190,[(17,1),(33,2),(149,9),(629,38),(778,47),(1407,85),(45802,2767),(47209,2852),(93011,5619),(419253,25328),(1770023,106931),(2189276,132259),(3959299,239190),(128886844,7786339)],[(2,1),(546,33),(978726,59127),(57619462,3480919)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked274 : NoPoint 274 := by
  apply packed (width:=48) pack274 [44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack275 : Packet := ⟨199,12,[(17,1),(33,2),(83,5),(116,7),(199,12),(6484,391)],[(2,1),(2902,175)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked275 : NoPoint 275 := by
  apply packed (width:=48) pack275 [117,117] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack276 : Packet := ⟨7775,468,[(17,1),(33,2),(50,3),(83,5),(216,13),(515,31),(1246,75),(1761,106),(3007,181),(4768,287),(7775,468),(253568,15263)],[(2,1),(182,11),(232,14),(4552,274),(5798,349),(113618,6839)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked276 : NoPoint 276 := by
  apply packed (width:=48) pack276 [72,72,72,72,72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack277 : Packet := ⟨159150073798980475849,9562401173878027020,[(17,1),(33,2),(50,3),(233,14),(2380,143),(2613,157),(20671,1242),(43955,2641),(108581,6524),(369698,22213),(1217675,73163),(2805048,168539),(6827771,410241),(50599445,3040226),(57427216,3450467),(624871605,37544896),(2556913636,153630051),(3181785241,191174947),(5738698877,344804998),(8920484118,535979945),(291194190653,17496163238),(300114674771,18032143183),(591308865424,35528306421),(891423540195,53560449604),(4157003026204,249770104837),(42461453802235,2551261497974),(46618456828439,2801031602811),(368790651601308,22158482717651),(784199760031055,47117997038113),(1937190171663418,116394476793877),(6595770275021309,396301427419744),(21724500996727345,1305298759053109),(50044772268475999,3006898945525962),(121814045533679343,7319096650105033),(902743091004231400,54240575496261193),(1024557136537910743,61559672146366226),(11148314456383338830,669837296959923453),(45617814962071266063,2740908859986060038),(56766129418454604893,3410746156945983491),(102383944380525870956,6151655016932043529),(159150073798980475849,9562401173878027020),(5195186305947901098124,312148492581028908169)],[(2,1),(13298,799),(674770,40543),(962607130,57837457),(22567862211410,1355971423393),(32194651615075490,1934389140060607),(1633627364206307458,98155155396891391),(2330484977566252532842,140025271451224421809)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked277 : NoPoint 277 := by
  apply packed (width:=48) pack277 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack278 : Packet := ⟨2501,150,[(17,1),(50,3),(817,49),(1684,101),(2501,150),(81716,4901)],[(2,1),(36698,2201)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked278 : NoPoint 278 := by
  apply packed (width:=48) pack278 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack279 : Packet := ⟨1520,91,[(17,1),(50,3),(117,7),(167,10),(451,27),(1069,64),(1520,91),(49709,2976)],[(2,1),(29,2),(250,15),(835,50),(6698,401),(22349,1338)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked279 : NoPoint 279 := by
  apply packed (width:=48) pack279 [87,87,87,87,87,87] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack280 : Packet := ⟨251,15,[(17,1),(50,3),(67,4),(184,11),(251,15),(8216,491)],[(2,1),(82,5),(418,25),(3698,221)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked280 : NoPoint 280 := by
  apply packed (width:=48) pack280 [112,112,112,112] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack281 : Packet := ⟨2262200630049,134951575480,[(17,1),(67,4),(285,17),(352,21),(637,38),(4174,249),(25681,1532),(29855,1781),(55536,3313),(251999,15033),(811533,48412),(1063532,63445),(34844557,2078652),(35908089,2142097),(142568824,8504943),(606183385,36161869),(748752209,44666812),(1354935594,80828681),(8878365773,529638898),(54625130232,3258662069),(63503496005,3788300967),(118128626237,7046963036),(536018000953,31976153111),(1726182629096,102975422369),(2262200630049,134951575480),(74116602790664,4421425837729)],[(2,1),(33396991449782,1992297479089)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked281 : NoPoint 281 := by
  apply packed (width:=48) pack281 [24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack282 : Packet := ⟨2351,140,[(17,1),(67,4),(84,5),(403,24),(487,29),(1864,111),(2351,140),(77096,4591)],[(2,1),(34778,2071)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked282 : NoPoint 282 := by
  apply packed (width:=48) pack282 [83,83] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack283 : Packet := ⟨138274082,8219541,[(17,1),(84,5),(101,6),(185,11),(286,17),(1043,62),(10716,637),(11759,699),(187101,11122),(198860,11821),(2175701,129332),(6725963,399817),(8901664,529149),(15627627,928966),(24529291,1458115),(113744791,6761426),(138274082,8219541),(4538515415,269786738)],[(2,1),(1413,84),(71597,4256),(269414,16015),(13650786,811455),(2049581939,121835000)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked283 : NoPoint 283 := by
  apply packed (width:=48) pack283 [36,36,36,36,36,36] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack284 : Packet := ⟨24220799,1437240,[(17,1),(101,6),(118,7),(455,27),(1028,61),(1483,88),(6960,413),(57163,3392),(235612,13981),(292775,17373),(821162,48727),(2756261,163554),(3577423,212281),(20643376,1224959),(24220799,1437240),(795708944,47216639)],[(2,1),(286,17),(1702,101),(51686,3067),(65606,3893),(1992262,118219),(11846206,702943),(359734562,21346319)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked284 : NoPoint 284 := by
  apply packed (width:=48) pack284 [40,40,40,40,40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack285 : Packet := ⟨2431,144,[(17,1),(135,8),(287,17),(2144,127),(2431,144),(79936,4735)],[(2,1),(36178,2143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked285 : NoPoint 285 := by
  apply packed (width:=48) pack285 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack286 : Packet := ⟨561835,33222,[(17,1),(186,11),(575,34),(1911,113),(4397,260),(15102,893),(49703,2939),(512132,30283),(561835,33222),(18490852,1093387)],[(2,1),(2858,169),(27718,1639),(8377822,495391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked286 : NoPoint 286 := by
  apply packed (width:=48) pack286 [50,50,50,50] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack287 : Packet := ⟨288,17,[(17,1),(271,16),(288,17),(9487,560)],[(2,1),(4303,254)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked287 : NoPoint 287 := by
  apply packed (width:=48) pack287 [110,110] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range272 (k : ℕ) (lo : 272≤k) (hi : k<288) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked272
  · exact fun _ => checked273
  · exact fun _ => checked274
  · exact fun _ => checked275
  · exact fun _ => checked276
  · exact fun _ => checked277
  · exact fun _ => checked278
  · exact fun _ => checked279
  · exact fun _ => checked280
  · exact fun _ => checked281
  · exact fun _ => checked282
  · exact fun _ => checked283
  · exact fun _ => checked284
  · exact fun _ => checked285
  · exact fun _ => checked286
  · exact fun _ => checked287

private def pack288 : Packet := ⟨17,1,[(17,1),(560,33)],[(2,1),(254,15)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked288 : NoPoint 288 := by
  apply packed (width:=48) pack288 [198,198] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack290 : Packet := ⟨579,34,[(579,34),(19703,1157)],[(2,1),(118,7),(698,41),(8702,511)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked290 : NoPoint 290 := by
  apply packed (width:=48) pack290 [99,99,99,99] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack291 : Packet := ⟨290,17,[(290,17),(9877,579)],[(2,1),(4367,256)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked291 : NoPoint 291 := by
  apply packed (width:=48) pack291 [105,105] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack292 : Packet := ⟨2281249,133500,[(188,11),(393,23),(581,34),(2136,125),(17669,1034),(55143,3227),(72812,4261),(200767,11749),(2281249,133500),(77763233,4550749)],[(2,1),(290,17),(2922,171),(112422,6579),(1131790,66233),(34419502,2014249)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked292 : NoPoint 292 := by
  apply packed (width:=48) pack292 [44,44,44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack293 : Packet := ⟨12320649,719780,[(137,8),(154,9),(291,17),(2482,145),(84679,4947),(679914,39721),(764593,44668),(1444507,84389),(12320649,719780),(420346573,24556909)],[(2,1),(42194,2465),(186254242,10881089)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked293 : NoPoint 293 := by
  apply packed (width:=48) pack293 [19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack294 : Packet := ⟨4801,280,[(103,6),(120,7),(583,34),(703,41),(4801,280),(163937,9561)],[(2,1),(394,23),(1766,103),(72718,4241)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked294 : NoPoint 294 := by
  apply packed (width:=48) pack294 [34,34,34,34] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack295 : Packet := ⟨2024999,117900,[(86,5),(103,6),(292,17),(979,57),(2250,131),(14479,843),(31208,1817),(108103,6294),(247414,14405),(355517,20699),(2024999,117900),(69205483,4029299)],[(2,1),(1477,86),(199477,11614),(30730502,1789199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked295 : NoPoint 295 := by
  apply packed (width:=48) pack295 [44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack296 : Packet := ⟨3699,215,[(69,4),(86,5),(671,39),(757,44),(3699,215),(126523,7354)],[(2,1),(56242,3269)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked296 : NoPoint 296 := by
  apply packed (width:=48) pack296 [75,75] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack297 : Packet := ⟨48599,2820,[(69,4),(224,13),(293,17),(517,30),(1327,77),(1844,107),(3171,184),(11357,659),(48599,2820),(1663723,96539)],[(2,1),(740342,42959)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked297 : NoPoint 297 := by
  apply packed (width:=48) pack297 [58,58] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack298 : Packet := ⟨335473872499,19433479650,[(52,3),(69,4),(328,19),(1709,99),(2037,118),(3746,217),(20767,1203),(86814,5029),(107581,6232),(409557,23725),(14032519,812882),(42507114,2462371),(56539633,3275253),(268665646,15563383),(1399867863,81092168),(1668533509,96655551),(3068401372,177747719),(17010540369,985394146),(71110562848,4119324303),(88121103217,5104718449),(335473872499,19433479650),(11494232768183,665843026549)],[(2,1),(26222,1519),(690766,40015),(71391266,4135585),(1880659522,108943681),(5120229190702,296606913199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked298 : NoPoint 298 := by
  apply packed (width:=48) pack298 [25,25,25,25,25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack299 : Packet := ⟨415,24,[(52,3),(121,7),(415,24),(14231,823)],[(2,1),(67,4),(899,52),(6346,367)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked299 : NoPoint 299 := by
  apply packed (width:=48) pack299 [46,46,46,46] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack300 : Packet := ⟨1351,78,[(52,3),(433,25),(1351,78),(46367,2677)],[(2,1),(398,23),(502,29),(20698,1195)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked300 : NoPoint 300 := by
  apply packed (width:=48) pack300 [42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack301 : Packet := ⟨5883392537695,339113108232,[(35,2),(52,3),(347,20),(1093,63),(1440,83),(3973,229),(9386,541),(13359,770),(22745,1311),(195319,11258),(2171254,125149),(4537827,261556),(20322562,1171373),(45182951,2604302),(517335023,29818695),(4183863135,241153862),(4701198158,270972557),(8885061293,512126419),(22471320744,1295225395),(53827702781,3102577209),(76299023525,4397802604),(282724773356,16295985021),(1772647663661,102173712730),(2055372437017,118469697751),(5883392537695,339113108232),(202090718718647,11648315377639)],[(2,1),(2238,129),(517722,29841),(7295038,420479),(119764118,6903089),(1687553922,97268991),(390380178918,22501139439),(90306260502442,5205166321231)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked301 : NoPoint 301 := by
  apply packed (width:=48) pack301 [23,23,23,23,23,23,23,23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack302 : Packet := ⟨4276623,246092,[(35,2),(52,3),(87,5),(139,8),(643,37),(1425,82),(2068,119),(34513,1986),(36581,2105),(107675,6196),(467281,26889),(574956,33085),(1042237,59974),(1617193,93059),(4276623,246092),(147022375,8460187)],[(2,1),(65766538,3784439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked302 : NoPoint 302 := by
  apply packed (width:=48) pack302 [42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack303 : Packet := ⟨2524,145,[(35,2),(87,5),(470,27),(1027,59),(2524,145),(86843,4989)],[(2,1),(103,6),(3638,209),(38887,2234)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked303 : NoPoint 303 := by
  apply packed (width:=48) pack303 [78,78,78,78] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range288 (k : ℕ) (lo : 288≤k) (hi : k<304) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked288
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 289) h)
  · exact fun _ => checked290
  · exact fun _ => checked291
  · exact fun _ => checked292
  · exact fun _ => checked293
  · exact fun _ => checked294
  · exact fun _ => checked295
  · exact fun _ => checked296
  · exact fun _ => checked297
  · exact fun _ => checked298
  · exact fun _ => checked299
  · exact fun _ => checked300
  · exact fun _ => checked301
  · exact fun _ => checked302
  · exact fun _ => checked303

private def pack304 : Packet := ⟨57799,3315,[(35,2),(122,7),(279,16),(401,23),(680,39),(1081,62),(1761,101),(2842,163),(7445,427),(25177,1444),(57799,3315),(1990343,114154)],[(2,1),(226,13),(610,35),(14210,815),(38306,2197),(892162,51169)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked304 : NoPoint 304 := by
  apply packed (width:=48) pack304 [57,57,57,57,57,57] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack305 : Packet := ⟨489,28,[(35,2),(227,13),(489,28),(16853,965)],[(2,1),(7562,433)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked305 : NoPoint 305 := by
  apply packed (width:=48) pack305 [45,45] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack306 : Packet := ⟨35,2,[(35,2),(1207,69)],[(2,1),(542,31)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked306 : NoPoint 306 := by
  apply packed (width:=48) pack306 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack307 : Packet := ⟨88529282,5052633,[(18,1),(35,2),(403,23),(2050,117),(2453,140),(9409,537),(162406,9269),(496627,28344),(659033,37613),(3791792,216409),(42368745,2418112),(46160537,2634521),(88529282,5052633),(3056156125,174424043)],[(2,1),(15962,911),(840257,47956),(1374099767,78424016)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked307 : NoPoint 307 := by
  apply packed (width:=48) pack307 [35,35,35,35] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack308 : Packet := ⟨351,20,[(18,1),(35,2),(158,9),(193,11),(351,20),(12127,691)],[(2,1),(68,4),(86,5),(614,35),(772,44),(5458,311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked308 : NoPoint 308 := by
  apply packed (width:=48) pack308 [22,22,22,22,22,22] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack309 : Packet := ⟨64202725495,3652365444,[(18,1),(35,2),(88,5),(123,7),(334,19),(1459,83),(1793,102),(3252,185),(5045,287),(43612,2481),(266717,15173),(310329,17654),(3370007,191713),(3680336,209367),(25452023,1447915),(207296520,11792687),(232748543,13240602),(440045063,25033289),(672793606,38273891),(3131219487,178128853),(6935232580,394531597),(10066452067,572660450),(27068136714,1539852497),(37134588781,2112512947),(64202725495,3652365444),(2220027255611,126292938043)],[(2,1),(826,47),(11852084342,674241521),(1000175471206,56897994607)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked309 : NoPoint 309 := by
  apply packed (width:=48) pack309 [26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack310 : Packet := ⟨848719,48204,[(18,1),(35,2),(53,3),(88,5),(493,28),(1567,89),(2060,117),(5687,323),(7747,440),(28928,1643),(152387,8655),(181315,10298),(333702,18953),(515017,29251),(848719,48204),(29371463,1668187)],[(2,1),(122,7),(3222,183),(40302,2289),(1058962,60145),(13245802,752311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked310 : NoPoint 310 := by
  apply packed (width:=48) pack310 [47,47,47,47,47,47] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack311 : Packet := ⟨16883880,957397,[(18,1),(35,2),(53,3),(141,8),(194,11),(1305,74),(4109,233),(71158,4035),(217583,12338),(1376656,78063),(1594239,90401),(4565134,258865),(6159373,349266),(10724507,608131),(16883880,957397),(584776427,33159629)],[(2,1),(263982707,14969086)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked311 : NoPoint 311 := by
  apply packed (width:=48) pack311 [39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack312 : Packet := ⟨53,3,[(18,1),(35,2),(53,3),(1837,104)],[(2,1),(50,3),(158,9),(830,47)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked312 : NoPoint 312 := by
  apply packed (width:=48) pack312 [143,143,143,143] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack313 : Packet := ⟨32188120829134849,1819380158564160,[(18,1),(53,3),(230,13),(2583,146),(2813,159),(5396,305),(19001,1074),(43398,2453),(105797,5980),(360789,20393),(466586,26373),(827375,46766),(9567711,540799),(39098219,2209962),(87764149,4960723),(126862368,7170685),(4401084661,248764013),(4527947029,255934698),(13456978719,760633409),(58355861905,3298468334),(655371459674,37043785083),(713727321579,40342253417),(1369098781253,77386038500),(4821023665338,272500368917),(11011146111929,622386776334),(26843315889196,1517273921585),(91541093779517,5174208541089),(118384409668713,6691482462674),(209925503448230,11865691003763),(2427564947599243,137214083504067),(9920185293845202,560722025020031),(22267935535289647,1258658133544129),(32188120829134849,1819380158564160),(1116664043725874513,63117583524725569)],[(2,1),(553382,31279),(8986675871002,507956952751),(505089747972312382,28549360512006529)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked313 : NoPoint 313 := by
  apply packed (width:=48) pack313 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack314 : Packet := ⟨392499,22150,[(18,1),(53,3),(71,4),(124,7),(319,18),(443,25),(15381,868),(15824,893),(47029,2654),(62853,3547),(109882,6201),(282617,15949),(392499,22150),(13627583,769049)],[(2,1),(1258,71),(48358,2729),(6170102,348199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked314 : NoPoint 314 := by
  apply packed (width:=48) pack314 [23,23,23,23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack315 : Packet := ⟨71,4,[(18,1),(53,3),(71,4),(2467,139)],[(2,1),(1118,63)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked315 : NoPoint 315 := by
  apply packed (width:=48) pack315 [60,60] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack316 : Packet := ⟨12799,720,[(18,1),(71,4),(160,9),(1351,76),(2862,161),(9937,559),(12799,720),(445103,25039)],[(2,1),(1262,71),(1582,89),(201922,11359)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked316 : NoPoint 316 := by
  apply packed (width:=48) pack316 [66,66,66,66] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack317 : Packet := ⟨248678907849,13967198980,[(18,1),(89,5),(730,41),(819,46),(2368,133),(5555,312),(7923,445),(68939,3872),(283679,15933),(352618,19805),(12272691,689303),(12625309,709108),(62773927,3525735),(514816725,28914988),(577590652,32440723),(1669998029,93796434),(3917586710,220033591),(5587584739,313830025),(48618264622,2730673791),(200060643227,11236525189),(248678907849,13967198980),(8655143510093,486121290509)],[(2,1),(3930244260962,220744509889)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked317 : NoPoint 317 := by
  apply packed (width:=48) pack317 [25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack318 : Packet := ⟨107,6,[(18,1),(89,5),(107,6),(3727,209)],[(2,1),(1694,95)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked318 : NoPoint 318 := by
  apply packed (width:=48) pack318 [124,124] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack319 : Packet := ⟨12901780,722361,[(18,1),(125,7),(643,36),(768,43),(3715,208),(11913,667),(15628,875),(58797,3292),(250816,14043),(309613,17335),(1798881,100718),(11102899,621643),(12901780,722361),(449763419,25181917)],[(2,1),(31,2),(321,18),(607,34),(2554,143),(24594,1377),(82623,4626),(795617,44546),(3346946,187393),(6325482,354159),(60911138,3410369),(204629599,11457058)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked319 : NoPoint 319 := by
  apply packed (width:=48) pack319 [39,39,39,39,39,39,39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range304 (k : ℕ) (lo : 304≤k) (hi : k<320) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked304
  · exact fun _ => checked305
  · exact fun _ => checked306
  · exact fun _ => checked307
  · exact fun _ => checked308
  · exact fun _ => checked309
  · exact fun _ => checked310
  · exact fun _ => checked311
  · exact fun _ => checked312
  · exact fun _ => checked313
  · exact fun _ => checked314
  · exact fun _ => checked315
  · exact fun _ => checked316
  · exact fun _ => checked317
  · exact fun _ => checked318
  · exact fun _ => checked319

private def pack320 : Packet := ⟨161,9,[(18,1),(143,8),(161,9),(5617,314)],[(2,1),(142,8),(178,10),(2558,143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked320 : NoPoint 320 := by
  apply packed (width:=48) pack320 [21,21,21,21] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack322 : Packet := ⟨323,18,[(18,1),(305,17),(323,18),(11287,629)],[(2,1),(5150,287)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked322 : NoPoint 322 := by
  apply packed (width:=48) pack322 [98,98] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack323 : Packet := ⟨18,1,[(18,1),(629,35)],[(2,1),(287,16)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked323 : NoPoint 323 := by
  apply packed (width:=48) pack323 [177,177] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack325 : Packet := ⟨649,36,[(649,36),(23382,1297)],[(2,1),(10402,577)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked325 : NoPoint 325 := by
  apply packed (width:=48) pack325 [93,93] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack326 : Packet := ⟨325,18,[(325,18),(11718,649)],[(2,1),(5218,289)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked326 : NoPoint 326 := by
  apply packed (width:=48) pack326 [44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack327 : Packet := ⟨217,12,[(217,12),(7830,433)],[(2,1),(107,6),(325,18),(3490,193)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked327 : NoPoint 327 := by
  apply packed (width:=48) pack327 [104,104,104,104] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack328 : Packet := ⟨163,9,[(163,9),(5886,325)],[(2,1),(162,9),(2626,145)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked328 : NoPoint 328 := by
  apply packed (width:=48) pack328 [115,115,115] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack329 : Packet := ⟨2376415,131016,[(127,7),(526,29),(1179,65),(1705,94),(2884,159),(13241,730),(16125,889),(29366,1619),(74857,4127),(328794,18127),(2376415,131016),(85879734,4734703)],[(2,1),(562,31),(2630,145),(146830,8095),(686954,37873),(38351434,2114383)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked329 : NoPoint 329 := by
  apply packed (width:=48) pack329 [42,42,42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack330 : Packet := ⟨109,6,[(109,6),(3942,217)],[(2,1),(1762,97)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked330 : NoPoint 330 := by
  apply packed (width:=48) pack330 [118,118] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack331 : Packet := ⟨2785589801443970,153109862634573,[(91,5),(473,26),(564,31),(3857,212),(8278,455),(28691,1577),(36969,2032),(65660,3609),(168289,9250),(233949,12859),(636187,34968),(870136,47827),(10207683,561065),(21285502,1169957),(31493185,1731022),(52778687,2900979),(928730864,51047665),(981509551,53948644),(1910240415,104996309),(4801990381,263941262),(54732134606,3008350191),(59534124987,3272291453),(173800384580,9552933097),(233334509567,12825224550),(640469403714,35203382197),(873803913281,48028606747),(1514273316995,83231988944),(5416623864266,297724573579),(12347521045527,678681136102),(79501750137428,4369811390191),(91849271182955,5048492526293),(538748106052203,29612274021656),(2785589801443970,153109862634573),(100819980958035123,5541567328866284)],[(2,1),(44683,2456),(10192778324818,560245764961),(45108184929155723,2479370076174824)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked331 : NoPoint 331 := by
  apply packed (width:=48) pack331 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack332 : Packet := ⟨13447,738,[(73,4),(91,5),(164,9),(1403,77),(1567,86),(2970,163),(13447,738),(487062,26731)],[(2,1),(1330,73),(1658,91),(218122,11971)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked332 : NoPoint 332 := by
  apply packed (width:=48) pack332 [62,62,62,62] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack333 : Packet := ⟨73,4,[(73,4),(2646,145)],[(2,1),(1186,65)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked333 : NoPoint 333 := by
  apply packed (width:=48) pack333 [24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack334 : Packet := ⟨63804373719695,3491219999244,[(55,3),(73,4),(128,7),(201,11),(530,29),(2851,156),(3381,185),(9613,526),(22607,1237),(258290,14133),(280897,15370),(1100981,60243),(7987764,437071),(144880733,7927521),(1022152895,55929718),(3211339418,175716675),(4233492313,231646393),(49779754861,2723826998),(103793002035,5679300389),(257365758931,14082427776),(361158760966,19761728165),(2063159563761,112891068601),(4487477888488,245543865367),(6550637452249,358434933968),(11038115340737,603978799335),(17588752792986,962413733303),(63804373719695,3491219999244),(2314546206702006,126646333706087)],[(2,1),(1334,73),(1898458,103879),(42140782,2305841),(249822646,13669687),(5545406674,303431153),(7891479494078,431802546239),(1038458732308106,56821933721207)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked334 : NoPoint 334 := by
  apply packed (width:=48) pack334 [4,4,4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack335 : Packet := ⟨604,33,[(55,3),(183,10),(604,33),(21927,1198)],[(2,1),(9847,538)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked335 : NoPoint 335 := by
  apply packed (width:=48) pack335 [41,41] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range320 (k : ℕ) (lo : 320≤k) (hi : k<336) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked320
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 321) h)
  · exact fun _ => checked322
  · exact fun _ => checked323
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 324) h)
  · exact fun _ => checked325
  · exact fun _ => checked326
  · exact fun _ => checked327
  · exact fun _ => checked328
  · exact fun _ => checked329
  · exact fun _ => checked330
  · exact fun _ => checked331
  · exact fun _ => checked332
  · exact fun _ => checked333
  · exact fun _ => checked334
  · exact fun _ => checked335

private def pack336 : Packet := ⟨55,3,[(55,3),(1998,109)],[(2,1),(898,49)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked336 : NoPoint 336 := by
  apply packed (width:=48) pack336 [59,59] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack337 : Packet := ⟨2063810353129713793,112422913565764752,[(37,2),(55,3),(202,11),(257,14),(3029,165),(6315,344),(28289,1541),(34604,1885),(132101,7196),(430907,23473),(563008,30669),(2682939,146149),(5928886,322967),(67900685,3698786),(73829571,4021753),(289389398,15764045),(363218969,19785798),(1015827336,55335641),(36933003065,2011868874),(74881833466,4079073389),(111814836531,6090942263),(410326343059,22351900178),(522141179590,28442842441),(6153879318549,335223167029),(12829899816688,698889176499),(57473478585301,3130779873025),(70303378401989,3829669049524),(268383613791268,14619787021597),(875454219775793,47689030114315),(1143837833567061,62308817135912),(5450805554044037,296924298657963),(12045448941655135,656157414451838),(137950743912250522,7514655857628181),(149996192853905657,8170813272080019),(587939322473967493,32027095673868238),(737935515327873150,40197908945948257),(2063810353129713793,112422913565764752),(75035108227997569698,4087422797313479329)],[(2,1),(896418,48831),(4352698742,237106609),(78945142810,4300415953),(383330570961870,20881346767647),(33758901165403293838,1838964525998184289)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked337 : NoPoint 337 := by
  apply packed (width:=48) pack337 [15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack339 : Packet := ⟨97970,5321,[(37,2),(92,5),(221,12),(313,17),(5542,301),(5855,318),(17252,937),(40359,2192),(97970,5321),(3567279,193748)],[(2,1),(902,49),(18191,988),(1607879,87328)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked339 : NoPoint 339 := by
  apply packed (width:=48) pack339 [26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack340 : Packet := ⟨285769,15498,[(37,2),(129,7),(166,9),(295,16),(461,25),(756,41),(6509,353),(7265,394),(13774,747),(21039,1141),(34813,1888),(125478,6805),(285769,15498),(10413162,564733)],[(2,1),(32,2),(202,11),(682,37),(848,46),(2858,155),(16798,911),(56608,3070),(70382,3817),(237182,12863),(1394032,75602),(4697782,254773)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked340 : NoPoint 340 := by
  apply packed (width:=48) pack340 [21,21,21,21,21,21,21,21,21,21,21,21] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack341 : Packet := ⟨10626551,575460,[(37,2),(240,13),(277,15),(2456,133),(5189,281),(7645,414),(20479,1109),(28124,1523),(76727,4155),(641940,34763),(718667,38918),(4953942,268271),(10626551,575460),(387509778,20984831)],[(2,1),(174978758,9475631)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked341 : NoPoint 341 := by
  apply packed (width:=48) pack341 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack342 : Packet := ⟨37,2,[(37,2),(1350,73)],[(2,1),(610,33)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked342 : NoPoint 342 := by
  apply packed (width:=48) pack342 [147,147] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack343 : Packet := ⟨130576328,7050459,[(19,1),(37,2),(426,23),(463,25),(2741,148),(8686,469),(11427,617),(202945,10958),(214372,11575),(846061,45683),(4444677,239990),(5290738,285673),(62642795,3382393),(67933533,3668066),(130576328,7050459),(4768681341,257484590)],[(2,1),(15094,815),(1466323,79174),(2157154781,116475410)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked343 : NoPoint 343 := by
  apply packed (width:=48) pack343 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack344 : Packet := ⟨10405,561,[(19,1),(37,2),(167,9),(204,11),(779,42),(983,53),(4711,254),(5694,307),(10405,561),(380274,20503)],[(2,1),(686,37),(2578,139),(172174,9283)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked344 : NoPoint 344 := by
  apply packed (width:=48) pack344 [30,30,30,30] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack346 : Packet := ⟨17299,930,[(19,1),(37,2),(56,3),(93,5),(3404,183),(3497,188),(6901,371),(10398,559),(17299,930),(633162,34039)],[(2,1),(287182,15439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked346 : NoPoint 346 := by
  apply packed (width:=48) pack346 [61,61] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack347 : Packet := ⟨641602,34443,[(19,1),(37,2),(56,3),(149,8),(652,35),(801,43),(14269,766),(15070,809),(74549,4002),(164168,8813),(238717,12815),(402885,21628),(641602,34443),(23500557,1261576)],[(2,1),(1043,56),(105490,5663),(10668517,572716)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked347 : NoPoint 347 := by
  apply packed (width:=48) pack347 [45,45,45,45] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack350 : Packet := ⟨449,24,[(19,1),(56,3),(131,7),(318,17),(449,24),(16482,881)],[(2,1),(7502,401)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked350 : NoPoint 350 := by
  apply packed (width:=48) pack350 [18,18] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack351 : Packet := ⟨62425,3332,[(19,1),(56,3),(75,4),(281,15),(637,34),(1555,83),(3747,200),(12796,683),(16543,883),(45882,2449),(62425,3332),(2293182,122401)],[(2,1),(1044682,55761)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked351 : NoPoint 351 := by
  apply packed (width:=48) pack351 [26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range336 (k : ℕ) (lo : 336≤k) (hi : k<352) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked336
  · exact fun _ => checked337
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 338) h)
  · exact fun _ => checked339
  · exact fun _ => checked340
  · exact fun _ => checked341
  · exact fun _ => checked342
  · exact fun _ => checked343
  · exact fun _ => checked344
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 345) h)
  · exact fun _ => checked346
  · exact fun _ => checked347
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 348) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 349) h)
  · exact fun _ => checked350
  · exact fun _ => checked351

private def pack352 : Packet := ⟨77617,4137,[(19,1),(75,4),(394,21),(3621,193),(18499,986),(59118,3151),(77617,4137),(2853330,152083)],[(2,1),(130,7),(262,14),(3302,176),(4090,218),(51482,2744),(103358,5509),(1300990,69343)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked352 : NoPoint 352 := by
  apply packed (width:=48) pack352 [53,53,53,53,53,53,53,53] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack353 : Packet := ⟨10157115393,540608704,[(19,1),(75,4),(94,5),(263,14),(357,19),(620,33),(977,52),(1597,85),(2574,137),(4171,222),(10916,581),(15087,803),(56177,2990),(71264,3793),(2621681,139538),(2692945,143331),(10700516,569531),(13393461,712862),(37487438,1995255),(50880899,2708117),(88368337,4703372),(139249236,7411489),(227617573,12114861),(366866809,19526350),(594484382,31641211),(1555835573,82808772),(2150319955,114449983),(8006795438,426158721),(10157115393,540608704),(373662949586,19888072065)],[(2,1),(170520641726,9075897985)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked353 : NoPoint 353 := by
  apply packed (width:=48) pack353 [12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack354 : Packet := ⟨258065,13716,[(19,1),(94,5),(207,11),(508,27),(9351,497),(19210,1021),(47771,2539),(210294,11177),(258065,13716),(9500634,504953)],[(2,1),(470,25),(2126,113),(21242,1129),(96050,5105),(4339334,230633)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked354 : NoPoint 354 := by
  apply packed (width:=48) pack354 [49,48,48,48,48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack355 : Packet := ⟨954809,50676,[(19,1),(113,6),(358,19),(1187,63),(1545,82),(10457,555),(12002,637),(46463,2466),(151391,8035),(803418,42641),(954809,50676),(35176542,1866977)],[(2,1),(73,4),(282,15),(2487,132),(67377,3576),(593562,31503),(2258863,119888),(16080362,853457)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked355 : NoPoint 355 := by
  apply packed (width:=48) pack355 [42,42,42,42,42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack357 : Packet := ⟨3401,180,[(19,1),(170,9),(359,19),(3042,161),(3401,180),(125478,6641)],[(2,1),(57458,3041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked357 : NoPoint 357 := by
  apply packed (width:=48) pack357 [72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack358 : Packet := ⟨176579805797,9332532726,[(19,1),(227,12),(246,13),(473,25),(719,38),(2630,139),(3349,177),(5979,316),(27265,1441),(33244,1757),(193485,10226),(420214,22209),(7757337,409988),(15934888,842185),(87431777,4620913),(103366665,5463098),(500898437,26473305),(604265102,31936403),(1105163539,58409708),(3919755719,207165527),(5024919258,265575235),(8944674977,472740762),(13969594235,738315997),(162610211562,8594216729),(176579805797,9332532726),(6519483220254,344565394865)],[(2,1),(5014,265),(6233449462,329448041),(2987887104314,157914740345)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked358 : NoPoint 358 := by
  apply packed (width:=48) pack358 [11,11,11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack360 : Packet := ⟨19,1,[(19,1),(702,37)],[(2,1),(322,17)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked360 : NoPoint 360 := by
  apply packed (width:=48) pack360 [79,79] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack362 : Packet := ⟨723,38,[(723,38),(27493,1445)],[(2,1),(12310,647)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked362 : NoPoint 362 := by
  apply packed (width:=48) pack362 [87,87] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack364 : Packet := ⟨4954951,259710,[(229,12),(248,13),(725,38),(2423,127),(3148,165),(27607,1447),(30755,1612),(119872,6283),(270499,14178),(390371,20461),(4954951,259710),(188678509,9889441)],[(2,1),(54,3),(362,19),(782,41),(5094,267),(26882,1409),(33178,1739),(175086,9177),(1140358,59771),(2462098,129049),(16035966,840513),(84624538,4435531)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked364 : NoPoint 364 := by
  apply packed (width:=48) pack364 [40,40,40,40,40,40,40,40,40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack365 : Packet := ⟨23915529,1251796,[(172,9),(191,10),(363,19),(3458,181),(131767,6897),(1189361,62254),(1321128,69151),(2510489,131405),(23915529,1251796),(911300591,47699653)],[(2,1),(65702,3439),(409074482,21411937)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked365 : NoPoint 365 := by
  apply packed (width:=48) pack365 [17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack366 : Packet := ⟨907925,47458,[(134,7),(153,8),(287,15),(440,23),(1167,61),(14444,755),(30055,1571),(44499,2326),(74554,3897),(119053,6223),(907925,47458),(34620203,1809627)],[(2,1),(15553778,813009)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked366 : NoPoint 366 := by
  apply packed (width:=48) pack366 [4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack367 : Packet := ⟨19019995568,992835687,[(115,6),(249,13),(364,19),(1341,70),(1705,89),(3046,159),(7797,407),(10843,566),(137913,7199),(2631190,137347),(31712193,1655363),(34343383,1792710),(100398959,5240783),(134742342,7033493),(235141301,12274276),(840166245,43856321),(1075307546,56130597),(2990781337,156117515),(19019995568,992835687),(725750612921,37883873621)],[(2,1),(2567,134),(119273,6226),(28943090,1510817),(1344792230,70197583),(326330705993,17034324194)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked367 : NoPoint 367 := by
  apply packed (width:=48) pack367 [26,26,26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range352 (k : ℕ) (lo : 352≤k) (hi : k<368) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked352
  · exact fun _ => checked353
  · exact fun _ => checked354
  · exact fun _ => checked355
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 356) h)
  · exact fun _ => checked357
  · exact fun _ => checked358
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 359) h)
  · exact fun _ => checked360
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 361) h)
  · exact fun _ => checked362
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 363) h)
  · exact fun _ => checked364
  · exact fun _ => checked365
  · exact fun _ => checked366
  · exact fun _ => checked367

private def pack368 : Packet := ⟨1151,60,[(96,5),(211,11),(1151,60),(43949,2291)],[(2,1),(94,5),(2206,115),(19778,1031)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked368 : NoPoint 368 := by
  apply packed (width:=48) pack368 [7,7,7,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack370 : Packet := ⟨213859,11118,[(77,4),(327,17),(12503,650),(50339,2617),(213859,11118),(8176981,425101)],[(2,1),(442,23),(88502,4601),(3685942,191623)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked370 : NoPoint 370 := by
  apply packed (width:=48) pack370 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack372 : Packet := ⟨12151,630,[(58,3),(135,7),(1678,87),(3491,181),(12151,630),(465229,24121)],[(2,1),(250,13),(308,16),(7252,376),(8930,463),(210058,10891)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked372 : NoPoint 372 := by
  apply packed (width:=48) pack372 [32,32,32,32,32,32] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack373 : Packet := ⟨52387849,2712540,[(58,3),(309,16),(1603,83),(5118,265),(196087,10153),(593379,30724),(3162982,163773),(16408289,849589),(52387849,2712540),(2007146551,103926109)],[(2,1),(907001722,46962769)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked373 : NoPoint 373 := by
  apply packed (width:=48) pack373 [35,35] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack374 : Packet := ⟨3365,174,[(39,2),(58,3),(1083,56),(1141,59),(3365,174),(129011,6671)],[(2,1),(134,7),(4622,239),(58346,3017)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked374 : NoPoint 374 := by
  apply packed (width:=48) pack374 [14,14,14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack377 : Packet := ⟨233,12,[(39,2),(97,5),(233,12),(8951,461)],[(2,1),(4058,209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked377 : NoPoint 377 := by
  apply packed (width:=48) pack377 [48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack379 : Packet := ⟨12941197220540690,664744650125541,[(39,2),(292,15),(915,47),(2122,109),(5159,265),(33076,1699),(402071,20653),(435147,22352),(2142659,110061),(2577806,132413),(4720465,242474),(7298271,374887),(26615278,1367135),(113759383,5843427),(2188043555,112392248),(8865933603,455412419),(28785844364,1478629505),(37651777967,1934041924),(66437622331,3412671429),(104089400298,5346713353),(482795223523,24799524841),(586884623821,30146238194),(7525410709375,386554383169),(45739348880071,2349472537208),(99004108469517,5085499457585),(243747565819105,12520471452378),(830246805926832,42646913814719),(6055475207306929,311048868155411),(12941197220540690,664744650125541),(497820969587853149,25571345572925969)],[(2,1),(10610,545),(12889030,662065),(154971203,7960336),(15657583034,804276017),(188258889835,9670209620),(228696744400355,11747362686040),(226055827956498659,11611707920289608)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked379 : NoPoint 379 := by
  apply packed (width:=48) pack379 [8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack380 : Packet := ⟨39,2,[(39,2),(1501,77)],[(2,1),(682,35)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked380 : NoPoint 380 := by
  apply packed (width:=48) pack380 [25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack381 : Packet := ⟨1015,52,[(20,1),(39,2),(488,25),(527,27),(1015,52),(39097,2003)],[(2,1),(17782,911)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked381 : NoPoint 381 := by
  apply packed (width:=48) pack381 [17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack382 : Packet := ⟨164998439999,8442054600,[(20,1),(39,2),(215,11),(2619,134),(2834,145),(16789,859),(19623,1004),(36412,1863),(92447,4730),(313753,16053),(406200,20783),(7625353,390147),(8031553,410930),(31720012,1622937),(71471577,3656804),(103191589,5279741),(174663166,8936545),(976507419,49962466),(1151170585,58899011),(14790554439,756750598),(75103942780,3842652001),(89894497219,4599402599),(164998439999,8442054600),(6359835217181,325397477399)],[(2,1),(762,39),(7642,391),(663918,33969),(46970718,2403231),(4080692842,208786409),(40918151562,2093554761),(2894867977202,148114330799)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked382 : NoPoint 382 := by
  apply packed (width:=48) pack382 [24,24,24,24,24,24,24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack383 : Packet := ⟨18768,959,[(20,1),(39,2),(137,7),(2642,135),(8063,412),(10705,547),(18768,959),(723889,36989)],[(2,1),(329761,16850)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked383 : NoPoint 383 := by
  apply packed (width:=48) pack383 [11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range368 (k : ℕ) (lo : 368≤k) (hi : k<384) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked368
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 369) h)
  · exact fun _ => checked370
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 371) h)
  · exact fun _ => checked372
  · exact fun _ => checked373
  · exact fun _ => checked374
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 375) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 376) h)
  · exact fun _ => checked377
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 378) h)
  · exact fun _ => checked379
  · exact fun _ => checked380
  · exact fun _ => checked381
  · exact fun _ => checked382
  · exact fun _ => checked383

private def pack384 : Packet := ⟨4801,245,[(20,1),(39,2),(98,5),(921,47),(1940,99),(2861,146),(4801,245),(185299,9456)],[(2,1),(34,2),(254,13),(862,44),(1058,54),(3586,183),(24926,1272),(84478,4311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked384 : NoPoint 384 := by
  apply packed (width:=48) pack384 [5,5,5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack386 : Packet := ⟨111555,5678,[(20,1),(39,2),(59,3),(275,14),(334,17),(6287,320),(6621,337),(32771,1668),(39392,2005),(72163,3673),(111555,5678),(4311253,219437)],[(2,1),(1968598,100199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked386 : NoPoint 386 := by
  apply packed (width:=48) pack386 [4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack387 : Packet := ⟨3482,177,[(20,1),(59,3),(1141,58),(2341,119),(3482,177),(134657,6845)],[(2,1),(61535,3128)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked387 : NoPoint 387 := by
  apply packed (width:=48) pack387 [33,33] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack388 : Packet := ⟨62809633,3188676,[(20,1),(59,3),(197,10),(847,43),(10361,526),(11208,569),(100025,5078),(111233,5647),(1434821,72842),(5850517,297015),(18986372,963887),(43823261,2224789),(62809633,3188676),(2430589315,123394477)],[(2,1),(196,10),(1162,59),(25804,1310),(467348,23726),(10377446,526835),(61374812,3115834),(1111587022,56432281)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked388 : NoPoint 388 := by
  apply packed (width:=48) pack388 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack391 : Packet := ⟨7338680,371133,[(20,1),(79,4),(178,9),(435,22),(613,31),(1048,53),(2709,137),(52519,2656),(107747,5449),(160266,8105),(268013,13554),(696292,35213),(1660597,83980),(5678083,287153),(7338680,371133),(284547923,14390207)],[(2,1),(117,6),(1562,79),(909077,45974),(12052458,609519),(130435643,6596414)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked391 : NoPoint 391 := by
  apply packed (width:=48) pack391 [39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack392 : Packet := ⟨99,5,[(20,1),(79,4),(99,5),(3841,194)],[(2,1),(1762,89)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked392 : NoPoint 392 := by
  apply packed (width:=48) pack392 [52,52] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack393 : Packet := ⟨46437143,2342444,[(20,1),(99,5),(119,6),(337,17),(1467,74),(1804,91),(3271,165),(5075,256),(8346,421),(105227,5308),(113573,5729),(218800,11037),(332373,16766),(551173,27803),(2537065,127978),(5625303,283759),(8162368,411737),(38274775,1930707),(46437143,2342444),(1802886209,90943579)],[(2,1),(827706206,41752255)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked393 : NoPoint 393 := by
  apply packed (width:=48) pack393 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack395 : Packet := ⟨159,8,[(20,1),(139,7),(159,8),(6181,311)],[(2,1),(77,4),(397,20),(2842,143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked395 : NoPoint 395 := by
  apply packed (width:=48) pack395 [46,46,46,46] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack396 : Packet := ⟨199,10,[(20,1),(179,9),(199,10),(7741,389)],[(2,1),(178,9),(218,11),(3562,179)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked396 : NoPoint 396 := by
  apply packed (width:=48) pack396 [19,19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack397 : Packet := ⟨838721786045180184649,42094239791738433660,[(20,1),(259,13),(797,40),(3447,173),(31820,1597),(35267,1770),(102354,5137),(137621,6907),(377596,18951),(515217,25858),(892813,44809),(2300843,115476),(3193656,160285),(8688155,436046),(11881811,596331),(115624454,5803025),(474379627,23808431),(1538763335,77228318),(18939539647,950548247),(20478302982,1027776565),(797115052963,40006057717),(817593355945,41033834282),(10608235324303,532412069101),(32642299328854,1638270041585),(141177432639719,7085492235441),(1303239193086325,65407700160554),(1444416625726044,72493192395995),(4192072444538413,210394084952544),(5636489070264457,282887277348539),(15465050585067327,776168639649622),(21101539655331784,1059055916998161),(36566590240399111,1835224556647783),(94234720136130006,4729505030293727),(130801310376529117,6564729586941510),(355837340889188240,17858964204176747),(486638651265717357,24423693791118257),(4735585202280644453,237672208324241060),(19428979460388295169,975112527088082497),(63022523583445529960,3163009789588488551),(775699262461734654689,38931230002149945109),(838721786045180184649,42094239791738433660),(32647127132178581671351,1638512342088210424189)],[(2,1),(4762,239),(34609012369761663242,1736976539643042191),(15033969625229797793722,754533306461703317329)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked397 : NoPoint 397 := by
  apply packed (width:=48) pack397 [6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range384 (k : ℕ) (lo : 384≤k) (hi : k<400) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked384
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 385) h)
  · exact fun _ => checked386
  · exact fun _ => checked387
  · exact fun _ => checked388
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 389) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 390) h)
  · exact fun _ => checked391
  · exact fun _ => checked392
  · exact fun _ => checked393
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 394) h)
  · exact fun _ => checked395
  · exact fun _ => checked396
  · exact fun _ => checked397
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 398) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 399) h)

private def pack401 : Packet := ⟨801,40,[(801,40),(32060,1601)],[(2,1),(14438,721)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked401 : NoPoint 401 := by
  apply packed (width:=48) pack401 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack402 : Packet := ⟨401,20,[(401,20),(16060,801)],[(2,1),(7238,361)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked402 : NoPoint 402 := by
  apply packed (width:=48) pack402 [43,43] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack404 : Packet := ⟨201,10,[(201,10),(8060,401)],[(2,1),(200,10),(3638,181)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked404 : NoPoint 404 := by
  apply packed (width:=48) pack404 [48,48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack405 : Packet := ⟨161,8,[(161,8),(6460,321)],[(2,1),(2918,145)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked405 : NoPoint 405 := by
  apply packed (width:=48) pack405 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack406 : Packet := ⟨59468095,2951352,[(121,6),(141,7),(403,20),(1753,87),(12674,629),(14427,716),(70382,3493),(84809,4209),(664045,32956),(2740989,136033),(6146023,305022),(8887012,441055),(59468095,2951352),(2387610812,118495135)],[(2,1),(2438,121),(4902742,243319),(1079312722,53565391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked406 : NoPoint 406 := by
  apply packed (width:=48) pack406 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack407 : Packet := ⟨2663,132,[(101,5),(121,6),(343,17),(464,23),(2663,132),(106984,5303)],[(2,1),(35,2),(14243,706),(48398,2399)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked407 : NoPoint 407 := by
  apply packed (width:=48) pack407 [31,31,31,31] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack409 : Packet := ⟨25052977273092427986049,1238789998647218582160,[(81,4),(182,9),(1355,67),(1537,76),(2892,143),(4429,219),(20608,1019),(45645,2257),(111898,5533),(1500319,74186),(19616045,969951),(40732409,2014088),(101080863,4998127),(445055861,22006596),(546136724,27004723),(991192585,49011319),(1537329309,76016042),(11752497748,581123613),(25042324805,1238263268),(111921796968,5534176685),(4501914203525,222605330668),(18119578611068,895955499357),(40741071425661,2014516329382),(303307078590695,14997569805031),(344048150016356,17012086134413),(647355228607051,32009655939444),(991403378623407,49021742073857),(4612968743100679,228096624234872),(10217340864824765,505214990543601),(25047650472750209,1238526605322074),(335836797010577482,16606060859730563),(4390926011610257475,217117317781819393),(9117688820231092432,450840696423369349),(22626303652072442339,1118798710628558091),(99622903428520861788,4926035538937601713),(122249207080593304127,6044834249566159804),(221872110509114165915,10970869788503761517),(344121317589707470042,17015704038069921321),(2630721333637066456209,130080798054993210764),(5605563984863840382460,277177300148056342849),(25052977273092427986049,1238789998647218582160),(1007724654908560959824420,49828777246036799629249)],[(2,1),(1638,81),(294478,14561),(1031924994,51025407),(185511442074,9172950447),(27347250612054,1352234514063),(4916275821691374,243094194039903),(17227867249430452418,851863210267547009),(3097091858307367230378,153141336342629291889),(456559154900527544131342,22575397275797990821729)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked409 : NoPoint 409 := by
  apply packed (width:=48) pack409 [12,12,12,12,12,12,12,12,12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack412 : Packet := ⟨103537981567,5100950232,[(61,3),(142,7),(203,10),(751,37),(954,47),(4567,225),(14655,722),(33877,1669),(455056,22419),(4584437,225859),(60052737,2958586),(124689911,6143031),(434122470,21387679),(1861179791,91693747),(2295302261,113081426),(8747086574,430938025),(11042388835,544019451),(30831864244,1518976927),(103537981567,5100950232),(4172351126924,205556986207)],[(2,1),(1238,61),(37490,1847),(4163258,205109),(5073370,249947),(563396818,27756569),(17060050678,840488371),(1894515532450,93336081103)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked412 : NoPoint 412 := by
  apply packed (width:=48) pack412 [11,11,11,11,11,11,11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack414 : Packet := ⟨24335,1196,[(41,2),(61,3),(468,23),(997,49),(7447,366),(8444,415),(24335,1196),(981844,48255)],[(2,1),(182,9),(27326,1343),(446474,21943)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked414 : NoPoint 414 := by
  apply packed (width:=48) pack414 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range400 (k : ℕ) (lo : 400≤k) (hi : k<416) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 400) h)
  · exact fun _ => checked401
  · exact fun _ => checked402
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 403) h)
  · exact fun _ => checked404
  · exact fun _ => checked405
  · exact fun _ => checked406
  · exact fun _ => checked407
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 408) h)
  · exact fun _ => checked409
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 410) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 411) h)
  · exact fun _ => checked412
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 413) h)
  · exact fun _ => checked414
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 415) h)

private def pack416 : Packet := ⟨5201,255,[(41,2),(61,3),(102,5),(979,48),(1081,53),(2060,101),(5201,255),(210100,10301)],[(2,1),(938,46),(1142,56),(95678,4691)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked416 : NoPoint 416 := by
  apply packed (width:=48) pack416 [12,12,12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack417 : Packet := ⟨85322647,4178268,[(41,2),(102,5),(143,7),(245,12),(388,19),(2185,107),(9128,447),(11313,554),(144884,7095),(156197,7649),(769672,37691),(4004557,196104),(4774229,233795),(8778786,429899),(13553015,663694),(35884816,1757287),(85322647,4178268),(3448790696,168888007)],[(2,1),(22238,1089),(792298,38799),(1571692462,76966111)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked417 : NoPoint 417 := by
  apply packed (width:=48) pack417 [14,14,14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack418 : Packet := ⟨33857,1656,[(41,2),(184,9),(3721,182),(15068,737),(33857,1656),(1369348,66977)],[(2,1),(306,15),(838,41),(8362,409),(22878,1119),(624494,30545)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked418 : NoPoint 418 := by
  apply packed (width:=48) pack418 [54,54,54,54,54,54] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack421 : Packet := ⟨3879474045914926879468217167061449,189073995951839020880499780706260,[(21,1),(41,2),(554,27),(2811,137),(3365,164),(12906,629),(16271,793),(45448,2215),(61719,3008),(107167,5223),(168886,8231),(444939,21685),(4173337,203396),(4618276,225081),(36501269,1778963),(114122083,5561970),(378867518,18464873),(871857119,42491716),(2122581756,103448305),(7239602387,352836631),(23841388917,1161958198),(174129324806,8486544017),(197970713723,9648502215),(1955865748313,95323063952),(4109702210349,200294630119),(6065567958662,295617694071),(10175270169011,495912324190),(16240838127673,791530018261),(42656946424357,2078972360712),(58897784552030,2870502378973),(219350300080447,10690479497631),(278248084632477,13560981876604),(1610590723242832,78495388880651),(21215927486789293,1034001037325067),(22826518210032125,1112496426205718),(44042445696821418,2146497463530785),(1784524346082888845,86972394967437118),(1828566791779710263,89118892430967903),(3613091137862599108,176091287398405021),(48798751583993498667,2378305628610233176),(247606849057830092443,12067619430449570901),(296405600641823591110,14445925059059804077),(1136823650983300865773,55405394607628983132),(1433229251625124456883,69851319666688787209),(4003282154233549779539,195108033941006557550),(5436511405858674236422,264959353607695344759),(9439793560092224015961,460067387548701902309),(14876304965950898252383,725026741156397247068),(39192403491994020520727,1910120869861496396445),(367607936393897082938926,17916114569909864815073),(406800339885891103459653,19826235439771361211518),(3215210315595134807156497,156699762648309393295699),(10052431286671295524929144,489925523384699541098615),(33372504175609021381943929,1626476332802408016591544),(76797439637889338288817002,3742878188989515574281703),(186967383451387697959577933,9112232710781439165154950),(637699589992052432167550801,31079576321333833069746553),(2100066153427544994462230336,102350961674782938374394609),(15338162663984867393403163153,747536308044814401690508816),(17438228817412412387865393489,849887269719597340064903425),(172282222020696578884191704554,8396521735521190462274639641),(362002672858805570156248802597,17642930740761978264614182707),(534284894879502149040440507151,26039452476283168726888822348),(896287567738307719196689309748,43682383217045146991503005055),(1430572462617809868237129816899,69721835693328315718391827403),(3757432492973927455670948943546,183126054603701778428286659861),(5188004955591737323908078760445,252847890297030094146678487264),(19321447359749139427395185224881,941669725494792060868322121653),(24509452315340876751303263985326,1194517615791822155015000608917),(141868708936453523183911505151511,6914257804453902835943325166238),(1868802668489236678142152830954969,91079869073692559022278227770011),(2010671377425690201326064336106480,97994126878146461858221552936249),(3879474045914926879468217167061449,189073995951839020880499780706260),(157189633214022765380054751018564440,7660953964951707297078212781186649)],[(2,1),(25258,1231),(32024317301288731662645161872418,1560769724999225711871573928639),(71841204203894374031753973343212562,3501326054011248837707217605648929)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked421 : NoPoint 421 := by
  apply packed (width:=48) pack421 [1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack422 : Packet := ⟨7022501,341850,[(21,1),(41,2),(226,11),(493,24),(719,35),(2650,129),(53719,2615),(163807,7974),(217526,10589),(598859,29152),(3211821,156349),(3810680,185501),(7022501,341850),(284710720,13859501)],[(2,1),(842,41),(1742858,84841),(130215698,6338801)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked422 : NoPoint 422 := by
  apply packed (width:=48) pack422 [16,16,16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack423 : Packet := ⟨4607,224,[(21,1),(41,2),(144,7),(617,30),(1995,97),(2612,127),(4607,224),(186892,9087)],[(2,1),(85538,4159)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked423 : NoPoint 423 := by
  apply packed (width:=48) pack423 [12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack427 : Packet := ⟨62,3,[(21,1),(41,2),(62,3),(2521,122)],[(2,1),(1157,56)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked427 : NoPoint 427 := by
  apply packed (width:=48) pack427 [125,125] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack428 : Packet := ⟨1850887,89466,[(21,1),(62,3),(269,13),(331,16),(1924,93),(19571,946),(99779,4823),(119350,5769),(577179,27899),(1273708,61567),(1850887,89466),(75309188,3640207)],[(2,1),(17978,869),(21826,1055),(34589674,1671955)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked428 : NoPoint 428 := by
  apply packed (width:=48) pack428 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack429 : Packet := ⟨1524095,73584,[(21,1),(62,3),(145,7),(1367,66),(1512,73),(19511,942),(21023,1015),(208718,10077),(438459,21169),(1085636,52415),(1524095,73584),(62049436,2995775)],[(2,1),(310,15),(10294,497),(31462,1519),(1043590,50385),(28519346,1376927)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked429 : NoPoint 429 := by
  apply packed (width:=48) pack429 [8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack430 : Packet := ⟨2862251,138030,[(21,1),(62,3),(83,4),(311,15),(394,19),(2675,129),(21794,1051),(133439,6435),(155233,7486),(599138,28893),(754371,36379),(2107880,101651),(2862251,138030),(116597920,5622851)],[(2,1),(518,25),(1176482,56735),(53628398,2586191)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked430 : NoPoint 430 := by
  apply packed (width:=48) pack430 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range416 (k : ℕ) (lo : 416≤k) (hi : k<432) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked416
  · exact fun _ => checked417
  · exact fun _ => checked418
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 419) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 420) h)
  · exact fun _ => checked421
  · exact fun _ => checked422
  · exact fun _ => checked423
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 424) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 425) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 426) h)
  · exact fun _ => checked427
  · exact fun _ => checked428
  · exact fun _ => checked429
  · exact fun _ => checked430
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 431) h)

private def pack432 : Packet := ⟨1351,65,[(21,1),(83,4),(104,5),(187,9),(291,14),(1060,51),(1351,65),(55100,2651)],[(2,1),(25378,1221)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked432 : NoPoint 432 := by
  apply packed (width:=48) pack432 [16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack435 : Packet := ⟨146,7,[(21,1),(125,6),(146,7),(5965,286)],[(2,1),(2753,132)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked435 : NoPoint 435 := by
  apply packed (width:=48) pack435 [19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack436 : Packet := ⟨158070671986249,7570212227550,[(21,1),(167,8),(355,17),(522,25),(877,42),(1399,67),(19064,913),(58591,2806),(136246,6525),(331083,15856),(1791661,85805),(2122744,101661),(3914405,187466),(17780364,851525),(181718045,8702716),(744652544,35662389),(926370589,44365105),(1671023133,80027494),(9281486254,444502575),(20233995641,969032644),(49749477536,2382567863),(169482428249,8116736233),(2253021044773,107900138892),(2422503473022,116016875125),(4675524517795,223917014017),(7098027990817,339933889142),(18871580499429,903784792301),(139199091486820,6666427435249),(158070671986249,7570212227550),(6462025970936780,309474916537249)],[(2,1),(438,21),(16788,804),(643102,30799),(779348,37324),(29854662,1429779),(1143649362,54770871),(43810037548,2098120276),(53091523802,2542622851),(2033789138988,97400834796),(77908825470738,3731156044329),(2984471187239302,142930247531149)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked436 : NoPoint 436 := by
  apply packed (width:=48) pack436 [18,18,18,18,18,18,18,18,18,18,18,18] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack437 : Packet := ⟨4599,220,[(21,1),(209,10),(439,21),(4160,199),(4599,220),(188120,8999)],[(2,1),(86942,4159)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked437 : NoPoint 437 := by
  apply packed (width:=48) pack437 [29,29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack442 : Packet := ⟨883,42,[(883,42),(37107,1765)],[(2,1),(16798,799)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked442 : NoPoint 442 := by
  apply packed (width:=48) pack442 [36,36] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack444 : Packet := ⟨295,14,[(295,14),(12411,589)],[(2,1),(146,7),(442,21),(5626,267)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked444 : NoPoint 444 := by
  apply packed (width:=48) pack444 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack445 : Packet := ⟨43468489,2060604,[(211,10),(232,11),(443,21),(4662,221),(196247,9303),(1967132,93251),(2163379,102554),(4130511,195805),(43468489,2060604),(1829807049,86741173)],[(2,1),(358,17),(97902,4641),(26750198,1268081),(830031802,39347281)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked445 : NoPoint 445 := by
  apply packed (width:=48) pack445 [33,33,33,33,33] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range432 (k : ℕ) (lo : 432≤k) (hi : k<448) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked432
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 433) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 434) h)
  · exact fun _ => checked435
  · exact fun _ => checked436
  · exact fun _ => checked437
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 438) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 439) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 440) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 441) h)
  · exact fun _ => checked442
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 443) h)
  · exact fun _ => checked444
  · exact fun _ => checked445
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 446) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 447) h)

private def pack449 : Packet := ⟨71798771299708449,3388393513402120,[(106,5),(339,16),(445,21),(784,37),(1229,58),(9387,443),(10616,501),(62467,2948),(322951,15241),(385418,18189),(3020877,142564),(3406295,160753),(6427172,303317),(9833467,464070),(35927573,1695527),(189471332,8941705),(7993723517,377247137),(40158088917,1895177390),(128467990268,6062779307),(168626079185,7957956697),(297094069453,14020736004),(465720148638,21978692701),(3557135109919,167871584911),(4022855258557,189850277612),(23671411402704,1117122972971),(122379912272077,5775465142467),(146051323674781,6892588115438),(1144739177995544,54023581950533),(1290790501670325,60916170065971),(2435529679665869,114939752016504),(3726320181336194,175855922082475),(13614490223674451,642507518263929),(71798771299708449,3388393513402120),(3029162884811429309,142955035081152969)],[(2,1),(14010598,661201),(1140224465378,53810519489),(1377791144918134982,65021984272904209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked449 : NoPoint 449 := by
  apply packed (width:=48) pack449 [2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack452 : Packet := ⟨1204353,56648,[(64,3),(85,4),(489,23),(1552,73),(16009,753),(49579,2332),(263904,12413),(313483,14745),(1204353,56648),(50896309,2393961)],[(2,1),(680,32),(6782,319),(39778,1871),(396632,18656),(23196190,1091057)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked452 : NoPoint 452 := by
  apply packed (width:=48) pack452 [4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack454 : Packet := ⟨16916040084175685,793909098494766,[(64,3),(213,10),(277,13),(3814,179),(7905,371),(27529,1292),(62963,2955),(90492,4247),(153455,7202),(704312,33055),(4379327,205532),(5083639,238587),(39964800,1875641),(45048439,2114228),(85013239,3989869),(130061678,6104097),(2686246799,126071809),(2816308477,132175906),(5502555276,258247715),(8318863753,390423621),(63734601547,2991213062),(72053465300,3381636683),(496055393347,23281033160),(2056275038688,96505769323),(2552330432035,119786802483),(4608605470723,216292571806),(11769541373481,552371946095),(39917229591166,1873408410091),(91604000555813,4299188766277),(1230769236816735,57762862371692),(1322373237372548,62062051137969),(5197888948934379,243949015785599),(16916040084175685,793909098494766),(715671572484313149,33588131152565771)],[(2,1),(19070,895),(1192206,55953),(31206146,1464577),(1950925170,91561455),(121966647818,5724178409),(3192492755982,149831109009),(199586147955830,9367042050455),(326602650548272394,15328221887186153)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked454 : NoPoint 454 := by
  apply packed (width:=48) pack454 [16,16,16,16,16,16,16,16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack456 : Packet := ⟨1025,48,[(43,2),(64,3),(299,14),(363,17),(1025,48),(43413,2033)],[(2,1),(19838,929)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked456 : NoPoint 456 := by
  apply packed (width:=48) pack456 [14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack457 : Packet := ⟨6983244756398928218113,326662411570389853632,[(43,2),(64,3),(107,5),(171,8),(962,45),(2095,98),(28197,1319),(30292,1417),(119073,5570),(149365,6987),(716533,33518),(865898,40505),(1582431,74023),(7195622,336597),(8778053,410620),(33529781,1568457),(42307834,1979077),(583531623,27296458),(1209371080,56571993),(6630387023,310156423),(7839758103,366728416),(14470145126,676884839),(22309903229,1043613255),(59089951584,2764111349),(2504087869757,117136289913),(5067265691098,237036691175),(7571353560855,354172981088),(12638619251953,591209672263),(20209972812808,945382653351),(113688483315993,5318122939018),(247586939444794,11581628531387),(3332318696098315,155879293847049),(3579905635543109,167460922378436),(14072035602727642,658262060982357),(17651941238270751,825722983360793),(84679800555810646,3961153994425529),(102331741794081397,4786876977786322),(187011542349892043,8748030972211851),(850377911193649569,39779000866633726),(1037389453543541612,48527031838845577),(3962546271824274405,185360096383170457),(4999935725367816017,233887128222016034),(68961710701605882626,3225892763269378899),(142923357128579581269,6685672654760773832),(783578496344503788971,36654256037073248059),(926501853473083370240,43339928691834021891),(1710080349817587159211,79994184728907269950),(2636582203290670529451,123334113420741291841),(6983244756398928218113,326662411570389853632),(295932861972045655690197,13843155399377115144385)],[(2,1),(56699078,2652271),(27896484266010490,1304942493433327),(135318232574870306673598,6329919933258148510849)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked457 : NoPoint 457 := by
  apply packed (width:=48) pack457 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack463 : Packet := ⟨247512720456368,11502891625161,[(22,1),(43,2),(581,27),(624,29),(3701,172),(15428,717),(19129,889),(34557,1606),(53686,2495),(88243,4101),(230172,10697),(548587,25495),(3521694,163667),(4070281,189162),(15732537,731153),(334453558,15543375),(1019093211,47361278),(1353546769,62904653),(9140373825,424789196),(19634294419,912483045),(48408962663,2249755286),(68043257082,3162238331),(116452219745,5411993617),(184495476827,8574231948),(300947696572,13986225565),(1388286263115,64519134208),(7242379012147,336581896605),(8630665275262,401101030813),(119441027590553,5550895297174),(128071692865815,5951996327987),(247512720456368,11502891625161),(10523605952033271,489073444584749)],[(2,1),(24078,1119),(387529,18010),(59408454,2760945),(956163063,44436666),(146580434758,6812170511),(2359172609913,109640049234),(4830813381536807,224506937206046)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked463 : NoPoint 463 := by
  apply packed (width:=48) pack463 [9,9,9,9,9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range448 (k : ℕ) (lo : 448≤k) (hi : k<464) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 448) h)
  · exact fun _ => checked449
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 450) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 451) h)
  · exact fun _ => checked452
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 453) h)
  · exact fun _ => checked454
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 455) h)
  · exact fun _ => checked456
  · exact fun _ => checked457
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 458) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 459) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 460) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 461) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 462) h)
  · exact fun _ => checked463

private def pack467 : Packet := ⟨1625626,75225,[(22,1),(43,2),(65,3),(108,5),(389,18),(1275,59),(27164,1257),(82767,3830),(275465,12747),(358232,16577),(633697,29324),(991929,45901),(1625626,75225),(69268221,3205351)],[(2,1),(31878823,1475176)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked467 : NoPoint 467 := by
  apply packed (width:=48) pack467 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack470 : Packet := ⟨1691,78,[(22,1),(65,3),(542,25),(1149,53),(1691,78),(72171,3329)],[(2,1),(33278,1535)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked470 : NoPoint 470 := by
  apply packed (width:=48) pack470 [5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack472 : Packet := ⟨306917,14127,[(22,1),(65,3),(87,4),(152,7),(239,11),(1108,51),(5779,266),(24224,1115),(30003,1381),(54227,2496),(84230,3877),(222687,10250),(306917,14127),(13113201,603584)],[(2,1),(238,11),(1890,87),(37998,1749),(301138,13861),(6054110,278663)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked472 : NoPoint 472 := by
  apply packed (width:=48) pack472 [22,22,22,22,22,22] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack477 : Packet := ⟨8777860001,401910600,[(22,1),(131,6),(415,19),(546,25),(2599,119),(26536,1215),(29135,1334),(84806,3883),(198747,9100),(879794,40283),(1958335,89666),(4796464,219615),(6754799,309281),(72344454,3312425),(296132615,13558981),(368477069,16871406),(1401563822,64173199),(7376296179,337737401),(8777860001,401910600),(376046416221,17217982601)],[(2,1),(74410,3407),(27898990,1277407),(174155636198,7974038801)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked477 : NoPoint 477 := by
  apply packed (width:=48) pack477 [10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack479 : Packet := ⟨2989440,136591,[(22,1),(175,8),(197,9),(766,35),(1729,79),(37075,1694),(75879,3467),(264712,12095),(340591,15562),(2648849,121029),(2989440,136591),(128205329,5857851)],[(2,1),(481,22),(3830,175),(185375,8470),(1475318,67409),(59448209,2716258)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked479 : NoPoint 479 := by
  apply packed (width:=48) pack479 [17,17,17,17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range464 (k : ℕ) (lo : 464≤k) (hi : k<480) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 464) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 465) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 466) h)
  · exact fun _ => checked467
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 468) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 469) h)
  · exact fun _ => checked470
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 471) h)
  · exact fun _ => checked472
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 473) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 474) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 475) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 476) h)
  · exact fun _ => checked477
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 478) h)
  · exact fun _ => checked479

private def pack481 : Packet := ⟨1859131879201,84769117080,[(22,1),(307,14),(329,15),(636,29),(965,44),(4496,205),(18949,864),(23445,1069),(42394,1933),(65839,3002),(898301,40959),(964140,43961),(41392181,1887321),(42356321,1931282),(592024354,26993987),(634380675,28925269),(1226405029,55919256),(1860785704,84844525),(8669547845,395297356),(36538977084,1666033949),(45208524929,2061331305),(81747502013,3727365254),(126956026942,5788696559),(1732175852259,78980420521),(1859131879201,84769117080),(79815714778701,3639283337881)],[(2,1),(7698,351),(4952378,225809),(89533342,4082369),(57599644182,2626317711),(37055681557078,1689593645041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked481 : NoPoint 481 := by
  apply packed (width:=48) pack481 [9,9,9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack482 : Packet := ⟨483,22,[(22,1),(461,21),(483,22),(20747,945)],[(2,1),(9638,439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked482 : NoPoint 482 := by
  apply packed (width:=48) pack482 [15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack487 : Packet := ⟨51906073840568,2352088722477,[(309,14),(331,15),(971,44),(4215,191),(5186,235),(9401,426),(33389,1513),(76179,3452),(414284,18773),(490463,22225),(3357062,152123),(3847525,174348),(7204587,326471),(155143852,7030239),(162348439,7356710),(317492291,14386949),(2067302185,93678404),(2384794476,108065353),(13991274565,634005169),(30367343606,1376075691),(105093305383,4762232242),(135460648989,6138307933),(240553954372,10900540175),(1097676466477,49740468633),(2435906887326,110381477441),(3533583353803,160121946074),(51906073840568,2352088722477),(2287400832338795,103652025735062)],[(2,1),(485,22),(7790,353),(314117,14234),(39906521510,1808337103),(1609151718827,72917624674),(25832759943098,1170594091151),(1041655060165163,47201896395614)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked487 : NoPoint 487 := by
  apply packed (width:=48) pack487 [2,2,2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack490 : Packet := ⟨1039681,46968,[(155,7),(332,15),(487,22),(2280,103),(9607,434),(40708,1839),(50315,2273),(141338,6385),(1039681,46968),(45887302,2072977)],[(2,1),(198,9),(3918,177),(64482,2913),(1272042,57465),(20934958,945745)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked490 : NoPoint 490 := by
  apply packed (width:=48) pack490 [19,19,19,19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range480 (k : ℕ) (lo : 480≤k) (hi : k<496) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 480) h)
  · exact fun _ => checked481
  · exact fun _ => checked482
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 483) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 484) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 485) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 486) h)
  · exact fun _ => checked487
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 488) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 489) h)
  · exact fun _ => checked490
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 491) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 492) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 493) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 494) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 495) h)

private def pack497 : Packet := ⟨1201887,53912,[(67,3),(156,7),(379,17),(2051,92),(12685,569),(65476,2937),(143637,6443),(352750,15823),(1201887,53912),(53235778,2387951)],[(2,1),(4258,191),(69578,3121),(24390490,1094063)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked497 : NoPoint 497 := by
  apply packed (width:=48) pack497 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack499 : Packet := ⟨4490,201,[(45,2),(67,3),(1452,65),(1519,68),(4490,201),(199079,8912)],[(2,1),(91319,4088)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked499 : NoPoint 499 := by
  apply packed (width:=48) pack499 [29,29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack500 : Packet := ⟨930249,41602,[(45,2),(67,3),(246,11),(559,25),(805,36),(1364,61),(14445,646),(15809,707),(30254,1353),(76317,3413),(259205,11592),(335522,15005),(930249,41602),(41266478,1845493)],[(2,1),(1252,56),(1498,67),(153998,6887),(184252,8240),(18940502,847045)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked500 : NoPoint 500 := by
  apply packed (width:=48) pack500 [3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack504 : Packet := ⟨449,20,[(45,2),(202,9),(449,20),(19958,889)],[(2,1),(110,5),(1010,45),(9182,409)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked504 : NoPoint 504 := by
  apply packed (width:=48) pack504 [6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack505 : Packet := ⟨809,36,[(45,2),(382,17),(809,36),(35978,1601)],[(2,1),(16562,737)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked505 : NoPoint 505 := by
  apply packed (width:=48) pack505 [5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack507 : Packet := ⟨1351,60,[(23,1),(45,2),(653,29),(698,31),(1351,60),(60142,2671)],[(2,1),(27718,1231)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked507 : NoPoint 507 := by
  apply packed (width:=48) pack507 [13,13] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack508 : Packet := ⟨44757606858751,1985797689600,[(23,1),(45,2),(248,11),(293,13),(4350,193),(22043,978),(26393,1171),(48436,2149),(171701,7618),(735240,32621),(906941,40239),(2549122,113099),(3456063,153338),(6005185,266437),(9461248,419775),(100617665,4464187),(110078913,4883962),(210696578,9348149),(320775491,14232111),(852247560,37812371),(1173023051,52044482),(5544339764,245990299),(17806042343,790015379),(23350382107,1036005678),(41156424450,1826021057),(229132504357,10166110963),(3249011485448,144151574539),(3478143989805,154317685502),(20639731434473,915740002049),(24117875424278,1070057687551),(44757606858751,1985797689600),(1993452577209322,88445156029951)],[(2,1),(1014,45),(14222,631),(83822,3719),(1175514,52155),(97161602,4310849),(116084098,5150399),(9594880986,425704005),(134557952878,5970043769),(793060744078,35186380681),(11121829482486,493451389395),(919270012599298,40786011479551)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked508 : NoPoint 508 := by
  apply packed (width:=48) pack508 [8,8,8,8,8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range496 (k : ℕ) (lo : 496≤k) (hi : k<512) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 496) h)
  · exact fun _ => checked497
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 498) h)
  · exact fun _ => checked499
  · exact fun _ => checked500
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 501) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 502) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 503) h)
  · exact fun _ => checked504
  · exact fun _ => checked505
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 506) h)
  · exact fun _ => checked507
  · exact fun _ => checked508
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 509) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 510) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 511) h)

private def pack512 : Packet := ⟨665857,29427,[(23,1),(45,2),(68,3),(181,8),(1154,51),(12875,569),(78404,3465),(169683,7499),(248087,10964),(417770,18463),(665857,29427),(29715478,1313251)],[(2,1),(11902,526),(14210,628),(13734910,607003)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked512 : NoPoint 512 := by
  apply packed (width:=48) pack512 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack517 : Packet := ⟨590968985399,25990786260,[(23,1),(68,3),(91,4),(432,19),(1387,61),(4593,202),(10573,465),(110323,4852),(120896,5317),(1802867,79290),(7332364,322477),(104455963,4593968),(111788327,4916445),(1222339233,53758418),(2556466793,112433281),(8891739612,391058261),(29231685629,1285608064),(125818482128,5533490517),(155050167757,6819098581),(435918817642,19171687679),(590968985399,25990786260),(26438554175198,1162766283119)],[(2,1),(750,33),(45498,2001),(2759462,121361),(54932282,2415919),(3331652718,146525919),(202065332610,8886823167),(12255298525622,538987412879)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked517 : NoPoint 517 := by
  apply packed (width:=48) pack517 [10,10,10,10,10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack522 : Packet := ⟨19603,858,[(23,1),(137,6),(160,7),(297,13),(1348,59),(1645,72),(2993,131),(16610,727),(19603,858),(879142,38479)],[(2,1),(1622,71),(3130,137),(408670,17887)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked522 : NoPoint 522 := by
  apply packed (width:=48) pack522 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack526 : Packet := ⟨84056091546952933775,3665019757324295532,[(23,1),(344,15),(1055,46),(4564,199),(5619,245),(21421,934),(48461,2113),(69882,3047),(258107,11254),(327989,14301),(2882019,125662),(6092027,265625),(8974046,391287),(15066073,656912),(39106192,1705111),(93278457,4067134),(598776934,26107915),(4284716995,186822539),(9168210924,399752993),(205985357323,8981388385),(421138925570,18362529763),(3153957836313,137519096726),(19344885943448,843477110119),(41843729723209,1824473316964),(103032345389866,4492423744047),(144876075113075,6316897061011),(247908420502941,10809320805058),(640692916118957,27935538671127),(5373451749454597,234293630174074),(6014144665573554,262229168845201),(23415885746175259,1020981136709677),(29430030411748813,1283210305554878),(82275946569672885,3587401747819433),(276257870120767468,12045415549013177),(358533816690440353,15632817296832610),(1710393136882528880,74576684736343617),(5489713227338026993,239362871505863461),(78566378319614906782,3425656885818432071),(84056091546952933775,3665019757324295532),(3777034406385543992882,164686526208087435479)],[(2,1),(7362,321),(5177942,225769),(4236941992329758,184739449892831),(2979976510504944522,129933150428035191),(1759688209258673582282,76726052032304342711)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked526 : NoPoint 526 := by
  apply packed (width:=48) pack526 [6,6,6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack527 : Packet := ⟨528,23,[(23,1),(505,22),(528,23),(23737,1034)],[(2,1),(11065,482)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked527 : NoPoint 527 := by
  apply packed (width:=48) pack527 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range512 (k : ℕ) (lo : 512≤k) (hi : k<528) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked512
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 513) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 514) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 515) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 516) h)
  · exact fun _ => checked517
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 518) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 519) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 520) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 521) h)
  · exact fun _ => checked522
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 523) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 524) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 525) h)
  · exact fun _ => checked526
  · exact fun _ => checked527

private def pack535 : Packet := ⟨1618804,69987,[(162,7),(185,8),(532,23),(2313,100),(2845,123),(10848,469),(13693,592),(65620,2837),(144933,6266),(210553,9103),(1618804,69987),(74675537,3228505)],[(2,1),(323,14),(3747,162),(114702,4959),(1328938,57455),(34205437,1478830)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked535 : NoPoint 535 := by
  apply packed (width:=48) pack535 [17,17,17,17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack537 : Packet := ⟨192349463,8300492,[(116,5),(139,6),(533,23),(1205,52),(1738,75),(2943,127),(4681,202),(12305,531),(16986,733),(250109,10793),(267095,11526),(784299,33845),(1051394,45371),(1835693,79216),(2887087,124587),(7609867,328390),(25716688,1109757),(33326555,1438147),(192349463,8300492),(8881401853,383260779)],[(2,1),(718,31),(71375890,3080097),(4072665278,175748479)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked537 : NoPoint 537 := by
  apply packed (width:=48) pack537 [2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack542 : Packet := ⟨4293183,184408,[(70,3),(93,4),(163,7),(582,25),(745,32),(1327,57),(2072,89),(46911,2015),(48983,2104),(95894,4119),(144877,6223),(530525,22788),(675402,29011),(1205927,51799),(4293183,184408),(198692345,8534567)],[(2,1),(91362770,3924367)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked542 : NoPoint 542 := by
  apply packed (width:=48) pack542 [3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range528 (k : ℕ) (lo : 528≤k) (hi : k<544) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 528) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 529) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 530) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 531) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 532) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 533) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 534) h)
  · exact fun _ => checked535
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 536) h)
  · exact fun _ => checked537
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 538) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 539) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 540) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 541) h)
  · exact fun _ => checked542
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 543) h)

private def pack544 : Packet := ⟨2449,105,[(70,3),(793,34),(2449,105),(113447,4864)],[(2,1),(66,3),(138,6),(746,32),(886,38),(4758,204),(9726,417),(52222,2239)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked544 : NoPoint 544 := by
  apply packed (width:=48) pack544 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack547 : Packet := ⟨160177601264642,6848699678673,[(47,2),(70,3),(117,5),(304,13),(421,18),(1146,49),(1567,67),(12115,518),(183292,7837),(378699,16192),(2455486,104989),(12656129,541137),(293546453,12551140),(1480388394,63296837),(9175876817,392332162),(19832142028,847961161),(306658007237,13111749577),(2166438192687,92630208200),(2473096199924,105741957777),(7112630592535,304114123754),(9585726792459,409856081531),(26284084177453,1123826286816),(35869810969912,1533682368347),(62153895147365,2657508655163),(160177601264642,6848699678673),(7430323553320897,317697693874121)],[(2,1),(20779985,888488),(2092793558,89481391),(3425883521704847,146480201907296)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked547 : NoPoint 547 := by
  apply packed (width:=48) pack547 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack554 : Packet := ⟨60756099699,2581279330,[(24,1),(47,2),(306,13),(1271,54),(1577,67),(2848,121),(12969,551),(80662,3427),(93631,3978),(174293,7405),(8111109,344608),(8285402,352013),(16396511,696621),(106664468,4531739),(443054383,18823577),(549718851,23355316),(992773234,42178893),(4520811787,192070888),(28117643956,1194604221),(32638455743,1386675109),(60756099699,2581279330),(2827419041897,120125524289)],[(2,1),(1106,47),(403310,17135),(41427010,1760065),(15104927446,641746873),(1308516549422,55593541039)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked554 : NoPoint 554 := by
  apply packed (width:=48) pack554 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range544 (k : ℕ) (lo : 544≤k) (hi : k<560) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked544
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 545) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 546) h)
  · exact fun _ => checked547
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 548) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 549) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 550) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 551) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 552) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 553) h)
  · exact fun _ => checked554
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 555) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 556) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 557) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 558) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 559) h)

private def pack562 : Packet := ⟨220938497,9319728,[(24,1),(71,3),(166,7),(403,17),(1778,75),(2181,92),(12683,535),(14864,627),(339691,14329),(354555,14956),(2112466,89109),(2467021,104065),(11980550,505369),(26428121,1114803),(64836792,2734975),(156101705,6584753),(220938497,9319728),(10319272567,435292241)],[(2,1),(78682,3319),(783430,33047),(4795810142,202299041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked562 : NoPoint 562 := by
  apply packed (width:=48) pack562 [13,13,13,13] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack571 : Packet := ⟨181124355061630786130,7579818350628982587,[(24,1),(215,9),(239,10),(454,19),(1147,48),(1601,67),(2748,115),(4349,182),(67983,2845),(208298,8717),(484579,20279),(692877,28996),(4641841,194255),(33185764,1388781),(37827605,1583036),(184496184,7720925),(406819973,17024886),(1404956103,58795583),(6026644385,252207218),(13458244873,563210019),(315566276464,13206037655),(644590797801,26975285329),(2893929467668,121107178971),(9326379200805,390296822242),(21546687869278,901700823455),(95513130677917,3997100116062),(117059818547195,4898800939517),(914931860508282,38288706692681),(5606650981596887,234631041095603),(6521582842105169,272919747788284),(18649816665807225,780470536672171),(62471032839526844,2614331357804797),(955715309258709885,39995440903744126),(1018186342098236729,42609772261548923),(1973901651356946614,82605213165293049),(2992087993455183343,125214985426841972),(7958077638267313300,333035184018976993),(10950165631722496643,458250169445818965),(18908243269989809943,791285353464795958),(162216111791640976187,6788532997164186629),(181124355061630786130,7579818350628982587),(8493936444626657138167,355460177126097385631)],[(2,1),(573,24),(6235893,260964),(326522922,13664559),(14456381003,604980716),(3551978510342,148645674319),(157259264818083,6581095407456),(8234386744574538,344598360234129),(89575226705136919758,3748606568731844769),(3965827568085887484917,165964718360372820956)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked571 : NoPoint 571 := by
  apply packed (width:=48) pack571 [3,3,3,3,3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range560 (k : ℕ) (lo : 560≤k) (hi : k<576) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 560) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 561) h)
  · exact fun _ => checked562
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 563) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 564) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 565) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 566) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 567) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 568) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 569) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 570) h)
  · exact fun _ => checked571
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 572) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 573) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 574) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 575) h)

private def pack577 : Packet := ⟨1153,48,[(1153,48),(55368,2305)],[(2,1),(25390,1057)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked577 : NoPoint 577 := by
  apply packed (width:=48) pack577 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack582 : Packet := ⟨193,8,[(193,8),(9288,385)],[(2,1),(4270,177)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked582 : NoPoint 582 := by
  apply packed (width:=48) pack582 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack589 : Packet := ⟨41423166067036218751,1706811823063746000,[(73,3),(97,4),(267,11),(631,26),(9732,401),(10363,427),(40821,1682),(377752,15565),(796325,32812),(3563052,146813),(4359377,179625),(51516199,2122688),(158907974,6547689),(1004964043,41408822),(1163872017,47956511),(2168836060,89365333),(3332708077,137321844),(5501544137,226687177),(19837340488,817383375),(45176225113,1861453927),(155366015827,6401745156),(200542240940,8263199083),(355908256767,14664944239),(556450497707,22928143322),(912358754474,37593087561),(6030603024551,248486668688),(19004167828127,783053093625),(215076449133948,8862070698563),(234080616962075,9645123792188),(1151398916982248,47442565867315),(2536878450926571,104530255526818),(23983304975321387,988214865608677),(74486793376890732,3069174852352849),(98470098352212119,4057389717961526),(1551538268660072517,63930020621775739),(3201546635672357153,131917430961513004),(7954631540004786823,327764882544801747),(11156178175677143976,459682313506314751),(41423166067036218751,1706811823063746000),(1999468149393415644024,82386649820566122751)],[(2,1),(2354,97),(32982,1359),(5911206,243567),(3860948198,159087599),(17509596454,721470353),(691979173046,28512505103),(3138160745302,129305660849),(2049713049174294,84456954848817),(367360209982600518,15136813750710609),(5146965297741278146,212077010455134847),(922465831650473956498,38009542420908726751)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked589 : NoPoint 589 := by
  apply packed (width:=48) pack589 [6,6,6,6,6,6,6,6,6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range576 (k : ℕ) (lo : 576≤k) (hi : k<592) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 576) h)
  · exact fun _ => checked577
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 578) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 579) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 580) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 581) h)
  · exact fun _ => checked582
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 583) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 584) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 585) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 586) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 587) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 588) h)
  · exact fun _ => checked589
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 590) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 591) h)

private def pack592 : Packet := ⟨73,3,[(73,3),(3528,145)],[(2,1),(1630,67)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked592 : NoPoint 592 := by
  apply packed (width:=48) pack592 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack598 : Packet := ⟨1574351,64380,[(49,2),(220,9),(269,11),(4255,174),(8779,359),(135940,5559),(144719,5918),(714816,29231),(1574351,64380),(76283664,3119471)],[(2,1),(366,15),(1198,49),(11958,489),(39102,1599),(390262,15959),(1276134,52185),(35350538,1445591)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked598 : NoPoint 598 := by
  apply packed (width:=48) pack598 [8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack607 : Packet := ⟨164076033968,6659640783,[(25,1),(49,2),(74,3),(271,11),(1971,80),(2242,91),(35601,1445),(37843,1536),(73444,2981),(331619,13460),(405063,16441),(9648068,391603),(10053131,408044),(49860592,2023779),(59913723,2431823),(109774315,4455602),(1706528448,69265853),(1816302763,73721455),(14420647789,585316038),(45078246130,1829669569),(59498893919,2414985607),(104577140049,4244655176),(164076033968,6659640783),(7980226770513,323907412760)],[(2,1),(1823,74),(554193,22494),(89262990,3623073),(27134767130,1101366223),(3714249887345,150756752402)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked607 : NoPoint 607 := by
  apply packed (width:=48) pack607 [10,10,10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range592 (k : ℕ) (lo : 592≤k) (hi : k<608) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked592
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 593) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 594) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 595) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 596) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 597) h)
  · exact fun _ => checked598
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 599) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 600) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 601) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 602) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 603) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 604) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 605) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 606) h)
  · exact fun _ => checked607

private def pack617 : Packet := ⟨3363593612801313,135413180018248,[(25,1),(149,6),(621,25),(1391,56),(2012,81),(13463,542),(28938,1165),(71339,2872),(456972,18397),(528311,21269),(1513594,60935),(6582687,265009),(34427029,1385980),(41009716,1650989),(2002893397,80633452),(2043903113,82284441),(12222408962,492055657),(50933538961,2050507069),(114089486884,4593069795),(165023025845,6643576864),(1104227641954,44454530979),(2373478309753,95552638822),(5851184261460,235559808623),(37480583878513,1508911490560),(43331768139973,1744471299183),(124144120158459,4997854088926),(539908248773809,21735887654887),(2823685364027504,113677292363361),(3363593612801313,135413180018248),(164276178778490528,6613509933239265)],[(2,1),(76822744845656390,3092767252764817)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked617 : NoPoint 617 := by
  apply packed (width:=48) pack617 [1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range608 (k : ℕ) (lo : 608≤k) (hi : k<624) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 608) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 609) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 610) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 611) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 612) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 613) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 614) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 615) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 616) h)
  · exact fun _ => checked617
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 618) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 619) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 620) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 621) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 622) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 623) h)

private theorem range624 (k : ℕ) (lo : 624≤k) (hi : k<640) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 624) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 625) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 626) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 627) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 628) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 629) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 630) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 631) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 632) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 633) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 634) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 635) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 636) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 637) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 638) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 639) h)

private def pack643 : Packet := ⟨1988960193026,78436933185,[(51,2),(76,3),(279,11),(355,14),(5959,235),(48027,1894),(102013,4023),(150040,5917),(252053,9940),(1410305,55617),(35509678,1400365),(178958695,7057442),(214468373,8457807),(393427068,15515249),(1001322509,39488305),(8404007140,331421689),(135465436749,5342235329),(143869443889,5673657018),(567073768416,22363206383),(710943212305,28036863401),(1988960193026,78436933185),(100158952863605,3949883522651)],[(2,1),(1927,76),(1962438,77391),(323818017,12770136),(329758923478,13004422481),(46457027651903,1832086326656)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked643 : NoPoint 643 := by
  apply packed (width:=48) pack643 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack652 : Packet := ⟨8212499464321351,321626301297510,[(26,1),(51,2),(332,13),(383,15),(1481,58),(1864,73),(7073,277),(16010,627),(87123,3412),(103133,4039),(1737251,68036),(8789388,344219),(10526639,412255),(19316027,756474),(29842666,1168729),(49158693,1925203),(128160052,5019135),(1587079317,62154823),(3302318686,129328781),(4889398003,191483604),(8191716689,320812385),(13081114692,512295989),(21272831381,833108374),(119445271597,4677837859),(1932397176933,75678514118),(2051842448530,80356351977),(12191609419583,477460274003),(26435061287696,1035276899983),(91496793282671,3583290973952),(117931854570367,4618567873935),(445292356993772,17438994595757),(563224211564139,22057562469692),(3824637626378606,149784369413909),(4387861837942745,171841931883601),(8212499464321351,321626301297510),(415012835054010295,16253156996759101)],[(2,1),(1302,51),(144090,5643),(15944658,624441),(1508077958,59060891),(1764398062,69099161),(166880332362,6535538211),(18466582036770,723207167793),(2043468198403518,80028391030881),(193275349517333818,7569246861726331)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked652 : NoPoint 652 := by
  apply packed (width:=48) pack652 [7,7,7,7,7,7,7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range640 (k : ℕ) (lo : 640≤k) (hi : k<656) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 640) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 641) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 642) h)
  · exact fun _ => checked643
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 644) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 645) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 646) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 647) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 648) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 649) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 650) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 651) h)
  · exact fun _ => checked652
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 653) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 654) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 655) h)

private def pack661 : Packet := ⟨16421658242965910275055840472270471049,638728478116949861246791167518480580,[(26,1),(77,3),(180,7),(797,31),(3368,131),(54685,2127),(58053,2258),(577162,22449),(1212377,47156),(1789539,69605),(22686845,882416),(115223764,4481685),(137910609,5364101),(253134373,9845786),(391044982,15209887),(1035224337,40265560),(1426269319,55475447),(5314032294,206691901),(6740301613,262167348),(12054333907,468859249),(42903303334,1668745095),(54957637241,2137604344),(152818577816,5943953783),(207776215057,8081558127),(360594792873,14025511910),(568371007930,22107070037),(3202449832523,124560862095),(38997768998206,1516837415177),(42200218830729,1641398277272),(123398206659664,4799633969721),(1152784078767705,44838104004761),(1276182285427369,49637737974482),(21571700645605609,839041911596473),(87562984867849805,3405805384360374),(371823640117004829,14462263449037969),(831210265101859463,32330332282436312),(2034244170320723755,79122928013910593),(2865454435422583218,111453260296346905),(145306965941449884655,5651785942831255843),(148172420376872467873,5763239203127602748),(441651806695194820401,17178264349086461339),(1031476033767262108675,40119767901300525426),(4567555941764243255101,177657335954288563043),(19301699800824235129079,750749111718454777598),(313394752754952005320365,12189643123449565004611),(332696452555776240449444,12940392235168019782209),(3307662825756938169365361,128653173239961743044492),(6948022104069652579180166,270246738715091505871193),(10255684929826590748545527,398899911955053248915685),(130016241261988741561726490,5057045682175730492859413),(660336891239770298557177977,25684128322833705713212750),(790353132501759040118904467,30741174005009436206072163),(1450690023741529338676082444,56425302327843141919284913),(2241043156243288378794986911,87166476332852578125357076),(5932776336228106096266056266,230758254993548298169999065),(8173819492471394475061043177,317924731326400876295356141),(30454234813642289521449185797,1184532448972750927056067488),(38628054306113683996510228974,1502457180299151803351423629),(69082289119755973517959414771,2686989629271902730407491117),(245874921665381604550388473287,9563426068114859994573896980),(314957210785137578068347888058,12250415697386762724981388097),(875789343235656760687084249403,34064257462888385444536673174),(1190746554020794338755432137461,46314673160275148169518061271),(2066535897256451099442516386864,80378930623163533614054734445),(3257282451277245438197948524325,126693603783438681783572795716),(18352948153642678290432259008489,713846949540356942531918713025),(223492660294989384923385056626193,8692856998267721992166597352016),(241845608448632063213817315634682,9406703947808078934698516065041),(707183877192253511351019687895557,27506264893883879861563629482098),(6606500503178913665372994506694695,256963087992762997688771181403923),(7313684380371167176724014194590252,284469352886646877550334810886021),(123625450589117588492957221620138727,4808472734179113038494128155580259),(501815486736841521148552900675145160,19518360289603099031526847433207057),(2130887397536483673087168824320719367,82881913892591509164601517888408487),(4763590281809808867322890549316583894,185282188074786117360729883210024031),(11658067961156101407732949922953887155,453446290042163743886061284308456549),(16421658242965910275055840472270471049,638728478116949861246791167518480580),(832740980109451615160524973536477439605,32389870195889656806225619660232485549)],[(2,1),(209550222,8150559),(3169355604153058,123273645797569),(1702085662380529672505378,66203459399277008466241),(25743302399432825927515240306542,1001298414570122691543600977631),(389356207549372037734017280785174721282,15144201286732010552562258137233509889)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked661 : NoPoint 661 := by
  apply packed (width:=48) pack661 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack670 : Packet := ⟨5791211,223734,[(26,1),(207,8),(233,9),(440,17),(673,26),(3805,147),(38723,1496),(197420,7627),(236143,9123),(433563,16750),(669706,25873),(5121505,197861),(5791211,223734),(294682055,11384561)],[(2,1),(802,31),(5358,207),(359922,13905),(2403958,92873),(138319358,5343743)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked670 : NoPoint 670 := by
  apply packed (width:=48) pack670 [3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range656 (k : ℕ) (lo : 656≤k) (hi : k<672) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 656) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 657) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 658) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 659) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 660) h)
  · exact fun _ => checked661
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 662) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 663) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 664) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 665) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 666) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 667) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 668) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 669) h)
  · exact fun _ => checked670
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 671) h)

private def pack679 : Packet := ⟨17792625320,682818291,[(443,17),(912,35),(1355,52),(7687,295),(62851,2412),(70538,2707),(133389,5119),(3405263,130682),(3538652,135801),(6943915,266483),(59089972,2267665),(302393775,11604808),(361483747,13872473),(1025361269,39349754),(17792625320,682818291),(926241877909,35545900886)],[(2,1),(390,15),(677,26),(10866,417),(352690,13535),(611781,23478),(9815622,376689),(17026315,653410),(552641493,21208434),(8866767674,340275313),(15380419035,590246310),(428048368949,16426988738)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked679 : NoPoint 679 := by
  apply packed (width:=48) pack679 [5,5,5,5,5,5,5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range672 (k : ℕ) (lo : 672≤k) (hi : k<688) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 672) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 673) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 674) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 675) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 676) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 677) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 678) h)
  · exact fun _ => checked679
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 680) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 681) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 682) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 683) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 684) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 685) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 686) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 687) h)

private def pack697 : Packet := ⟨34849,1320,[(53,2),(132,5),(6917,262),(13966,529),(34849,1320),(1826114,69169)],[(2,1),(818,31),(14758,559),(850342,32209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked697 : NoPoint 697 := by
  apply packed (width:=48) pack697 [9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range688 (k : ℕ) (lo : 688≤k) (hi : k<704) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 688) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 689) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 690) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 691) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 692) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 693) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 694) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 695) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 696) h)
  · exact fun _ => checked697
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 698) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 699) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 700) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 701) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 702) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 703) h)

private theorem range704 (k : ℕ) (lo : 704≤k) (hi : k<720) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 704) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 705) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 706) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 707) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 708) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 709) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 710) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 711) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 712) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 713) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 714) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 715) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 716) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 717) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 718) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 719) h)

private def pack724 : Packet := ⟨2469645423824185801,91783649341730970,[(27,1),(269,10),(296,11),(1157,43),(1453,54),(2610,97),(6673,248),(9283,345),(43805,1628),(228308,8485),(272113,10113),(1044647,38824),(3406054,126585),(11262809,418579),(194873807,7242428),(206136616,7661007),(401010423,14903435),(607147039,22564442),(1615304501,60032319),(2222451540,82596761),(28284722981,1051193451),(30507174521,1133790212),(89299072023,3318773875),(119806246544,4452564087),(209105318567,7771337962),(328911565111,12223902049),(5800601925454,215577672795),(17730717341473,658956920434),(58992753949873,2192448434097),(194708979191092,7236302222725),(253701733140965,9428750656822),(1463217644895917,54380055506835),(6106572312724633,226948972684162),(7569789957620550,281329028190997),(21246152227965733,789607029066156),(28815942185586283,1070936057257153),(50062094413552016,1860543086323309),(179002225426242331,6652565316227080),(229064319839794347,8513108402550389),(2240581103984391454,83270540939180581),(2469645423824185801,91783649341730970),(130662143142842053106,4856020306709191021)],[(2,1),(726,27),(7238,269),(42352,1574),(422094,15687),(21208858,788221),(24614912,914806),(1236819696,45966042),(12326551778,458112689),(72126606742,2680564229),(718837479264,26715384522),(36119257813168,1342361644966),(41919859738622,1557939317761),(2106337336419066,78281410609107),(20992450494824768,780178278409334),(122833558699965682,4565073257219609),(1224199635798110034,45497021156332407),(61512071275764850678,2286078125140723861)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked724 : NoPoint 724 := by
  apply packed (width:=48) pack724 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range720 (k : ℕ) (lo : 720≤k) (hi : k<736) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 720) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 721) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 722) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 723) h)
  · exact fun _ => checked724
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 725) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 726) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 727) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 728) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 729) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 730) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 731) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 732) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 733) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 734) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 735) h)

private def pack742 : Packet := ⟨263091151,9658380,[(109,4),(572,21),(681,25),(3296,121),(27049,993),(30345,1114),(209119,7677),(239464,8791),(2124831,78005),(8738788,320811),(10863619,398816),(63056883,2314891),(263091151,9658380),(14269979037,523867411)],[(2,1),(1062,39),(77170,2833),(1258010,46183),(91398078,3355329),(6640335658,243774391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked742 : NoPoint 742 := by
  apply packed (width:=48) pack742 [5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range736 (k : ℕ) (lo : 736≤k) (hi : k<752) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 736) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 737) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 738) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 739) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 740) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 741) h)
  · exact fun _ => checked742
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 743) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 744) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 745) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 746) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 747) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 748) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 749) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 750) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 751) h)

private theorem range752 (k : ℕ) (lo : 752≤k) (hi : k<768) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 752) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 753) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 754) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 755) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 756) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 757) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 758) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 759) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 760) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 761) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 762) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 763) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 764) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 765) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 766) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 767) h)

private theorem range768 (k : ℕ) (lo : 768≤k) (hi : k<784) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 768) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 769) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 770) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 771) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 772) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 773) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 774) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 775) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 776) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 777) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 778) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 779) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 780) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 781) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 782) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 783) h)

private def pack787 : Packet := ⟨34625394242,1234262007,[(505,18),(533,19),(1571,56),(8388,299),(9959,355),(88060,3139),(98019,3494),(186079,6633),(5122152,182585),(5308231,189218),(10430383,371803),(88751295,3163642),(99181678,3535445),(584659685,20840867),(1268501048,45217179),(1853160733,66058046),(34625394242,1234262007),(1940875238285,69184730438)],[(2,1),(785,28),(15738,561),(822417,29316),(16482930,587553),(861343953,30703596),(17263106282,615363281),(902113411025,32156870228)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked787 : NoPoint 787 := by
  apply packed (width:=48) pack787 [4,4,4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range784 (k : ℕ) (lo : 784≤k) (hi : k<800) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 784) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 785) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 786) h)
  · exact fun _ => checked787
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 788) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 789) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 790) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 791) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 792) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 793) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 794) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 795) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 796) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 797) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 798) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 799) h)

private theorem range800 (k : ℕ) (lo : 800≤k) (hi : k<816) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 800) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 801) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 802) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 803) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 804) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 805) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 806) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 807) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 808) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 809) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 810) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 811) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 812) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 813) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 814) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 815) h)

private theorem range816 (k : ℕ) (lo : 816≤k) (hi : k<832) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 816) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 817) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 818) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 819) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 820) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 821) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 822) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 823) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 824) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 825) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 826) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 827) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 828) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 829) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 830) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 831) h)

private theorem range832 (k : ℕ) (lo : 832≤k) (hi : k<848) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 832) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 833) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 834) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 835) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 836) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 837) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 838) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 839) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 840) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 841) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 842) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 843) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 844) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 845) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 846) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 847) h)

private theorem range848 (k : ℕ) (lo : 848≤k) (hi : k<864) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 848) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 849) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 850) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 851) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 852) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 853) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 854) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 855) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 856) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 857) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 858) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 859) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 860) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 861) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 862) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 863) h)

private theorem range864 (k : ℕ) (lo : 864≤k) (hi : k<880) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 864) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 865) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 866) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 867) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 868) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 869) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 870) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 871) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 872) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 873) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 874) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 875) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 876) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 877) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 878) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 879) h)

private theorem range880 (k : ℕ) (lo : 880≤k) (hi : k<896) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 880) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 881) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 882) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 883) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 884) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 885) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 886) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 887) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 888) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 889) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 890) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 891) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 892) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 893) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 894) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 895) h)

private def pack904 : Packet := ⟨451,15,[(451,15),(27090,901)],[(2,1),(450,15),(12658,421)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked904 : NoPoint 904 := by
  apply packed (width:=48) pack904 [6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range896 (k : ℕ) (lo : 896≤k) (hi : k<912) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 896) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 897) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 898) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 899) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 900) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 901) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 902) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 903) h)
  · exact fun _ => checked904
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 905) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 906) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 907) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 908) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 909) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 910) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 911) h)

private theorem range912 (k : ℕ) (lo : 912≤k) (hi : k<928) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 912) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 913) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 914) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 915) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 916) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 917) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 918) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 919) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 920) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 921) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 922) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 923) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 924) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 925) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 926) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 927) h)

private theorem range928 (k : ℕ) (lo : 928≤k) (hi : k<944) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 928) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 929) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 930) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 931) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 932) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 933) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 934) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 935) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 936) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 937) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 938) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 939) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 940) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 941) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 942) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 943) h)

private theorem range944 (k : ℕ) (lo : 944≤k) (hi : k<960) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 944) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 945) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 946) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 947) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 948) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 949) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 950) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 951) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 952) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 953) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 954) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 955) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 956) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 957) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 958) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 959) h)

private def pack967 : Packet := ⟨4649532557817485528,149518887194649693,[(311,10),(653,21),(964,31),(6437,207),(26712,859),(86573,2784),(199858,6427),(486289,15638),(686147,22065),(1172436,37703),(10065635,323689),(31369341,1008770),(72804317,2341229),(104173658,3349999),(2156277477,69341209),(66948775445,2152927478),(1341131786377,43127890769),(1408080561822,45280818247),(4157292910021,133689527263),(13879959291885,446349400036),(115196967245101,3704484727551),(129076926536986,4150834127587),(244273893782087,7855318855138),(617624714101160,19861471837863),(1479523321984407,47578262530864),(5056194680054381,162596259430455),(21704302042201931,697963300252684),(135282006933265967,4350376060946559),(156986308975467898,5048339361199243),(449254624884201763,14447054783345045),(4649532557817485528,149518887194649693),(288720273209568304499,9284618060851626011)],[(2,1),(10635,342),(6834758,219791),(327553649533397,10533415255354),(210507302419980522,6769458480565521),(135285698801591282075,4350494783428186142)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked967 : NoPoint 967 := by
  apply packed (width:=48) pack967 [1,1,1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private theorem range960 (k : ℕ) (lo : 960≤k) (hi : k<976) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 960) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 961) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 962) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 963) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 964) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 965) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 966) h)
  · exact fun _ => checked967
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 968) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 969) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 970) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 971) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 972) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 973) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 974) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 975) h)

private theorem range976 (k : ℕ) (lo : 976≤k) (hi : k<992) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 976) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 977) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 978) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 979) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 980) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 981) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 982) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 983) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 984) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 985) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 986) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 987) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 988) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 989) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 990) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 991) h)

private theorem range992 (k : ℕ) (lo : 992≤k) (hi : k<1008) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 992) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 993) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 994) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 995) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 996) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 997) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 998) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 999) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1000) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1001) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1002) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1003) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1004) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1005) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1006) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1007) h)

private theorem range1008 (k : ℕ) (lo : 1008≤k) (hi : k<1024) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1008) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1009) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1010) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1011) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1012) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1013) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1014) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1015) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1016) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1017) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1018) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1019) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1020) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1021) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1022) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 1023) h)

theorem complete (k : ℕ) (lo : 256≤k) (hi : k<1024) : 0<OrdowskiHigh.height k → NoPoint k := by
  by_cases lt640 : k<640
  · by_cases lt448 : k<448
    · by_cases lt352 : k<352
      · by_cases lt304 : k<304
        · by_cases lt272 : k<272
          · exact range256 k (by omega) (by omega)
          · by_cases lt288 : k<288
            · exact range272 k (by omega) (by omega)
            · exact range288 k (by omega) (by omega)
        · by_cases lt320 : k<320
          · exact range304 k (by omega) (by omega)
          · by_cases lt336 : k<336
            · exact range320 k (by omega) (by omega)
            · exact range336 k (by omega) (by omega)
      · by_cases lt400 : k<400
        · by_cases lt368 : k<368
          · exact range352 k (by omega) (by omega)
          · by_cases lt384 : k<384
            · exact range368 k (by omega) (by omega)
            · exact range384 k (by omega) (by omega)
        · by_cases lt416 : k<416
          · exact range400 k (by omega) (by omega)
          · by_cases lt432 : k<432
            · exact range416 k (by omega) (by omega)
            · exact range432 k (by omega) (by omega)
    · by_cases lt544 : k<544
      · by_cases lt496 : k<496
        · by_cases lt464 : k<464
          · exact range448 k (by omega) (by omega)
          · by_cases lt480 : k<480
            · exact range464 k (by omega) (by omega)
            · exact range480 k (by omega) (by omega)
        · by_cases lt512 : k<512
          · exact range496 k (by omega) (by omega)
          · by_cases lt528 : k<528
            · exact range512 k (by omega) (by omega)
            · exact range528 k (by omega) (by omega)
      · by_cases lt592 : k<592
        · by_cases lt560 : k<560
          · exact range544 k (by omega) (by omega)
          · by_cases lt576 : k<576
            · exact range560 k (by omega) (by omega)
            · exact range576 k (by omega) (by omega)
        · by_cases lt608 : k<608
          · exact range592 k (by omega) (by omega)
          · by_cases lt624 : k<624
            · exact range608 k (by omega) (by omega)
            · exact range624 k (by omega) (by omega)
  · by_cases lt832 : k<832
    · by_cases lt736 : k<736
      · by_cases lt688 : k<688
        · by_cases lt656 : k<656
          · exact range640 k (by omega) (by omega)
          · by_cases lt672 : k<672
            · exact range656 k (by omega) (by omega)
            · exact range672 k (by omega) (by omega)
        · by_cases lt704 : k<704
          · exact range688 k (by omega) (by omega)
          · by_cases lt720 : k<720
            · exact range704 k (by omega) (by omega)
            · exact range720 k (by omega) (by omega)
      · by_cases lt784 : k<784
        · by_cases lt752 : k<752
          · exact range736 k (by omega) (by omega)
          · by_cases lt768 : k<768
            · exact range752 k (by omega) (by omega)
            · exact range768 k (by omega) (by omega)
        · by_cases lt800 : k<800
          · exact range784 k (by omega) (by omega)
          · by_cases lt816 : k<816
            · exact range800 k (by omega) (by omega)
            · exact range816 k (by omega) (by omega)
    · by_cases lt928 : k<928
      · by_cases lt880 : k<880
        · by_cases lt848 : k<848
          · exact range832 k (by omega) (by omega)
          · by_cases lt864 : k<864
            · exact range848 k (by omega) (by omega)
            · exact range864 k (by omega) (by omega)
        · by_cases lt896 : k<896
          · exact range880 k (by omega) (by omega)
          · by_cases lt912 : k<912
            · exact range896 k (by omega) (by omega)
            · exact range912 k (by omega) (by omega)
      · by_cases lt976 : k<976
        · by_cases lt944 : k<944
          · exact range928 k (by omega) (by omega)
          · by_cases lt960 : k<960
            · exact range944 k (by omega) (by omega)
            · exact range960 k (by omega) (by omega)
        · by_cases lt992 : k<992
          · exact range976 k (by omega) (by omega)
          · by_cases lt1008 : k<1008
            · exact range992 k (by omega) (by omega)
            · exact range1008 k (by omega) (by omega)

end OrdowskiHighOrbit

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := OrdowskiHigh.finish OrdowskiHighOrbit.complete
