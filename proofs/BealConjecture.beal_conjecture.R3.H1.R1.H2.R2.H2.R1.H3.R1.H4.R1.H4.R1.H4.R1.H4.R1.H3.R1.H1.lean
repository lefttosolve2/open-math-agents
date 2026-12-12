import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

namespace BealLayers.SepticDescent

/-- Integral normal basis formed by the three conjugates of ζ₇+ζ₇⁻¹. -/
structure O where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def mulCoord {R : Type*} [CommRing R] (a b c A B C : R) :=
  -2*a*A-2*b*B-c*C+a*B+b*A+b*C+c*B

def normForm {R : Type*} [CommRing R] (a b c : R) : R :=
  a^3+b^3+c^3+3*(a^2*b+b^2*c+c^2*a)-4*(a^2*c+b^2*a+c^2*b)-a*b*c

namespace O
theorem ext {x y:O} (a:x.a=y.a) (b:x.b=y.b) (c:x.c=y.c) : x=y := by
  cases x; cases y; congr

instance : Zero O := ⟨⟨0,0,0⟩⟩
instance : One O := ⟨⟨-1,-1,-1⟩⟩
instance : Add O := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg O := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Mul O := ⟨fun x y =>
  ⟨mulCoord x.a x.b x.c y.a y.b y.c,mulCoord x.b x.c x.a y.b y.c y.a,
   mulCoord x.c x.a x.b y.c y.a y.b⟩⟩

@[simp] theorem a_zero : (0:O).a=0 := rfl
@[simp] theorem b_zero : (0:O).b=0 := rfl
@[simp] theorem c_zero : (0:O).c=0 := rfl
@[simp] theorem a_one : (1:O).a= -1 := rfl
@[simp] theorem b_one : (1:O).b= -1 := rfl
@[simp] theorem c_one : (1:O).c= -1 := rfl
@[simp] theorem a_add (x y : O) : (x+y).a=x.a+y.a := rfl
@[simp] theorem b_add (x y : O) : (x+y).b=x.b+y.b := rfl
@[simp] theorem c_add (x y : O) : (x+y).c=x.c+y.c := rfl
@[simp] theorem a_neg (x : O) : (-x).a= -x.a := rfl
@[simp] theorem b_neg (x : O) : (-x).b= -x.b := rfl
@[simp] theorem c_neg (x : O) : (-x).c= -x.c := rfl
@[simp] theorem a_mul (x y : O) : (x*y).a=mulCoord x.a x.b x.c y.a y.b y.c := rfl
@[simp] theorem b_mul (x y : O) : (x*y).b=mulCoord x.b x.c x.a y.b y.c y.a := rfl
@[simp] theorem c_mul (x y : O) : (x*y).c=mulCoord x.c x.a x.b y.c y.a y.b := rfl

instance addG : AddCommGroup O := by
  refine { sub := fun x y => x + -y
           nsmul := @nsmulRec O ⟨0⟩ ⟨(·+·)⟩
           zsmul := @zsmulRec O ⟨0⟩ ⟨(·+·)⟩ ⟨Neg.neg⟩ (@nsmulRec O ⟨0⟩ ⟨(·+·)⟩)
           add_assoc := ?_, zero_add := ?_, add_zero := ?_, neg_add_cancel := ?_, add_comm := ?_ }
  all_goals intros; apply O.ext <;> simp [add_comm,add_left_comm]

@[simp] theorem a_sub (x y : O) : (x-y).a=x.a-y.a := rfl
@[simp] theorem b_sub (x y : O) : (x-y).b=x.b-y.b := rfl
@[simp] theorem c_sub (x y : O) : (x-y).c=x.c-y.c := rfl

def scalar (n : ℤ) : O := ⟨-n,-n,-n⟩

instance addOne : AddGroupWithOne O :=
  { addG with natCast := fun n => scalar n
              intCast := scalar
              natCast_zero := by apply O.ext <;> simp [scalar]
              natCast_succ := by intro n; apply O.ext <;> simp [scalar] <;> ring
              intCast_ofNat := fun _ => rfl
              intCast_negSucc := by intro n; apply O.ext <;> change -(Int.negSucc n) = -(-((n+1:ℕ):ℤ)) <;> omega }

instance : CommRing O := by
  refine { addOne with
           npow := @npowRec O ⟨1⟩ ⟨(·*·)⟩
           add_comm := ?_, left_distrib := ?_, right_distrib := ?_, zero_mul := ?_, mul_zero := ?_,
           mul_assoc := ?_, one_mul := ?_, mul_one := ?_, mul_comm := ?_ }
  all_goals intros; apply O.ext <;> simp [mulCoord] <;> ring

@[simp] theorem a_cast (n : ℤ) : (n:O).a= -n := rfl
@[simp] theorem b_cast (n : ℤ) : (n:O).b= -n := rfl
@[simp] theorem c_cast (n : ℤ) : (n:O).c= -n := rfl
@[simp] theorem a_natCast (n : ℕ) : (n:O).a= -(n:ℤ) := rfl
@[simp] theorem b_natCast (n : ℕ) : (n:O).b= -(n:ℤ) := rfl
@[simp] theorem c_natCast (n : ℕ) : (n:O).c= -(n:ℤ) := rfl
@[simp] theorem a_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).a= -(ofNat(n):ℤ) := rfl
@[simp] theorem b_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).b= -(ofNat(n):ℤ) := rfl
@[simp] theorem c_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).c= -(ofNat(n):ℤ) := rfl
instance : CharZero O where
  cast_injective _ _ h := by simpa using congrArg O.a h
instance : Nontrivial O := ⟨0,1,by intro h; simpa using congrArg O.a h⟩

def sigma : O →+* O where
  toFun x := ⟨x.c,x.a,x.b⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def N (x : O) : ℤ := normForm x.a x.b x.c
def H (x : O) : ℕ := x.a.natAbs+x.b.natAbs+x.c.natAbs

theorem norm_product (x : O) : x*sigma x*sigma (sigma x) = (N x:O) := by
  apply O.ext <;> simp only [a_mul,b_mul,c_mul,a_cast,b_cast,c_cast] <;> dsimp [sigma,N,normForm,mulCoord] <;> ring

@[simp] theorem norm_multiply (x y : O) : N (x*y)=N x*N y := by
  apply Int.cast_injective (α:=O)
  push_cast
  rw [←norm_product,←norm_product,←norm_product]
  simp only [map_mul]
  ring

@[simp] theorem norm_scalar (n : ℤ) : N (n:O)=n^3 := by simp [N,normForm]; ring
@[simp] theorem norm_sigma (x : O) : N (sigma x)=N x := by simp [N,sigma,normForm]; ring

private theorem norm_nonzero_aux (n : ℕ) (x : O) (hn : H x=n) (eqn : N x=0) : x=0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hz : n=0
    · apply O.ext <;> simp [H] at hn ⊢ <;> omega
    obtain ⟨a,b,c⟩ := x
    have ee := congrArg (fun z:ℤ => (z:ZMod 2)) eqn
    dsimp [N,normForm] at ee; push_cast at ee
    have rr := (by decide : ∀ a b c : ZMod 2, normForm a b c=0 → a=0 ∧ b=0 ∧ c=0) _ _ _ ee
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.1
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.2.1
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.2.2
    change a=2*r at hr
    change b=2*s at hs
    change c=2*t at ht
    subst a b c
    let w : O := ⟨r,s,t⟩
    have scale : (⟨2*r,2*s,2*t⟩:O)=2*w := by apply O.ext <;> simp [w,mulCoord] <;> ring
    have ns : 2*H w=n := by simpa [H,w,Int.natAbs_mul,Nat.mul_add] using hn
    have zw : N w=0 := by
      rw [scale,norm_multiply] at eqn
      have h2 : N 2=8 := by decide
      rw [h2] at eqn
      omega
    have small := ih (H w) (by omega) w rfl zw
    rw [scale,small,mul_zero]

theorem N_ne {x : O} (hx : x≠0) : N x≠0 := fun z => hx (norm_nonzero_aux _ _ rfl z)

theorem e_nonzero {x : O} (hx : x≠0) : x*sigma x*sigma (sigma x)≠0 := by
  rw [norm_product]; exact_mod_cast N_ne hx

end O
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

/-! The determinant has absolute value at most seven on the six faces
of the unit cube. Each quadrant certificate below is its polynomial
in the nonnegative barycentric coordinates b, a-b, c, a-c. -/

private theorem face00 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a b c|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a b c)*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 20*(a-b)^3*c*(a-c)^2 + 19*(a-b)^3*c^2*(a-c) + 8*(a-b)^3*c^3 + 27*b*(a-b)^2*(a-c)^3 + 68*b*(a-b)^2*c*(a-c)^2 + 60*b*(a-b)^2*c^2*(a-c) + 22*b*(a-b)^2*c^3 + 26*b^2*(a-b)*(a-c)^3 + 67*b^2*(a-b)*c*(a-c)^2 + 57*b^2*(a-b)*c^2*(a-c) + 19*b^2*(a-b)*c^3 + 8*b^3*(a-c)^3 + 22*b^3*c*(a-c)^2 + 19*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a b c)*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 22*(a-b)^3*c*(a-c)^2 + 23*(a-b)^3*c^2*(a-c) + 6*(a-b)^3*c^3 + 15*b*(a-b)^2*(a-c)^3 + 58*b*(a-b)^2*c*(a-c)^2 + 66*b*(a-b)^2*c^2*(a-c) + 20*b*(a-b)^2*c^3 + 16*b^2*(a-b)*(a-c)^3 + 59*b^2*(a-b)*c*(a-c)^2 + 69*b^2*(a-b)*c^2*(a-c) + 23*b^2*(a-b)*c^3 + 6*b^3*(a-c)^3 + 20*b^3*c*(a-c)^2 + 23*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face01 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a b (-c)|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a b (-c))*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 28*(a-b)^3*c*(a-c)^2 + 35*(a-b)^3*c^2*(a-c) + 14*(a-b)^3*c^3 + 27*b*(a-b)^2*(a-c)^3 + 94*b*(a-b)^2*c*(a-c)^2 + 112*b*(a-b)^2*c^2*(a-c) + 42*b*(a-b)^2*c^3 + 26*b^2*(a-b)*(a-c)^3 + 89*b^2*(a-b)*c*(a-c)^2 + 101*b^2*(a-b)*c^2*(a-c) + 35*b^2*(a-b)*c^3 + 8*b^3*(a-c)^3 + 26*b^3*c*(a-c)^2 + 27*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a b (-c))*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 14*(a-b)^3*c*(a-c)^2 + 7*(a-b)^3*c^2*(a-c) + 15*b*(a-b)^2*(a-c)^3 + 32*b*(a-b)^2*c*(a-c)^2 + 14*b*(a-b)^2*c^2*(a-c) + 16*b^2*(a-b)*(a-c)^3 + 37*b^2*(a-b)*c*(a-c)^2 + 25*b^2*(a-b)*c^2*(a-c) + 7*b^2*(a-b)*c^3 + 6*b^3*(a-c)^3 + 16*b^3*c*(a-c)^2 + 15*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face10 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a (-b) c|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a (-b) c)*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 20*(a-b)^3*c*(a-c)^2 + 19*(a-b)^3*c^2*(a-c) + 8*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 52*b*(a-b)^2*c*(a-c)^2 + 54*b*(a-b)^2*c^2*(a-c) + 26*b*(a-b)^2*c^3 + 14*b^2*(a-b)*(a-c)^3 + 35*b^2*(a-b)*c*(a-c)^2 + 45*b^2*(a-b)*c^2*(a-c) + 27*b^2*(a-b)*c^3 + 7*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a (-b) c)*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 22*(a-b)^3*c*(a-c)^2 + 23*(a-b)^3*c^2*(a-c) + 6*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 74*b*(a-b)^2*c*(a-c)^2 + 72*b*(a-b)^2*c^2*(a-c) + 16*b*(a-b)^2*c^3 + 28*b^2*(a-b)*(a-c)^3 + 91*b^2*(a-b)*c*(a-c)^2 + 81*b^2*(a-b)*c^2*(a-c) + 15*b^2*(a-b)*c^3 + 14*b^3*(a-c)^3 + 42*b^3*c*(a-c)^2 + 35*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face11 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a (-b) (-c)|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a (-b) (-c))*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 28*(a-b)^3*c*(a-c)^2 + 35*(a-b)^3*c^2*(a-c) + 14*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 74*b*(a-b)^2*c*(a-c)^2 + 98*b*(a-b)^2*c^2*(a-c) + 42*b*(a-b)^2*c^3 + 14*b^2*(a-b)*(a-c)^3 + 49*b^2*(a-b)*c*(a-c)^2 + 73*b^2*(a-b)*c^2*(a-c) + 35*b^2*(a-b)*c^3 + 7*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a (-b) (-c))*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 14*(a-b)^3*c*(a-c)^2 + 7*(a-b)^3*c^2*(a-c) + 21*b*(a-b)^2*(a-c)^3 + 52*b*(a-b)^2*c*(a-c)^2 + 28*b*(a-b)^2*c^2*(a-c) + 28*b^2*(a-b)*(a-c)^3 + 77*b^2*(a-b)*c*(a-c)^2 + 53*b^2*(a-b)*c^2*(a-c) + 7*b^2*(a-b)*c^3 + 14*b^3*(a-c)^3 + 42*b^3*c*(a-c)^2 + 35*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face_positive {a b c : ℤ} (ha : 0<a) (hb : |b|≤a) (hc : |c|≤a) :
    |normForm a b c|≤7*a^3 := by
  obtain ⟨bl,bh⟩ := abs_le.mp hb
  obtain ⟨cl,ch⟩ := abs_le.mp hc
  rcases le_total 0 b with bp|bn <;> rcases le_total 0 c with cp|cn
  · exact face00 _ _ _ ha bp bh cp ch
  · simpa using face01 a b (-c) ha bp bh (by omega) (by omega)
  · simpa using face10 a (-b) c ha (by omega) (by omega) cp ch
  · simpa using face11 a (-b) (-c) ha (by omega) (by omega) (by omega) (by omega)

private theorem face {a b c : ℤ} (hb : |b|≤|a|) (hc : |c|≤|a|) :
    |normForm a b c|≤7*|a|^3 := by
  rcases lt_trichotomy a 0 with neg|zero|pos
  · rw [abs_of_neg neg] at hb hc ⊢
    have e := face_positive (a:= -a) (b:= -b) (c:= -c) (by omega) (by simpa) (by simpa)
    rwa [show normForm (-a) (-b) (-c)= -normForm a b c by dsimp [normForm]; ring,abs_neg] at e
  · subst a; simp at hb hc; simp [hb,hc,normForm]
  · rw [abs_of_pos pos] at hb hc ⊢; exact face_positive pos hb hc

theorem norm_round_bound {a b c M : ℤ} (pos : 0<M)
    (ab : 2*|a|≤M) (bb : 2*|b|≤M) (cb : 2*|c|≤M) : |normForm a b c|<M^3 := by
  have lift {n z : ℤ} (h : |z|≤7*n^3) (p : 0≤n) (b : 2*n≤M) : |z|<M^3 := by
    have le := pow_le_pow_left₀ (by positivity : 0≤2*n) b 3
    by_cases hn : n=0
    · subst n
      have zz : z=0 := abs_nonpos_iff.mp (by simpa using h)
      rw [zz,abs_zero]; exact pow_pos pos _
    · nlinarith only [h,le,pow_pos (show 0<n by omega) 3]
  rcases le_total |a| |b| with ab'|ba'
  · rcases le_total |b| |c| with bc|cb'
    · rw [show normForm a b c=normForm c a b by dsimp [normForm]; ring]
      exact lift (face (ab'.trans bc) bc) (abs_nonneg _) cb
    · rw [show normForm a b c=normForm b c a by dsimp [normForm]; ring]
      exact lift (face cb' ab') (abs_nonneg _) bb
  · rcases le_total |a| |c| with ac|ca
    · rw [show normForm a b c=normForm c a b by dsimp [normForm]; ring]
      exact lift (face ac (ba'.trans ac)) (abs_nonneg _) cb
    · exact lift (face ba' ca) (abs_nonneg _) ab

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
namespace O

private def rounded (a d : ℤ) : ℤ := round ((a:ℚ)/d)

private theorem wobble (a d : ℤ) (dn : d≠0) : 2*|a-d*rounded a d|≤|d| := by
  have dq : (d:ℚ)≠0 := by exact_mod_cast dn
  have h := abs_sub_round ((a:ℚ)/d)
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (d:ℚ))
  rw [←abs_mul,mul_sub,mul_div_cancel₀ _ dq] at hh
  have goal : (2:ℚ)*|(a:ℚ)-(d:ℚ)*round ((a:ℚ)/d)|≤|(d:ℚ)| := by linarith only [hh]
  unfold rounded
  exact_mod_cast goal

private def conjProd (x : O) := sigma x*sigma (sigma x)
private def quotient (x y : O) : O :=
  let z := x*conjProd y
  ⟨rounded z.a (N y),rounded z.b (N y),rounded z.c (N y)⟩
private def remainder (x y : O) := x-y*quotient x y

private theorem scalar_mul (n : ℤ) (u : O) : (n:O)*u=⟨n*u.a,n*u.b,n*u.c⟩ := by
  apply O.ext <;> simp [mulCoord] <;> ring

private theorem rem_small (x y : O) (hy : y≠0) : (N (remainder x y)).natAbs < (N y).natAbs := by
  let z := x*conjProd y
  let D := N y
  let q := quotient x y
  have dn : D≠0 := N_ne hy
  have factor : remainder x y*conjProd y=z-(D:O)*q := by
    change (x-y*q)*conjProd y=x*conjProd y-((N y:ℤ):O)*q
    rw [←norm_product]
    dsimp [conjProd]; ring
  have ncp : N (conjProd y)=D^2 := by simp [conjProd,D,pow_two]
  have np : N (remainder x y)*D^2=normForm (z.a-D*q.a) (z.b-D*q.b) (z.c-D*q.c) := by
    rw [←ncp,←norm_multiply,factor,scalar_mul]
    rfl
  have bound := norm_round_bound (abs_pos.mpr dn)
    (wobble z.a D dn) (wobble z.b D dn) (wobble z.c D dn)
  change |normForm (z.a-D*q.a) (z.b-D*q.b) (z.c-D*q.c)| < |D|^3 at bound
  rw [←np,abs_mul,abs_pow,show (3:ℕ)=1+2 from rfl,pow_add,pow_one] at bound
  have strict := lt_of_mul_lt_mul_right bound (sq_nonneg |D|)
  exact_mod_cast (show ((N (remainder x y)).natAbs:ℤ)<((N y).natAbs:ℤ) by simpa [Int.natCast_natAbs] using strict)

instance euclidean : EuclideanDomain O :=
  { (inferInstance : CommRing O), (inferInstance : Nontrivial O) with
    quotient := quotient
    quotient_zero := by intro x; apply O.ext <;> simp [quotient,rounded,N,normForm]
    remainder := remainder
    quotient_mul_add_remainder_eq := by intro x y; dsimp [remainder]; ring
    r := fun x y => (N x).natAbs < (N y).natAbs
    r_wellFounded := (measure (fun x : O => (N x).natAbs)).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro x y hy
      change ¬(N (x*y)).natAbs < (N x).natAbs
      rw [norm_multiply,Int.natAbs_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (N_ne hy))) }

theorem norm_of_unit {u : O} (hu : IsUnit u) : (N u).natAbs=1 := by
  obtain ⟨v,rfl⟩ := hu
  have ee := congrArg (fun x:O => (N x).natAbs) v.mul_inv
  rw [norm_multiply,Int.natAbs_mul] at ee
  have one : (N 1).natAbs=1 := by decide
  rw [one] at ee
  exact Nat.eq_one_of_dvd_one ⟨_, ee.symm⟩

end O
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
namespace UnitReduction

structure Frame where
  r : ℝ
  s : ℝ
  t : ℝ
  sum : r+s+t= -1
  rr : r^2= -2*r-s-2*t
  ss : s^2= -2*s-t-2*r
  tt : t^2= -2*t-r-2*s
  rs : r*s=r+t
  st : s*t=s+r
  tr : t*r=t+s

noncomputable def Frame.cycle (f : Frame) : Frame where
  r := f.s
  s := f.t
  t := f.r
  sum := by linarith [f.sum]
  rr := f.ss
  ss := f.tt
  tt := f.rr
  rs := f.st
  st := f.tr
  tr := f.rs

noncomputable def Frame.ev (f : Frame) : O →+* ℝ where
  toFun x := x.a*f.r+x.b*f.s+x.c*f.t
  map_zero' := by simp
  map_one' := by simp; linarith [f.sum]
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [O.a_mul,O.b_mul,O.c_mul,mulCoord]
    push_cast
    linear_combination -(x.a*y.a:ℝ)*f.rr-(x.b*y.b:ℝ)*f.ss-(x.c*y.c:ℝ)*f.tt
      -(x.a*y.b+x.b*y.a:ℝ)*f.rs-(x.b*y.c+x.c*y.b:ℝ)*f.st-(x.c*y.a+x.a*y.c:ℝ)*f.tr

private theorem root_exists : ∃ v:ℝ, v∈Set.Icc (31/25:ℝ) (5/4) ∧ v^3+v^2-2*v-1=0 := by
  exact intermediate_value_Icc (by norm_num : (31/25:ℝ)≤5/4)
    (f:=fun v:ℝ => v^3+v^2-2*v-1) (by fun_prop)
    (show (0:ℝ)∈Set.Icc _ _ by constructor <;> norm_num)

private noncomputable def root : ℝ := Classical.choose root_exists
private theorem root_spec : root∈Set.Icc (31/25:ℝ) (5/4) ∧ root^3+root^2-2*root-1=0 := Classical.choose_spec root_exists

noncomputable def F : Frame where
  r := root
  s := root^2-2
  t := 1-root-root^2
  sum := by ring
  rr := by ring
  ss := by linear_combination (root-1)*root_spec.2
  tt := by linear_combination (root+1)*root_spec.2
  rs := by linear_combination root_spec.2
  st := by linear_combination -root*root_spec.2
  tr := by linear_combination -root_spec.2

theorem limits : 31/25≤F.r ∧ F.r≤5/4 ∧ -1/2≤F.s ∧ F.s≤ -2/5 ∧ -11/6≤F.t ∧ F.t≤ -7/4 := by
  have r1 : 31/25≤root := root_spec.1.1
  have r2 : root≤5/4 := root_spec.1.2
  have low := pow_le_pow_left₀ (by norm_num : 0≤(31/25:ℝ)) r1 2
  have high := pow_le_pow_left₀ (by linarith : 0≤root) r2 2
  change _≤root ∧ root≤_ ∧ _≤root^2-2 ∧ root^2-2≤_ ∧ _≤1-root-root^2 ∧ 1-root-root^2≤_
  refine ⟨r1,r2,?_,?_,?_,?_⟩ <;> nlinarith only [low,high,r1,r2]

def u0 : O := 1+⟨1,0,0⟩
def u1 : O := 1+⟨0,1,0⟩
def u2 : O := 1+⟨0,0,1⟩

theorem units_product : u0*u1*u2= -1 := by decide
theorem units_product_sq : (u0*u1*u2)^2=1 := by rw [units_product]; ring

def traceForm (x : O) : ℤ := 5*(x.a^2+x.b^2+x.c^2)-4*(x.a*x.b+x.b*x.c+x.c*x.a)

theorem trace_lower (x : O) : x.a^2+x.b^2+x.c^2≤traceForm x := by
  unfold traceForm
  nlinarith only [sq_nonneg (x.a-x.b),sq_nonneg (x.b-x.c),sq_nonneg (x.c-x.a)]

private theorem trace_sum (f : Frame) (x : O) : f.ev x+f.cycle.ev x+f.cycle.cycle.ev x= -(x.a+x.b+x.c:ℝ) := by
  change _*f.r+_*f.s+_*f.t+(_*f.s+_*f.t+_*f.r)+(_*f.t+_*f.r+_*f.s)=_
  linear_combination (x.a+x.b+x.c:ℝ)*f.sum

theorem trace_squares (f : Frame) (x : O) :
    (traceForm x:ℝ)=(f.ev x)^2+(f.cycle.ev x)^2+(f.cycle.cycle.ev x)^2 := by
  have hh := trace_sum f (x*x)
  simp only [map_mul,O.a_mul,O.b_mul,O.c_mul,mulCoord] at hh
  push_cast at hh
  dsimp [traceForm]; push_cast
  linear_combination -hh

theorem norm_embeddings (f : Frame) (x : O) :
    (O.N x:ℝ)=f.ev x*f.cycle.ev x*f.cycle.cycle.ev x := by
  have hh := congrArg f.ev (O.norm_product x)
  simp only [map_mul,map_intCast] at hh
  rw [←hh]; dsimp [Frame.ev,Frame.cycle,O.sigma]; ring

@[simp] theorem ev_u0 (f : Frame) : f.ev u0=1+f.r := by
  rw [u0,map_add,map_one]; simp [Frame.ev]
@[simp] theorem ev_u1 (f : Frame) : f.ev u1=1+f.s := by
  rw [u1,map_add,map_one]; simp [Frame.ev]
@[simp] theorem ev_u2 (f : Frame) : f.ev u2=1+f.t := by
  rw [u2,map_add,map_one]; simp [Frame.ev]

end UnitReduction
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent.UnitReduction

def Generated (x : O) : Prop := ∃ m n k : ℕ, x=u0^m*u1^n*u2^k

private def smallTable : List (O × ℕ × ℕ × ℕ) :=
  [
    (⟨-2,-2,-1⟩,0,2,2),
    (⟨-2,-1,-2⟩,2,2,0),
    (⟨-2,-1,-1⟩,0,2,1),
    (⟨-2,0,-1⟩,2,3,1),
    (⟨-1,-2,-2⟩,2,0,2),
    (⟨-1,-2,-1⟩,1,0,2),
    (⟨-1,-2,0⟩,1,2,3),
    (⟨-1,-1,-2⟩,2,1,0),
    (⟨-1,-1,-1⟩,0,0,0),
    (⟨-1,-1,0⟩,0,0,1),
    (⟨-1,-1,1⟩,2,0,3),
    (⟨-1,0,-1⟩,0,1,0),
    (⟨-1,0,0⟩,2,2,1),
    (⟨-1,1,-1⟩,0,3,2),
    (⟨-1,1,1⟩,4,3,1),
    (⟨0,-1,-2⟩,3,1,2),
    (⟨0,-1,-1⟩,1,0,0),
    (⟨0,-1,0⟩,1,2,2),
    (⟨0,0,-1⟩,2,1,2),
    (⟨0,0,1⟩,1,0,1),
    (⟨0,1,0⟩,0,1,1),
    (⟨0,1,1⟩,2,1,1),
    (⟨0,1,2⟩,2,0,1),
    (⟨1,-1,-1⟩,3,2,0),
    (⟨1,-1,1⟩,1,4,3),
    (⟨1,0,0⟩,1,1,0),
    (⟨1,0,1⟩,1,2,1),
    (⟨1,1,-1⟩,3,1,4),
    (⟨1,1,0⟩,1,1,2),
    (⟨1,1,1⟩,1,1,1),
    (⟨1,1,2⟩,3,2,1),
    (⟨1,2,0⟩,0,1,2),
    (⟨1,2,1⟩,2,1,3),
    (⟨1,2,2⟩,3,1,3),
    (⟨2,0,1⟩,1,2,0),
    (⟨2,1,1⟩,1,3,2),
    (⟨2,1,2⟩,3,3,1),
    (⟨2,2,1⟩,1,3,3)]

private def centered (x : Fin 9) : ℤ := (x.val:ℤ)-4

private theorem small_cover : ∀ i j k : Fin 9,
    let z : O := ⟨centered i, centered j, centered k⟩
    traceForm z≤24 → (O.N z).natAbs=1 → z∈smallTable.map Prod.fst := by decide +kernel

private theorem small_witness : ∀ e∈smallTable, e.1=u0^e.2.1*u1^e.2.2.1*u2^e.2.2.2 := by decide +kernel

theorem small_generation {x : O} (ht : traceForm x≤24) (hn : (O.N x).natAbs=1) : Generated x := by
  have box (a : ℤ) (h : a^2≤24) : ∃ i:Fin 9, centered i=a := by
    have ab : -4≤a ∧ a≤4 := by
      constructor
      · by_contra! neg; have le : a≤ -5 := by omega
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show a+5≤0 by omega) (show a-5≤0 by omega),h]
      · by_contra! pos; have le : 5≤a := by omega
        nlinarith only [mul_nonneg (show 0≤a-5 by omega) (show 0≤a+5 by omega),h]
    exact ⟨⟨(a+4).toNat,by omega⟩,by dsimp [centered]; omega⟩
  have lower := (trace_lower x).trans ht
  obtain ⟨i,hi⟩ := box x.a (by nlinarith [sq_nonneg x.b,sq_nonneg x.c])
  obtain ⟨j,hj⟩ := box x.b (by nlinarith [sq_nonneg x.a,sq_nonneg x.c])
  obtain ⟨k,hk⟩ := box x.c (by nlinarith [sq_nonneg x.a,sq_nonneg x.b])
  have rep : (⟨centered i,centered j,centered k⟩:O)=x := by apply O.ext <;> assumption
  have mem : x∈smallTable.map Prod.fst := by
    have h := small_cover i j k
    dsimp only at h; rw [rep] at h
    exact h ht hn
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact ⟨e.2.1,e.2.2.1,e.2.2.2,eq.symm.trans (small_witness e he)⟩

end BealLayers.SepticDescent.UnitReduction

namespace BealLayers.SepticDescent.UnitReduction

private theorem unit_bounds : (1+F.r)^2≤6 ∧ (1+F.s)^2≤3/4 ∧ (1+F.t)^2≤3/4 := by
  obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rl) (sub_nonneg.mpr ru),rl,ru]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr su),sl,su]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tu),tl,tu]

private theorem shortens {P Q R u v w : ℝ} (small : P^2≤1) (hu : u^2≤6)
    (hv : v^2≤3/4) (hw : w^2≤3/4) (ht : 24<P^2+Q^2+R^2) :
    (u*P)^2+(v*Q)^2+(w*R)^2<P^2+Q^2+R^2 := by
  have h1 := mul_le_mul_of_nonneg_right hu (sq_nonneg P)
  have h2 := mul_le_mul_of_nonneg_right hv (sq_nonneg Q)
  have h3 := mul_le_mul_of_nonneg_right hw (sq_nonneg R)
  nlinarith only [h1,h2,h3,ht,small,sq_nonneg P]

private theorem norm_implies_small {P Q R : ℝ} (h : (P*Q*R)^2=1) : P^2≤1 ∨ Q^2≤1 ∨ R^2≤1 := by
  by_contra! bad
  obtain ⟨hp,hq,hr⟩ := bad
  have h1 : 1*1 < P^2*Q^2 := mul_lt_mul hp hq.le (by norm_num) (sq_nonneg P)
  have h2 : (1:ℝ)*1*1 < P^2*Q^2*R^2 := mul_lt_mul h1 hr.le (by norm_num) (by positivity)
  rw [mul_pow,mul_pow] at h
  linarith

private theorem reduction {x : O} (big : 24<traceForm x) (hn : (O.N x).natAbs=1) :
    traceForm (u0*x)<traceForm x ∨ traceForm (u1*x)<traceForm x ∨ traceForm (u2*x)<traceForm x := by
  have hnorm : (O.N x:ℝ)^2=1 := by
    have hh := congrArg (fun z:ℕ => (z:ℤ)^2) hn
    simp only [Int.natCast_natAbs,sq_abs,Nat.cast_one,one_pow] at hh
    exact_mod_cast hh
  rw [norm_embeddings F x] at hnorm
  have th : (24:ℝ)<(F.ev x)^2+(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2 := by
    rw [←trace_squares]; exact_mod_cast big
  obtain ⟨h0,h1,h2⟩ := unit_bounds
  have lift (w : O) (e : (F.ev (w*x))^2+(F.cycle.ev (w*x))^2+(F.cycle.cycle.ev (w*x))^2 <
      (F.ev x)^2+(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2) : traceForm (w*x)<traceForm x := by
    rw [←trace_squares,←trace_squares] at e
    exact_mod_cast e
  rcases norm_implies_small hnorm with case0|case1|case2
  · left; apply lift
    simp only [map_mul,ev_u0]
    change ((1+F.r)*F.ev x)^2+((1+F.s)*F.cycle.ev x)^2+((1+F.t)*F.cycle.cycle.ev x)^2< _
    exact shortens case0 h0 h1 h2 th
  · right; right; apply lift
    have h := shortens case1 h0 h1 h2
      (show (24:ℝ)<(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2+(F.ev x)^2 by linarith)
    simp only [map_mul,ev_u2]
    change ((1+F.t)*F.ev x)^2+((1+F.r)*F.cycle.ev x)^2+((1+F.s)*F.cycle.cycle.ev x)^2<_
    linarith
  · right; left; apply lift
    have h := shortens case2 h0 h1 h2
      (show (24:ℝ)<(F.cycle.cycle.ev x)^2+(F.ev x)^2+(F.cycle.ev x)^2 by linarith)
    simp only [map_mul,ev_u1]
    change ((1+F.s)*F.ev x)^2+((1+F.t)*F.cycle.ev x)^2+((1+F.r)*F.cycle.cycle.ev x)^2<_
    linarith

private theorem undo0 {x : O} (g : Generated (u0*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+1,b+2,c+2,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u0*x)*(u0*u1^2*u2^2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem undo1 {x : O} (g : Generated (u1*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+2,b+1,c+2,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u1*x)*(u0^2*u1*u2^2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem undo2 {x : O} (g : Generated (u2*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+2,b+2,c+1,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u2*x)*(u0^2*u1^2*u2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem generated_aux (n : ℕ) (x : O) (height : (traceForm x).toNat=n)
    (hn : (O.N x).natAbs=1) : Generated x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases base : traceForm x≤24
    · exact small_generation base hn
    have smaller (w : O) (nw : (O.N w).natAbs=1) (ht : traceForm (w*x)<traceForm x) : Generated (w*x) := by
      have pos : 0≤traceForm (w*x) := le_trans (by positivity) (trace_lower _)
      apply ih (traceForm (w*x)).toNat (by omega) (w*x) rfl
      simp [Int.natAbs_mul,hn,nw]
    rcases reduction (by omega) hn with h0|h1|h2
    · exact undo0 (smaller u0 (by decide) h0)
    · exact undo1 (smaller u1 (by decide) h1)
    · exact undo2 (smaller u2 (by decide) h2)

theorem unit_generated {x : O} (hx : IsUnit x) : Generated x :=
  generated_aux _ x rfl (O.norm_of_unit hx)

end BealLayers.SepticDescent.UnitReduction

namespace BealLayers.SepticDescent

def theta : O := ⟨-1,1,0⟩

theorem septic_away_from_seven {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) : ¬(7:ℤ)∣A ∧ ¬(7:ℤ)∣B := by
  have P : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have noA : ¬(7:ℤ)∣A := by
    rintro ⟨a,ha⟩
    have db : (7:ℤ)∣B := P.dvd_of_dvd_pow (show (7:ℤ)∣B^2 by
      refine ⟨49*a^3-7*a*D^4-D^6,?_⟩
      rw [point,ha]; ring)
    obtain ⟨b,hb⟩ := db
    have dd : (7:ℤ)∣D^6 := by
      refine ⟨7*a^3-a*D^4-b^2,?_⟩
      rw [ha,hb] at point
      linarith only [point]
    exact P.not_isUnit (cop.isUnit_of_dvd' ⟨a,ha⟩ (P.dvd_of_dvd_pow dd))
  refine ⟨noA,?_⟩
  rintro ⟨b,hb⟩
  apply noA
  apply P.dvd_of_dvd_pow (n:=3)
  refine ⟨7*b^2+A*D^4+D^6,?_⟩
  rw [hb] at point
  linarith only [point]

/-- In the real cubic field the three norm factors are pairwise coprime
at a primitive elliptic point. Extracting the first square leaves a unit. -/
theorem septic_square_up_to_unit {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    ∃ (e : Oˣ) (w : O), (A:O)-(D:O)^2*theta=(e:O)*w^2 := by
  let α := (A:O)-(D:O)^2*theta
  have na : O.N α=B^2 := by
    rw [point]
    simp [α,theta,O.N,normForm,sq,mulCoord]; ring
  have fac : α*(O.sigma α*O.sigma (O.sigma α))=(B:O)^2 := by
    rw [←mul_assoc,O.norm_product,na,Int.cast_pow]
  have ba := (septic_away_from_seven cop point).2
  have zb : IsCoprime (7:ℤ) B := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    have nb : ¬7∣B.natAbs := fun d => ba (Int.natAbs_dvd_natAbs.mp d)
    exact (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr nb
  have cb : IsCoprime (7:O) ((B:O)^2) := by
    have ci := zb.map (Int.castRingHom O)
    norm_num at ci
    exact ci.pow_right
  have ad : IsCoprime α (D:O) := by
    obtain ⟨s,t,ht⟩ := cop.map (Int.castRingHom O)
    refine ⟨s,t+s*(D:O)*theta,?_⟩
    dsimp [α]; linear_combination ht
  have rel (T : O) (nt : O.N (theta-T)=7 ∨ O.N (theta-T)= -7) :
      IsRelPrime α ((A:O)-(D:O)^2*T) := by
    intro g ga gt
    have gd : IsCoprime g (D:O) := by
      obtain ⟨s,t,ht⟩ := ad
      obtain ⟨a,ha⟩ := ga
      refine ⟨s*a,t,?_⟩
      rw [ha] at ht
      linear_combination ht
    have dg : g∣(D:O)^2*(theta-T) := by
      have e : (A:O)-(D:O)^2*T-α=(D:O)^2*(theta-T) := by dsimp [α]; ring
      exact e ▸ dvd_sub gt ga
    have z := gd.pow_right.dvd_of_dvd_mul_left dg
    have ng : g∣(O.N (theta-T):O) :=
      O.norm_product (theta-T) ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
    have g7 : g∣(7:O) := by
      rcases nt with h|h
      · simpa only [h,Int.cast_ofNat] using ng
      · simpa only [h,Int.cast_neg,Int.cast_ofNat,dvd_neg] using ng
    exact cb.isUnit_of_dvd' g7 (fac ▸ dvd_mul_of_dvd_left ga _)
  have c1 : IsRelPrime α (O.sigma α) := by
    simpa [α] using rel (O.sigma theta) (Or.inl (by decide))
  have c2 : IsRelPrime α (O.sigma (O.sigma α)) := by
    simpa [α] using rel (O.sigma (O.sigma theta)) (Or.inr (by decide))
  let := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (c1.mul_right c2)) fac
  exact ⟨e,w,he.symm.trans (mul_comm _ _)⟩

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
open UnitReduction

private theorem split_exponent (u : O) (m : ℕ) :
    u^m=u^(m%2)*(u^(m/2))^2 := by
  conv_lhs => rw [←Nat.mod_add_div m 2]
  rw [pow_add,Nat.mul_comm 2,pow_mul]

theorem positive_unit_classes {e : O} (unit : IsUnit e) (norm : O.N e=1) :
    ∃ w:O, e=w^2 ∨ e=(u1*u2)*w^2 ∨ e=(u0*u2)*w^2 ∨ e=(u0*u1)*w^2 := by
  obtain ⟨a,b,c,he⟩ := unit_generated unit
  let w := u0^(a/2)*u1^(b/2)*u2^(c/2)
  have rep : e=(u0^(a%2)*u1^(b%2)*u2^(c%2))*w^2 := by
    rw [he,split_exponent u0 a,split_exponent u1 b,split_exponent u2 c]
    dsimp only [w]; ring
  have bin (n : ℕ) : n%2=0 ∨ n%2=1 := by omega
  refine ⟨w,?_⟩
  rcases bin a with aa|aa <;> rcases bin b with bb|bb <;> rcases bin c with cc|cc
  · simp [aa,bb,cc] at rep
    exact Or.inl rep
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u2)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u1)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inl rep)
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u0)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inr (Or.inl rep))
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inr (Or.inr rep))
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u0*u1*u2)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]

theorem septic_four_square_classes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    ∃ w:O, (A:O)-(D:O)^2*theta=w^2 ∨ (A:O)-(D:O)^2*theta=(u1*u2)*w^2 ∨
      (A:O)-(D:O)^2*theta=(u0*u2)*w^2 ∨ (A:O)-(D:O)^2*theta=(u0*u1)*w^2 := by
  obtain ⟨e,v,he⟩ := septic_square_up_to_unit cop point
  have nA : O.N ((A:O)-(D:O)^2*theta)=B^2 := by
    rw [point]; simp [theta,O.N,normForm,sq,mulCoord]; ring
  rw [he,O.norm_multiply,pow_two,O.norm_multiply] at nA
  have ub := O.norm_of_unit e.isUnit
  have b0 : B≠0 := by intro z; exact (septic_away_from_seven cop point).2 (z ▸ dvd_zero _)
  have ne : O.N (e:O)=1 := by
    have ab : |O.N (e:O)|=1 := by rw [←Int.natCast_natAbs,ub]; norm_num
    rcases le_total 0 (O.N (e:O)) with pos|neg
    · rwa [abs_of_nonneg pos] at ab
    · rw [abs_of_nonpos neg] at ab
      have : O.N (e:O)= -1 := by omega
      rw [this] at nA; nlinarith only [nA,sq_nonneg (O.N v),sq_pos_of_ne_zero b0]
  obtain ⟨w,hw|hw|hw|hw⟩ := positive_unit_classes e.isUnit ne
  · exact ⟨w*v,Or.inl (by rw [he,hw]; ring)⟩
  · exact ⟨w*v,Or.inr (Or.inl (by rw [he,hw]; ring))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inl (by rw [he,hw]; ring)))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inr (by rw [he,hw]; ring)))⟩

private theorem theta_ev (f : Frame) : f.ev theta=f.s-f.r := by
  simp [theta,Frame.ev]; ring

theorem septic_real_square_class {A D : ℤ} (dn : D≠0) (w : O) :
    (A:O)-(D:O)^2*theta≠(u1*u2)*w^2 := by
  intro eqn
  obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  have e1 := congrArg F.ev eqn
  have e2 := congrArg F.cycle.cycle.ev eqn
  simp only [map_sub,map_mul,map_pow,map_intCast,ev_u1,ev_u2,theta_ev] at e1 e2
  change (A:ℝ)-(D:ℝ)^2*(F.r-F.t)=(1+F.r)*(1+F.s)*(F.cycle.cycle.ev w)^2 at e2
  have pos : 0<(D:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast dn)
  have h1 : (A:ℝ)-(D:ℝ)^2*(F.s-F.r)≤0 := by
    rw [e1]; exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
  have h2 : 0≤(A:ℝ)-(D:ℝ)^2*(F.r-F.t) := by
    rw [e2]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have strict := mul_lt_mul_of_pos_left (show F.s-F.r<F.r-F.t by linarith) pos
  linarith only [strict,h1,h2]

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

open UnitReduction

def modFourRep (z : O) : ZMod 4 × ZMod 4 × ZMod 4 := (z.a,z.b,z.c)

private def localSquare (s : Bool) (x y z : ZMod 4) : ZMod 4 × ZMod 4 × ZMod 4 :=
  let a := mulCoord x y z x y z
  let b := mulCoord y z x y z x
  let c := mulCoord z x y z x y
  if s then (mulCoord 0 0 1 a b c,mulCoord 0 1 0 b c a,mulCoord 1 0 0 c a b)
  else (mulCoord 1 0 0 a b c,mulCoord 0 0 1 b c a,mulCoord 0 1 0 c a b)

private theorem unitSquareReduction (w : O) :
    modFourRep ((u0*u2)*w^2)=localSquare true w.a w.b w.c ∧
    modFourRep ((u0*u1)*w^2)=localSquare false w.a w.b w.c := by
  have p1 : u0*u2=(⟨0,0,1⟩:O) := by decide
  have p2 : u0*u1=(⟨1,0,0⟩:O) := by decide
  rw [p1,p2]
  constructor <;> ext <;> simp [localSquare,modFourRep,sq,mulCoord]

private theorem primitiveSepticShapes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    modFourRep ((A:O)-(D:O)^2*theta)=(1,3,0) ∨
      modFourRep ((A:O)-(D:O)^2*theta)=(3,3,3) := by
  have red : modFourRep ((A:O)-(D:O)^2*theta)=
      (-(A:ZMod 4)+(D:ZMod 4)^2,-(A:ZMod 4)-(D:ZMod 4)^2,-(A:ZMod 4)) := by
    ext <;> simp [modFourRep,sq,theta,mulCoord] <;> ring
  rw [red]
  have mod := congrArg (fun t:ℤ => (t:ZMod 4)) point
  push_cast at mod
  have prim : 2*(A:ZMod 4)≠0 ∨ 2*(D:ZMod 4)≠0 := by
    by_contra! hh
    obtain ⟨s,t,h⟩ := cop
    have eq := congrArg (fun n:ℤ => (n:ZMod 4)) h
    push_cast at eq
    exact (by decide : (2:ZMod 4)≠0) (by linear_combination -2*eq+(s:ZMod 4)*hh.1+(t:ZMod 4)*hh.2)
  exact (by decide : ∀ a d b : ZMod 4, (2*a≠0 ∨ 2*d≠0) →
    b^2=a^3-7*a*d^4-7*d^6 → (-a+d^2,-a-d^2,-a)=(1,3,0) ∨
       (-a+d^2,-a-d^2,-a)=(3,3,3)) _ _ _ prim mod

theorem septic_shape_excludes_two {alpha : O} (geom : modFourRep alpha=(1,3,0) ∨ modFourRep alpha=(3,3,3)) (w : O) :
    alpha≠(u0*u2)*w^2 ∧ alpha≠(u0*u1)*w^2 := by
  have certificate : ∀ (s : Bool) (x y z : ZMod 4), localSquare s x y z≠(1,3,0) ∧
    localSquare s x y z≠(3,3,3) := by decide
  constructor
  · intro h
    rw [h,(unitSquareReduction w).1] at geom
    exact geom.elim (certificate true _ _ _).1 (certificate true _ _ _).2
  · intro h
    rw [h,(unitSquareReduction w).2] at geom
    exact geom.elim (certificate false _ _ _).1 (certificate false _ _ _).2

/-- Two nontrivial unit square classes are incompatible with primitive
rational coordinates already at the prime two. -/
theorem septic_exclude_two_unit_classes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) (w : O) :
    ((A:O)-(D:O)^2*theta≠(u0*u2)*w^2) ∧ ((A:O)-(D:O)^2*theta≠(u0*u1)*w^2) := by
  exact septic_shape_excludes_two (primitiveSepticShapes cop point) w

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

private def traceU (u : O) : ℤ := -(u.a+u.b+u.c)

private def secondU (u : O) : ℤ := traceU (u*O.sigma u)

private theorem septic_symmetric_sums (u : O) (A D : ℤ)
    (hs : u^2=(A:O)-(D:O)^2*(⟨-1,1,0⟩:O)) :
    (traceU u)^2-2*secondU u=3*A ∧
      (secondU u)^2-2*traceU u*O.N u=3*A^2-7*D^4 ∧
      (O.N u)^2=A^3-7*A*D^4-7*D^6 := by
  let V := (A:O)-(D:O)^2*(⟨-1,1,0⟩:O)
  have h1 : (traceU u)^2-2*secondU u=traceU (u^2) := by
    simp [traceU,secondU,O.sigma,sq,mulCoord]; ring
  have h2 : (secondU u)^2-2*traceU u*O.N u=secondU (u^2) := by
    simp [traceU,secondU,O.sigma,O.N,normForm,sq,mulCoord]; ring
  have h3 : (O.N u)^2=O.N (u^2) := by rw [sq,sq,O.norm_multiply]
  rw [hs] at h1 h2 h3
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_⟩
  · simp [traceU,sq,mulCoord]; ring
  · simp [secondU,traceU,O.sigma,sq,mulCoord]; ring
  · simp [O.N,normForm,sq,mulCoord]; ring

private theorem halving_from_symmetric_sums {a q r s : ℚ}
    (e1 : q^2-2*r=3*a) (e2 : r^2-2*q*s=3*a^2-7) (e3 : s^2=a^3-7*a-7) :
    ∃ u v : ℚ, v^2=u^3-7*u-7 ∧
      a*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49 := by
  let u := a+r
  let v := s-q*r
  have curve : v^2=u^3-7*u-7 := by
    dsimp [u,v]; linear_combination e3+r*e2+r^2*e1
  have tangent : 3*u^2-7= -2*q*v := by dsimp [u,v]; linear_combination -e2-2*r*e1
  have sum : q^2=a+2*u := by dsimp [u]; linear_combination e1
  have dup : (3*u^2-7)^2=4*(a+2*u)*(u^3-7*u-7) := by
    calc _ = 4*q^2*v^2 := by rw [tangent]; ring
         _ = _ := by rw [curve,sum]
  exact ⟨u,v,curve,by linear_combination -dup⟩

/-- A square root in the real cubic field gives a rational half point on
the septic descent elliptic curve, with the duplication identity written
homogeneously so that it also applies at zeros of its denominator. -/
theorem septic_rational_halving {A D : ℤ} {U : O} (D0 : D≠0)
    (hs : U^2=(A:O)-(D:O)^2*(⟨-1,1,0⟩:O)) :
    ∃ u v : ℚ, v^2=u^3-7*u-7 ∧
      ((A:ℚ)/(D:ℚ)^2)*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49 := by
  obtain ⟨s1,s2,s3⟩ := septic_symmetric_sums U A D hs
  let q : ℚ := traceU U
  let r : ℚ := secondU U
  let s : ℚ := O.N U
  have e1 : q^2-2*r=3*(A:ℚ) := by dsimp only [q,r]; exact_mod_cast s1
  have e2 : r^2-2*q*s=3*(A:ℚ)^2-7*(D:ℚ)^4 := by dsimp only [q,r,s]; exact_mod_cast s2
  have e3 : s^2=(A:ℚ)^3-7*A*(D:ℚ)^4-7*(D:ℚ)^6 := by dsimp only [s]; exact_mod_cast s3
  have dn : (D:ℚ)≠0 := by exact_mod_cast D0
  apply halving_from_symmetric_sums (q:=q/D) (r:=r/(D:ℚ)^2) (s:=s/(D:ℚ)^3)
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp; linear_combination e3

end BealLayers.SepticDescent

/-! Integral formulae for rational two-isogeny descent. -/

namespace BealLayers.RationalTwoDescent

theorem integer_square {z : ℚ} {n : ℤ} (h : z^2=(n:ℚ)) : ∃ r : ℤ, r^2=n := by
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (n:ℚ) from ⟨z,by simpa [pow_two] using h.symm⟩)
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

end BealLayers.RationalTwoDescent

namespace BealLayers.SepticDescent

/-- A rational point on a short integral Weierstrass equation has primitive
integral numerator, square denominator and the corresponding integral ordinate. -/
theorem primitive_short_weierstrass_coordinates {s t:ℤ} {x y:ℚ}
    (h:y^2=x^3+(s:ℚ)*x+t) : ∃ A D B:ℤ, D≠0 ∧ IsCoprime A D ∧
      B^2=A^3+s*A*D^4+t*D^6 ∧ x=(A:ℚ)/(D:ℚ)^2 ∧ y=(B:ℚ)/(D:ℚ)^3 := by
  let a:=x.num
  let q:ℤ:=x.den
  let F:=a^3+s*a*q^2+t*q^3
  have qp : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have q0 : (q:ℚ)≠0 := by exact_mod_cast qp.ne'
  have rep : x=(a:ℚ)/q := x.num_div_den.symm
  have aq : IsCoprime a q := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using x.reduced)
  have qf : IsCoprime q F := by
    obtain ⟨u,v,uv⟩ := aq.symm.pow_right (n:=3)
    exact ⟨u-v*(s*a*q+t*q^2),v,by dsimp [F]; linear_combination uv⟩
  have fvalue : y^2*(q:ℚ)^3=(F:ℚ) := by
    rw [rep] at h
    dsimp [F]; push_cast
    field_simp [q0] at h
    linear_combination h
  obtain ⟨k,hk⟩ := RationalTwoDescent.integer_square (z:=y*q^2) (n:=q*F)
    (by push_cast; linear_combination (q:ℚ)*fvalue)
  obtain ⟨d,ed⟩ := Int.sq_of_isCoprime qf hk.symm
  have dq : q=d^2 := by rcases ed with h|h <;> nlinarith only [qp,h,sq_nonneg d]
  have dn : d≠0 := by intro z; simp [dq,z] at qp
  have dq0 : (d:ℚ)≠0 := by exact_mod_cast dn
  have xd : x=(a:ℚ)/(d:ℚ)^2 := by simpa [dq] using rep
  have fy : (y*(d:ℚ)^3)^2=(F:ℚ) := by rw [dq] at fvalue; push_cast at fvalue; linear_combination fvalue
  obtain ⟨b,hb⟩ := RationalTwoDescent.integer_square fy
  have signed : ∃ B:ℤ, B^2=F ∧ (B:ℚ)=y*(d:ℚ)^3 := by
    have sqr : (b:ℚ)^2=(y*(d:ℚ)^3)^2 := fy ▸ (by exact_mod_cast hb)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with pos|neg
    · exact ⟨b,hb,pos⟩
    · exact ⟨-b,by simpa using hb,by push_cast; linear_combination -neg⟩
  obtain ⟨B,BF,By⟩ := signed
  exact ⟨a,d,B,dn,aq.of_isCoprime_of_dvd_right (dq ▸ dvd_pow_self _ (by decide)),
    by dsimp [F] at BF; rw [dq] at BF; linear_combination BF,xd,
    (eq_div_iff (pow_ne_zero _ dq0)).mpr By.symm⟩

theorem septic_integral_coordinates {x y:ℚ} (h:y^2=x^3-7*x-7) :
    ∃ A D B:ℤ, D≠0 ∧ IsCoprime A D ∧ B^2=A^3-7*A*D^4-7*D^6 ∧ x=(A:ℚ)/(D:ℚ)^2 := by
  obtain ⟨A,D,B,dn,co,BF,X,_⟩ := primitive_short_weierstrass_coordinates (s:=-7) (t:=-7) (x:=x) (y:=y)
    (by norm_num; linear_combination h)
  exact ⟨A,D,B,dn,co,by linear_combination BF,X⟩

end BealLayers.SepticDescent

namespace BealLayers.SepticHeight

private def N (a b:ℤ) := a^4+14*a^2*b^2+56*a*b^3+49*b^4
private def D (a b:ℤ) := 4*b*(a^3-7*a*b^2-7*b^3)
private def A (a b:ℤ) := 4*a^3-28*a^2*b+28*a*b^2+84*b^3
private def B (a b:ℤ) := 7*a^3-21*a^2*b+70*a*b^2+147*b^3
private def C (a b:ℤ) := -12*a^2*b+112*b^3
private def E (a b:ℤ) := 3*a^3+35*a*b^2+189*b^3

private theorem identities (a b:ℤ) :
    4*a^7=A a b*N a b+B a b*D a b ∧ 196*b^7=C a b*N a b+E a b*D a b := by
  constructor <;> dsimp [A,B,C,E,N,D] <;> ring

private theorem finite_common {a b g:ℤ} (c:IsCoprime a b) (n:g∣N a b) (d:g∣D a b) : g∣196 := by
  have pair := identities a b
  have aa : g∣4*a^7 := pair.1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣196*b^7 := pair.2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have aaa : g∣196*a^7 := (show (4:ℤ)*a^7 ∣ 196*a^7 by use 49; ring) |> aa.trans
  obtain ⟨s,t,st⟩ := (c.pow_left (m:=7)).pow_right (n:=7)
  have comb := dvd_add (dvd_mul_of_dvd_right aaa s) (dvd_mul_of_dvd_right bb t)
  have e : s*(196*a^7)+t*(196*b^7)=196 := by linear_combination 196*st
  rwa [e] at comb

private theorem cubic_bound (a b H u v w t:ℤ) (ha:|a|≤H) (hb:|b|≤H) :
    |u*a^3+v*a^2*b+w*a*b^2+t*b^3|≤(|u|+|v|+|w|+|t|)*H^3 := by
  have bound : 0≤H := (abs_nonneg a).trans ha
  calc
    _ ≤ |u*a^3|+|v*a^2*b|+|w*a*b^2|+|t*b^3| := by
      apply (abs_add_le ..).trans
      gcongr
      apply (abs_add_le ..).trans
      gcongr
      exact abs_add_le ..
    _ ≤ |u| * H^3+|v| * H^2*H+|w| * H*H^2+|t| * H^3 := by
      simp only [abs_mul,abs_pow]
      gcongr
    _ = _ := by ring

private theorem arch_bound (a b:ℤ) (bp:0<b) :
    (max a.natAbs b.natAbs)^4≤98*max (N a b).natAbs (D a b).natAbs := by
  let H := max |a| |b|
  let M := max |N a b| |D a b|
  have ha : |a|≤H := le_max_left ..
  have hb : |b|≤H := le_max_right ..
  have hp : 0<H := (abs_pos.mpr bp.ne').trans_le hb
  have Nl : |N a b|≤M := le_max_left ..
  have Dl : |D a b|≤M := le_max_right ..
  have Mp : 0≤M := (abs_nonneg _).trans Nl
  have cA : |A a b|≤144*H^3 := by
    simpa [A,sub_eq_add_neg] using cubic_bound a b H 4 (-28) 28 84 ha hb
  have cB : |B a b|≤245*H^3 := by
    simpa [B,sub_eq_add_neg] using cubic_bound a b H 7 (-21) 70 147 ha hb
  have cC : |C a b|≤124*H^3 := by
    simpa [C] using cubic_bound a b H 0 (-12) 0 112 ha hb
  have cE : |E a b|≤227*H^3 := by
    simpa [E] using cubic_bound a b H 3 0 35 189 ha hb
  have collect {s u v w k l:ℤ} (eq:s*w^7=u*N a b+v*D a b) (sp:0 ≤ s)
      (eu:|u|≤k*H^3) (ev:|v|≤l*H^3) : s*|w|^7≤(k+l)*H^3*M := by
    calc s*|w|^7 = |s*w^7| := by rw [abs_mul,abs_pow,abs_of_nonneg sp]
         _ ≤ |u*N a b|+|v*D a b| := eq ▸ abs_add_le ..
         _ ≤ (k*H^3)*M+(l*H^3)*M := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul eu Nl (abs_nonneg _) ((abs_nonneg _).trans eu))
             (mul_le_mul ev Dl (abs_nonneg _) ((abs_nonneg _).trans ev))
         _ = _ := by ring
  have a7 := collect (identities a b).1 (by decide) cA cB
  have b7 := collect (identities a b).2 (by decide) cC cE
  have cap : H^4≤98*M := by
    apply le_of_mul_le_mul_right (a:=H^3) _ (by positivity)
    rcases le_total |a| |b| with lo|hi
    · have h : H=|b| := max_eq_right lo
      rw [←h] at b7
      nlinarith only [b7,mul_nonneg (pow_nonneg hp.le 3) Mp]
    · have h : H=|a| := max_eq_left hi
      rw [←h] at a7
      nlinarith only [a7,mul_nonneg (pow_nonneg hp.le 3) Mp]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    98*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by simpa [H,M,Int.natCast_natAbs] using cap)

private def H (x:ℚ) := max x.num.natAbs x.den

private theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have cop := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced) :
    IsCoprime x.num (x.den:ℤ)).isRelPrime
  have bd : (x.den:ℤ)∣q := cop.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,fun z => q0 (by simpa [z] using hg),?_,by simpa [mul_comm] using hg⟩
  apply mul_right_cancel₀ dx
  rw [eq,hg]; ring

private theorem no_rational_root (u:ℚ) : u^3-7*u-7≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : a^3-7*a*b^2-7*b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show (a:ℚ)^3-7*a*(b:ℚ)^2-7*(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, a^3-7*a*b^2-7*b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced

private theorem growth {x u:ℚ} (eq:x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) :
    H u^4≤19208*H x := by
  let a := u.num
  let b : ℤ := u.den
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=4*(u^3-7*u-7)*(b:ℚ)^4 := by
    dsimp [D]; push_cast; rw [ub]; field_simp
  have dn : D a b≠0 := by
    have h : (D a b:ℚ)≠0 := de ▸ mul_ne_zero (mul_ne_zero (by decide) (no_rational_root u)) (pow_ne_zero _ b0)
    exact_mod_cast h
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp
  obtain ⟨g,_,ng,dg⟩ := reduced_scale dn val
  have gc := finite_common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤196 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have v := arch_bound a b bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at v
  exact v.trans (by rw [←mul_assoc]; gcongr; omega)

private def quartic (a b:ℤ) := a^3*b-7*a*b^3-7*b^4
private theorem terminal : ∀ s:Bool, ∀ a b:Fin 27, 0<b.val →
    let F := quartic (if s then (a.val:ℤ) else -(a.val:ℤ)) b.val
    ¬(0≤F ∧ F.toNat.sqrt^2=F.toNat) := by decide +kernel

/-- Everywhere rational halving on y²=x³−7x−7 forces the affine locus to be empty. -/
theorem no_points_of_halving
    (half : ∀ x y:ℚ, y^2=x^3-7*x-7 → ∃ u v:ℚ, v^2=u^3-7*u-7 ∧
      x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) (x y:ℚ) : y^2≠x^3-7*x-7 := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, y^2=x^3-7*x-7 ∧ H x=n
  have existsP : ∃ n, P n := ⟨_,x,y,eq,rfl⟩
  obtain ⟨s,t,pt,ht⟩ := Nat.find_spec existsP
  obtain ⟨u,v,pu,du⟩ := half s t pt
  have small := Nat.find_min' existsP (show P (H u) from ⟨_,_,pu,rfl⟩)
  rw [←ht] at small
  have grow := (growth du).trans (Nat.mul_le_mul_left 19208 small)
  have cap : H u<27 := by
    by_contra! big
    have h3 := Nat.pow_le_pow_left big 3
    nlinarith only [grow,h3,Nat.mul_le_mul_right (H u) h3,big]
  let a:=u.num
  let b:=u.den
  have ca : a.natAbs<27 := (le_max_left ..).trans_lt cap
  have cb : b<27 := (le_max_right ..).trans_lt cap
  have base : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  rw [base] at pu
  field_simp [b0] at pu
  have square : IsSquare ((quartic a b:ℤ):ℚ) := by
    refine ⟨v*b^2,?_⟩
    dsimp [quartic]; push_cast
    linear_combination -(b:ℚ)*pu
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp square
  have sq : 0≤quartic a b ∧ (quartic a b).toNat.sqrt^2=(quartic a b).toNat := by
    rw [hw]
    constructor
    · exact mul_self_nonneg _
    · have ee : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
      rw [ee,Int.toNat_natCast,Nat.sqrt_eq,pow_two]
  have sign : ∃ k:Bool, (if k then (a.natAbs:ℤ) else -(a.natAbs:ℤ))=a := by
    by_cases z : 0≤a
    · exact ⟨true,by simp [abs_of_nonneg z]⟩
    · exact ⟨false,by simp [abs_of_neg (lt_of_not_ge z)]⟩
  obtain ⟨k,hk⟩ := sign
  have fin := terminal k ⟨_,ca⟩ ⟨_,cb⟩ u.den_pos
  dsimp only at fin
  rw [hk] at fin
  exact fin sq

end BealLayers.SepticHeight

/-! Primitive two-square layers with odd perfect-power norm are
actual odd powers in the Gaussian integers. -/

namespace BealLayers.GaussianPowers

private def I : GaussianInt := ⟨0,1⟩

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u^4=1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) u).mpr hu
  rcases u with ⟨r,s⟩
  change r*r-(-1)*s*s=1 at hn
  have ⟨rl,rh⟩ : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
  have ⟨sl,sh⟩ : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
  interval_cases r <;> interval_cases s <;> first | decide | norm_num at hn

/-- For every odd exponent, both coordinates of the marked primitive
point are the coordinates of one and the same Gaussian power. -/
theorem extract_odd_power {a b c n : ℕ} (co : a.Coprime b) (oc : Odd c) (on : Odd n)
    (eqn : a^2+b^2=c^n) : ∃ w : GaussianInt, w^n=(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt) := by
  let G : GaussianInt := ⟨a,b⟩
  have su : G+star G=2*(a:GaussianInt) := by ext <;> simp [G]; ring
  have df : (G-star G)*(-I)=2*(b:GaussianInt) := by ext <;> simp [G,I]; ring
  have norm : G*star G=(c:GaussianInt)^n := by
    rw [← Nat.cast_pow,← eqn]
    ext <;> simp [G,pow_two]; ring
  have cp : IsRelPrime G (star G) := by
    intro d d1 d2
    have da : d∣2*(a:GaussianInt) := su ▸ dvd_add d1 d2
    have db : d∣2*(b:GaussianInt) := df ▸ dvd_mul_of_dvd_left (dvd_sub d1 d2) _
    obtain ⟨U,V,bez⟩ : IsCoprime (a:GaussianInt) b := co.cast
    have dd : d∣2 := by
      convert dvd_add (dvd_mul_of_dvd_right da U) (dvd_mul_of_dvd_right db V) using 1
      linear_combination -2*bez
    have d3 : d∣(c:GaussianInt)^n := norm ▸ dvd_mul_of_dvd_left d1 _
    have cpo : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat
    exact (show IsCoprime (2:GaussianInt) ((c:GaussianInt)^n) from
      (show IsCoprime (2:GaussianInt) c from cpo.cast).pow_right).isUnit_of_dvd' dd d3
  let := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) norm
  obtain ⟨j,nj⟩ := on
  have nn : n*n=4*(j^2+j)+1 := by rw [nj]; ring
  refine ⟨r*(u:GaussianInt)^n,?_⟩
  rw [mul_pow,←pow_mul,nn,pow_add,pow_mul,unit_fourth u.isUnit,one_pow,pow_one,one_mul,hu]

end BealLayers.GaussianPowers


namespace BealLayers.QuarticSeptic

def septicFactor {R : Type*} [CommRing R] (s t : R) :=
  s^6-21*s^4*t^2+35*s^2*t^4-7*t^6

private theorem septic_coprime {s t : ℤ} (cop : IsCoprime s t) (s7 : ¬(7:ℤ)∣s) :
    IsCoprime s (septicFactor s t) := by
  have c7 : IsCoprime 7 s := (show Prime (7:ℤ) by norm_num).coprime_iff_not_dvd.mpr s7
  have base := c7.symm.neg_right.mul_right (cop.pow_right (n:=6))
  rw [show septicFactor s t=(-7)*t^6+s*(s^5-21*s^3*t^2+35*s*t^4) by dsimp [septicFactor]; ring]
  exact base.add_mul_left_right _

private theorem positive_square {s t v : ℤ} (cop : IsCoprime s t)
    (sq : septicFactor s t=v^2 ∨ septicFactor s t= -v^2) : septicFactor s t=v^2 := by
  rcases sq with yes|bad
  · exact yes
  exfalso
  have red := congrArg (fun n:ℤ => (n:ZMod 16)) bad
  dsimp [septicFactor] at red; push_cast at red
  let f : ZMod 16 →+* ZMod 2 := ZMod.castHom (by decide : 2∣16) _
  have local' : ∀ s t v : ZMod 16, septicFactor s t= -v^2 → f s=0 ∧ f t=0 := by decide +kernel
  have pair := local' _ _ _ red
  simp only [map_intCast] at pair
  exact (by decide : ¬IsUnit (2:ℤ)) (cop.isUnit_of_dvd'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.1) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.2))

private theorem septic_parameter {s t a : ℤ} (t0 : t≠0) (co : IsCoprime s t) (s7 : ¬(7:ℤ)∣s)
    (e : a^2=s*septicFactor s t ∨ a^2= (-s)*septicFactor s t) :
    ∃ x y : ℚ, y^2=x^6-21*x^4+35*x^2-7 := by
  have cp := septic_coprime co s7
  have roots : ∃ v : ℤ, septicFactor s t=v^2 ∨ septicFactor s t= -v^2 := by
    rcases e with e|e
    · exact Int.sq_of_isCoprime cp.symm (by rw [mul_comm]; exact e.symm)
    · exact Int.sq_of_isCoprime cp.neg_left.symm (by rw [mul_comm]; exact e.symm)
  obtain ⟨v,vv⟩ := roots
  have ev := positive_square co vv
  have qeq : (s:ℚ)^6-21*(s:ℚ)^4*(t:ℚ)^2+35*(s:ℚ)^2*(t:ℚ)^4-7*(t:ℚ)^6=(v:ℚ)^2 := by
    dsimp [septicFactor] at ev; exact_mod_cast ev
  refine ⟨(s:ℚ)/t,(v:ℚ)/(t:ℚ)^3,?_⟩
  have tn : (t:ℚ)≠0 := by exact_mod_cast t0
  field_simp [tn]
  linear_combination -qeq

theorem seventh_power_sextic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^7) : ∃ x y : ℚ, y^2=x^6-21*x^4+35*x^2-7 := by
  have oc : Odd c := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have elim {a b : ℕ} (o : Odd a) (eq : a^4+b^4=c^7) : False := by
      obtain ⟨u,hu⟩ := o
      have zz := congrArg (fun n:ℕ => (n:ZMod 4)) eq
      rw [hu,hk] at zz; push_cast at zz
      exact (by decide : ∀ u b k : ZMod 4, (2*u+1)^4+b^4≠(k+k)^7) _ _ _ zz
    have ae := (Nat.even_or_odd a).resolve_right (fun ao => elim ao eqn)
    have be := (Nat.even_or_odd b).resolve_right (fun bo => elim bo ((add_comm ..).trans eqn))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp ae) (even_iff_two_dvd.mp be)) co
  obtain ⟨w,hw⟩ := GaussianPowers.extract_odd_power (a:=a^2) (b:=b^2) (co.pow 2 2) oc
    (by decide : Odd 7) (by simpa [←pow_mul] using eqn)
  have wr := congrArg Zsqrtd.re hw
  have wi := congrArg Zsqrtd.im hw
  change (w^7).re=((a^2:ℕ):ℤ) at wr
  change (w^7).im=((b^2:ℕ):ℤ) at wi
  simp [pow_succ] at wr wi
  have ar : (a:ℤ)^2=w.re*septicFactor w.re w.im := by dsimp [septicFactor]; linear_combination -wr
  have br : (b:ℤ)^2=(-w.im)*septicFactor w.im w.re := by dsimp [septicFactor]; linear_combination -wi
  have ic : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,br] at ic
  have cg : IsCoprime w.re w.im := by simpa using (ic.of_mul_left_left.of_mul_right_left).neg_right
  have ar0 : w.re≠0 := by intro hh; rw [hh,zero_mul] at ar; exact pow_ne_zero 2 (by exact_mod_cast ap.ne') ar
  have bi0 : w.im≠0 := by intro hh; rw [hh,neg_zero,zero_mul] at br; exact pow_ne_zero 2 (by exact_mod_cast bp.ne') br
  by_cases sr : (7:ℤ)∣w.re
  · have si : ¬(7:ℤ)∣w.im := fun h => (by decide : ¬IsUnit (7:ℤ)) (cg.isUnit_of_dvd' sr h)
    exact septic_parameter ar0 cg.symm si (.inr br)
  · exact septic_parameter bi0 cg sr (.inl ar)

theorem seventh_power_elliptic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^7) : ∃ x y : ℚ, y^2=x^3-7*x-7 := by
  obtain ⟨s,t,eq⟩ := seventh_power_sextic_cover ap bp co eqn
  exact ⟨(s^2-7)/4,t/8,by linear_combination eq/64⟩

end BealLayers.QuarticSeptic

namespace BealLayers.SepticDescent

/-- The only surviving square class in the real cubic order is the identity. -/
theorem septic_integral_square {A D B : ℤ} (dn : D≠0) (co : IsCoprime A D)
    (eqn : B^2=A^3-7*A*D^4-7*D^6) : ∃ w:O, w^2=(A:O)-(D:O)^2*theta := by
  obtain ⟨w,h|h|h|h⟩ := septic_four_square_classes co eqn
  · exact ⟨w,h.symm⟩
  · exact False.elim (septic_real_square_class dn w h)
  · exact False.elim ((septic_exclude_two_unit_classes co eqn w).1 h)
  · exact False.elim ((septic_exclude_two_unit_classes co eqn w).2 h)

/-- The elliptic curve y² = x³ − 7x − 7 has no affine rational points. -/
theorem septic_elliptic_empty (x y:ℚ) : y^2≠x^3-7*x-7 := by
  apply BealLayers.SepticHeight.no_points_of_halving _ x y
  intro p q hp
  obtain ⟨A,D,B,dn,co,eqn,rfl⟩ := septic_integral_coordinates hp
  obtain ⟨w,hw⟩ := septic_integral_square dn co eqn
  exact septic_rational_halving dn hw

end BealLayers.SepticDescent

namespace BealLayers.QuarticSeptic

theorem primitive_fourth_sum_seventh {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b) :
    a^4+b^4≠c^7 := by
  intro eqn
  obtain ⟨x,y,h⟩ := seventh_power_elliptic_cover ap bp co eqn
  exact BealLayers.SepticDescent.septic_elliptic_empty x y h

theorem signed_fourth_sum_seventh {a b c : ℤ} (ap : a≠0) (bp : b≠0) (co : a.natAbs.Coprime b.natAbs) :
    a^4+b^4≠c^7 := by
  intro eqn
  apply primitive_fourth_sum_seventh (c:=c.natAbs) (Int.natAbs_pos.mpr ap) (Int.natAbs_pos.mpr bp) co
  have h := congrArg abs eqn
  rw [abs_of_nonneg (by positivity),abs_pow] at h
  exact_mod_cast (show (a.natAbs:ℤ)^4+(b.natAbs:ℤ)^4=(c.natAbs:ℤ)^7 by
    simpa only [Int.natCast_natAbs,Even.pow_abs (show Even 4 by decide)] using h)

end BealLayers.QuarticSeptic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro a b c ap bp co
  exact BealLayers.QuarticSeptic.primitive_fourth_sum_seventh ap bp co
