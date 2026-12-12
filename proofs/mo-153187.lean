import OMAStatements.S_mo_153187
import Mathlib

/-!
# A uniform estimate for a spherical layered partition

Use the quarter-circle coordinates x²+y²=2 in the half-angle of the
colatitude. The meridian inequality is t ≤ tan t at one quarter of
the angle difference. The latitude estimate keeps an explicit quadratic
correction from the trapezoid error. After summing, this pays for the
extra spherical area caused by the different radii of a shell.

The key radial estimate follows by comparing R(j)² with
(j+1/2)²−1/6 through a difference of cubes. The first layer is
checked separately. The resulting inequality holds at every scale.
-/

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section
lemma grid {k i : ℕ} (h : i < k) :
    0 ≤ x k i ∧ x k i < x k (i+1) ∧ x k (i+1) ≤ 1 ∧
    (k:ℝ)*(x k (i+1)-x k i)=1 ∧ (k:ℝ)*(x k i+x k (i+1))=2*i+1 := by
  have hk : 0 < k := by omega
  unfold x
  push_cast
  exact ⟨by positivity,div_lt_div_of_pos_right (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast h),
    by field_simp;ring,by field_simp;ring⟩

lemma cells (k : ℕ) (hk : 1 ≤ k) (u w : ℝ) (u0 : 0 ≤ u) (u1 : u < 1)
    (w0 : 0 ≤ w) (w1 : w < 1) : ∃! p, cell k u w p := by
  let i := ⌊(k:ℝ)*u⌋₊
  let j := ⌊(M i:ℝ)*w⌋₊
  have mi : 0 < M i := by unfold M;omega
  have a := fun n : ℕ => Nat.floor_eq_iff (n:=n) (show 0 ≤ (k:ℝ)*u by positivity)
  have b := fun n : ℕ => Nat.floor_eq_iff (n:=n) (show 0 ≤ (M i:ℝ)*w by positivity)
  have ik : i < k := (Nat.floor_lt (by positivity : 0 ≤ (k:ℝ)*u)).mpr
    (mul_lt_of_lt_one_right (by positivity) u1)
  have jm : j < M i := (Nat.floor_lt (by positivity : 0 ≤ (M i:ℝ)*w)).mpr
    (mul_lt_of_lt_one_right (by positivity) w1)
  have hi := (a (n:=i)).mp rfl
  have hj := (b (n:=j)).mp rfl
  refine ⟨(i,j),⟨ik,jm,hi.1,hi.2,hj⟩,?_⟩
  rintro ⟨m,n⟩ ⟨_,_,ma,mb,nab⟩
  have eq : i = m := (a (n:=m)).mpr ⟨ma,mb⟩
  subst m
  exact Prod.ext rfl ((b (n:=n)).mpr nab).symm

lemma counts (k : ℕ) : 2 * (∑ i ∈ Finset.range k, M i) = 6*k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    unfold M
    ring

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma rcube (k : ℕ) : R k^3 = (k:ℝ)*(k+1)*(k+1/2) := by
  rw [R,←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*↑(3:ℕ)=1 by norm_num,rpow_one]

lemma r0 : R 0 = 0 := by norm_num [R,Real.zero_rpow]

lemma rpos (k : ℕ) : 0 ≤ R k := by unfold R;positivity

lemma strict : StrictMono R := by
  apply strictMono_nat_of_lt_succ
  intro k
  apply (pow_lt_pow_iff_left₀ (rpos k) (rpos (k+1)) (by decide : (3:ℕ) ≠ 0)).mp
  rw [rcube,rcube]
  push_cast
  nlinarith

lemma shell (k : ℕ) (r : ℝ) (lo : 0 ≤ r) (hi : r < R k) :
    ∃! j : ℕ, j < k ∧ R j ≤ r ∧ r < R (j+1) := by
  classical
  have e : ∃ m, r < R m := ⟨k,hi⟩
  let m := Nat.find e
  have u : r < R m := Nat.find_spec e
  have mp : m ≠ 0 := fun v => by rw [v,r0] at u;linarith
  have mk : m ≤ k := Nat.find_min' e hi
  have s : m-1+1=m := by omega
  refine ⟨m-1,⟨by omega,le_of_not_gt (Nat.find_min e (by change m-1 < m;omega)),by rwa [s]⟩,?_⟩
  rintro i ⟨_,a,b⟩
  have c : m ≤ i+1 := Nat.find_min' e b
  have v := strict.lt_iff_lt.mp (a.trans_lt u)
  omega

def upper (j : ℕ) := ((j:ℝ)+1/2)^2-1/6

lemma diff (j : ℕ) :
    (upper j - R j^2) * (upper j^2 + upper j*R j^2 + (R j^2)^2)
      = ((j:ℝ)+1/2)^2/48 - 1/216 := by
  have h := congrArg (fun x : ℝ => x^2) (rcube j)
  unfold upper
  linear_combination -h

lemma bounds (j : ℕ) : (j:ℝ)*(j+1) ≤ R j^2 ∧ R j^2 ≤ upper j := by
  have a : (j:ℝ)*(j+1) ≤ R j^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [show (R j^2)^3=(R j^3)^2 by ring,rcube]
    have t : (0:ℝ) ≤ (j*(j+1))^2 := sq_nonneg _
    linarith only [show ((j:ℝ)*(j+1))^3 ≤ (j*(j+1)*(j+1/2))^2 by
      linear_combination t/4]
  have b : 0 < upper j := by unfold upper;nlinarith
  have p : 0 < upper j^2 + upper j*R j^2 + (R j^2)^2 := by positivity
  have c := diff j
  exact ⟨a,sub_nonneg.mp (nonneg_of_mul_nonneg_left (by nlinarith) p)⟩

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma ys {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : (y a)^2 = 2-a^2 :=
  sq_sqrt (by nlinarith)

lemma one_y {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : 1 ≤ y a := by
  have b : 0 ≤ y a := sqrt_nonneg _
  nlinarith [ys a0 a1]

lemma ir {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    0 ≤ a/√2 ∧ a/√2 ≤ 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr
    (a1.trans (by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]))⟩

def half (a : ℝ) := arcsin (a/√2)

lemma half_sc {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    √2 * sin (half a) = a ∧ √2 * cos (half a) = y a := by
  obtain ⟨lo,hi⟩ := ir a0 a1
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤2)
  unfold half
  rw [sin_arcsin (by linarith) hi,cos_arcsin,mul_div_cancel₀ _ (by positivity)]
  refine ⟨rfl,?_⟩
  rw [←sqrt_mul (by norm_num : (0:ℝ)≤2),div_pow,sq]
  unfold y
  congr 1
  ring

lemma coords {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    sin (theta a) = rho a ∧ cos (theta a) = 1-a^2 := by
  obtain ⟨s,c⟩ := half_sc a0 a1
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤2)
  change sin (2*half a) = a*y a ∧ cos (2*half a) = 1-a^2
  rw [sin_two_mul,cos_two_mul]
  constructor
  · rw [←congrArg₂ (· * ·) s c]
    linear_combination -(sin (half a)*cos (half a)) * sq
  · have u := congrArg (fun z : ℝ => z^2) c
    simp only [mul_pow,sq,ys a0 a1] at u
    linarith

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma angle_le {a b : ℝ} (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1) :
    (a+b)*(theta b - theta a) ≤ 4*(y a-y b) := by
  obtain ⟨sa,ca⟩ := half_sc lo (ab.trans hi)
  obtain ⟨sb,cb⟩ := half_sc (lo.trans ab) hi
  have ap : 0 ≤ half a := arcsin_nonneg.mpr (by positivity)
  have bp : half b ≤ π/2 := arcsin_le_pi_div_two _
  have e : half a ≤ half b := arcsin_le_arcsin (div_le_div_of_nonneg_right ab (by positivity))
  let d := (half b - half a)/2
  let m := (half b + half a)/2
  have dp : 0 ≤ d := by unfold d;linarith
  have dq : d < π/2 := by unfold d;linarith [pi_pos]
  have cmp := le_tan dp dq
  rw [tan_eq_sin_div_cos,le_div_iff₀
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],dq⟩)] at cmp
  have mp : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi (by unfold m;linarith)
    (by unfold m;linarith [pi_pos])
  have ang : theta b-theta a = 4*d := by
    change 2*half b-2*half a=4*d
    unfold d;ring
  have u : a+b=√2*(2*sin m*cos d) := by
    rw [show 2*sin m*cos d=sin (half b)+sin (half a) from (sin_add_sin _ _).symm,
      mul_add,sa,sb,add_comm]
  have v : y a-y b=√2*(2*sin m*sin d) := by
    have h := cos_sub_cos (half b) (half a)
    change _ = -2*sin m*sin d at h
    linear_combination -ca + cb - √2*h
  rw [ang,u,v]
  linarith [mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ √2*sin m)]

lemma latitude {a b : ℝ} (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1) :
    (b-a)*(rho a+rho b) ≤
      2/3*(y a^3-y b^3) - (b-a)^2/2*(y a-y b) := by
  have x0 := ys lo (ab.trans hi)
  have x1 := ys (lo.trans ab) hi
  have u : y b ≤ y a := sqrt_le_sqrt (by nlinarith)
  have pos := pow_nonneg (sub_nonneg.mpr u) 3
  unfold rho
  linear_combination (y a + y b)/2 * x1 - (y a + y b)/2 * x0 + pos/6

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma bandpositive {k i : ℕ} (h : i < k) : 0 < band k i := by
  obtain ⟨l,a,b,-⟩ := grid h
  have v := arcsin_lt_arcsin (show -1 ≤ x k i / √2 by
      linarith [(ir l (a.le.trans b)).1])
    (div_lt_div_of_pos_right a (by positivity)) (ir (l.trans a.le) b).2
  unfold band theta
  linarith

lemma angle {k i : ℕ} (h : i < k) :
    solid k i = 2*π/(3*(k:ℝ)^2) := by
  obtain ⟨l,a,b,-⟩ := grid h
  have kp : 0 < k := by omega
  rw [solid,(coords l (a.le.trans b)).2,(coords (l.trans a.le) b).2]
  unfold x M
  push_cast
  field_simp
  ring

lemma vol {k i : ℕ} (h : i < k) : volume k i = 2*π/3 := by
  have kp : 0 < k := by omega
  rw [volume,angle h,rcube,rcube,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  field_simp
  ring

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma rad_lower {j : ℕ} (hj : 1 ≤ j) :
    upper j - R j^2 ≤ 1/(48*((j:ℝ)+1)^2) := by
  have u : (1:ℝ) ≤ j := by exact_mod_cast hj
  let a := upper j
  let b := R j^2
  let z := (j:ℝ)*(j+1)
  have zb : z ≤ b := (bounds j).1
  have ba : b ≤ a := (bounds j).2
  have zp : 0 ≤ z := by unfold z;positivity
  have t : 3*z^2 ≤ a^2 + a*b + b^2 := by
    have za := zb.trans ba
    nlinarith [mul_le_mul za zb zp (zp.trans za)]
  have c : ((j:ℝ)+1/2)^2 ≤ 3*(j:ℝ)^2 := by nlinarith
  have c' : ((j:ℝ)+1/2)^2*((j:ℝ)+1)^2 ≤ a^2 + a*b + b^2 := by
    refine le_trans ?_ t
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg ((j:ℝ)+1))]
  have l := mul_le_mul_of_nonneg_left c' (sub_nonneg.mpr ba)
  have r : (a-b)*(a^2+a*b+b^2) = ((j:ℝ)+1/2)^2/48 - 1/216 := diff j
  change a-b ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1/2)^2 by positivity)
  linarith

lemma estimates (k : ℕ) (hk : 2 ≤ k) :
    R k^2 + R (k-1)^2 ≤ 2*(k:ℝ)^2+1/6 ∧
    0 ≤ R k^2 - R (k-1)^2 ∧
    R k^2 - R (k-1)^2 ≤ 2*(k:ℝ)+1/(48*(k:ℝ)^2) := by
  have a := (bounds k).2
  have b := (bounds (k-1)).2
  have c := rad_lower (by omega : 1 ≤ k-1)
  unfold upper at a b c
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at b c
  rw [sub_add_cancel] at c
  exact ⟨by linarith,sub_nonneg.mpr (pow_le_pow_left₀ (rpos _)
    (strict.monotone (Nat.sub_le k 1)) _),by linarith⟩

end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

def charge (k i : ℕ) :=
  12*(k:ℝ)^2 * y (x k i) +
    π*(2/3*(k:ℝ)^2*y (x k i)^3 - y (x k i)/2)

lemma piece {i k : ℕ} (h : i < k) :
    k * ((M i:ℝ) * band k i + π*(rho (x k i) + rho (x k (i+1)))) ≤
      charge k i - charge k (i+1) := by
  obtain ⟨a0,a,hi,step,add⟩ := grid h
  let u := x k i
  let v := x k (i+1)
  have s : (k:ℝ)*(v-u)=1 := step
  have z : (k:ℝ)*(u+v)=2*i+1 := add
  have m : (M i:ℝ) = 3*((k:ℝ)*(u+v)) := by rw [z];unfold M;push_cast;rfl
  have d : (k:ℝ)^2*(v-u)^2=1 := by rw [←mul_pow,s,one_pow]
  have mer := mul_le_mul_of_nonneg_left (angle_le a0 a.le hi)
    (show 0 ≤ 3*(k:ℝ)^2 by positivity)
  have lat := mul_le_mul_of_nonneg_left (latitude a0 a.le hi)
    (show 0 ≤ π*(k:ℝ)^2 by positivity)
  rw [m]
  unfold band charge
  unfold u v at *
  linear_combination mer + lat - π*(k:ℝ)*(rho (x k i)+rho (x k (i+1)))*s
    - π/2*(y (x k i)-y (x k (i+1)))*d

lemma sumwall (k : ℕ) (hk : 1 ≤ k) : (k:ℝ)*walls k ≤ 8.81*(k:ℝ)^2-0.65 := by
  have p : 0 < k := hk
  unfold walls
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => piece (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_range_sub']
  have z : y (x k 0) = √2 := by simp [x,y]
  have e : y (x k k) = 1 := by norm_num [x,y,div_self (show (k:ℝ) ≠ 0 by positivity)]
  unfold charge
  rw [z,e]
  have s := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b : √2 ≤ 1.4143 := by nlinarith [sqrt_nonneg 2]
  have a : 1.414 ≤ √2 := by nlinarith [sqrt_nonneg 2]
  have c : 12*(√2-1) + π*(2/3*(2*√2-1)) ≤ 8.81 := by
    nlinarith [pi_lt_d4,pi_pos,mul_le_mul_of_nonneg_left b pi_pos.le]
  have l : 0.65 ≤ π*(√2-1)/2 := by
    nlinarith [pi_gt_d4,pi_pos,mul_le_mul_of_nonneg_left a pi_pos.le]
  have m := mul_le_mul_of_nonneg_right c (sq_nonneg (k:ℝ))
  rw [pow_succ (√2) 2,s]
  linarith
end
end Foam

namespace Foam
open OMA.S_mo_153187 Real
noncomputable section

lemma scalar (t : ℝ) (h : 2 ≤ t) :
    2*3.1416*(2*t^2+1/6)+(2*t+1/(48*t^2))*((8.81*t^2-0.65)/t) <
      10.063 * (3*t^2) := by
  have p : 0 < t := by linarith
  have e : 1/(48*t^2)*((8.81*t^2-0.65)/t) ≤ 8.81/96 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  rw [add_mul (2*t),show 2*t*((8.81*t^2-0.65)/t)=2*(8.81*t^2-0.65) by field_simp]
  nlinarith

lemma first : mean 1 < 10.063 := by
  have p := sumwall 1 le_rfl
  have a : R 1^2 < 2.081 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [show (R 1^2)^3=(R 1^3)^2 by ring,rcube]
    norm_num
  unfold mean
  norm_num [r0] at p ⊢
  nlinarith [pi_lt_d4,pi_pos,mul_le_mul_of_nonneg_right p (sq_nonneg (R 1)),
    mul_le_mul_of_nonneg_right pi_lt_d4.le (sq_nonneg (R 1))]

lemma mean_bound (k : ℕ) (hk : 1 ≤ k) : mean k < 10.063 := by
  by_cases one : k = 1
  · rw [one];exact first
  obtain ⟨a,b,c⟩ := estimates k (by omega)
  have t : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have kp : 0 < (k:ℝ) := by positivity
  have w := sumwall k hk
  have u : walls k ≤ (8.81*(k:ℝ)^2-0.65)/k := by
    rw [le_div_iff₀ kp,mul_comm];exact w
  have z := mul_le_mul_of_nonneg_left u b
  have z' := mul_le_mul_of_nonneg_right c
    (show 0 ≤ (8.81*(k:ℝ)^2-0.65)/k by
      exact div_nonneg (by nlinarith) kp.le)
  unfold mean
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt _ (scalar k t)
  exact add_le_add (mul_le_mul (by linarith [pi_lt_d4]) a
    (by positivity) (by norm_num)) (z.trans z')

lemma goal (k : ℕ) (hk : 1 ≤ k) : mean k^3 < (6.15:ℝ)^3*(2*π/3)^2 := by
  have h := mean_bound k hk
  have b : mean k^3 < (10.063:ℝ)^3 := by
    by_cases l : 0 ≤ mean k
    · exact pow_lt_pow_left₀ h l (by decide)
    · have m := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (mean k)) (le_of_not_ge l)
      linarith
  exact b.trans (by nlinarith [pi_gt_d4])

end
end Foam

open OMA.S_mo_153187 Foam
theorem OMA.solution : type_of% @OMA.S_mo_153187.main := by
  refine ⟨r0,Foam.strict,?_⟩
  intro k hk
  refine ⟨shell k,counts k,cells k hk,?_,goal k hk⟩
  intro i hi
  obtain ⟨u,a,b,-⟩ := grid hi
  exact ⟨bandpositive hi,(coords u (a.le.trans b)).1,(coords (u.trans a.le) b).1,angle hi,vol hi⟩
